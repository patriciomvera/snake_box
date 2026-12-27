import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439015923739) (lf 2007157) (lf 141838208024582)) (node (lf 990895282651824268) (lf 6912794631) (lf 3350935) (lf 990895282651824268)) (node (lf 7315365933) (lf 14564368533) (lf 3490139) (lf 7315365933)) (node (lf 133603213631667) (lf 1117020816129196200) (lf 100067235512366) (lf 133603213631667))) (node (node (lf 2885902347) (lf 68723839311925) (lf 1117027414004367540) (lf 2885902347)) (node (lf 30239724199943) (lf 614411) (lf 3359023) (lf 30239724199943)) (node (lf 11812593834) (lf 136903761928345) (lf 3506539) (lf 11812593834)) (node (lf 12416622741) (lf 68727060930667) (lf 1572928) (lf 12416622741))) (node (node (lf 3422773267) (lf 139100905971869) (lf 136905574121688) (lf 3422773267)) (node (lf 3825606697) (lf 15906480269) (lf 3440955) (lf 3825606697)) (node (lf 97318524526737) (lf 1859683) (lf 3342709) (lf 97318524526737)) (node (lf 1515577) (lf 1974385) (lf 138554169589866) (lf 1515577))) (node (node (lf 1253401) (lf 11806492703664705601584) (lf 139104597278908) (lf 1253401)) (node (lf 102816082665643) (lf 7718215763) (lf 3408207) (lf 102816082665643)) (node (lf 8855301943827497320592) (lf 127008761233574) (lf 3539327) (lf 8855301943827497320592)) (node (lf 106115288719513) (lf 1085497268139327664) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 9799024774) (lf 11584834533905444192282) (lf 13724936101522781667380) (lf 9799024774)) (node (lf 1253521) (lf 5973352521) (lf 3547567) (lf 1253521)) (node (lf 12685025453) (lf 188022394601542) (lf 3359079) (lf 12685025453)) (node (lf 1089973376620331187) (lf 59930564976683) (lf 131953073193006) (lf 1089973376620331187))) (node (node (lf 25839664226315) (lf 68723570745373) (lf 70926621122617) (lf 25839664226315)) (node (lf 127005338443943) (lf 6241755211) (lf 3506479) (lf 127005338443943)) (node (lf 35737416622125) (lf 136354006106264) (lf 3375473) (lf 35737416622125)) (node (lf 1499191) (lf 132507057873101) (lf 138551351017536) (lf 1499191))) (node (node (lf 14161436819) (lf 9298010295745849426076) (lf 1121530463204868280) (lf 14161436819)) (node (lf 15637749927) (lf 183623408467982) (lf 3350935) (lf 15637749927)) (node (lf 132503030849705) (lf 16242229475) (lf 3449251) (lf 132503030849705)) (node (lf 35737953558553) (lf 62129722499121) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10330573028832560988180) (lf 12953526449) (lf 8658067577) (lf 10330573028832560988180)) (node (lf 129204227498123) (lf 16242082003) (lf 3244369) (lf 129204227498123)) (node (lf 32439284441139) (lf 66528037642281) (lf 1179664) (lf 32439284441139)) (node (lf 136901614297241) (lf 1666395641519816786) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 108862792335495) (lf 12617998506) (lf 136905641320629) (lf 108862792335495)) (node (lf 160532187676712) (lf 14564270279) (lf 3490067) (lf 160532187676712)) (node (lf 1433647) (lf 1777753) (lf 3506535) (lf 1433647)) (node (lf 3825639475) (lf 1630361895557480490) (lf 128655075131446) (lf 3825639475))) (node (node (lf 3154255887) (lf 139101174472891) (lf 13872528070710125199448) (lf 3154255887)) (node (lf 127005875364007) (lf 14027432139) (lf 3359031) (lf 127005875364007)) (node (lf 35737416622097) (lf 190221686226970) (lf 3359091) (lf 35737416622097)) (node (lf 11437260579666835947542) (lf 130307900154029) (lf 1982578) (lf 11437260579666835947542))) (node (node (lf 954848893111279762) (lf 4362592303) (lf 14020102025498824900668) (lf 954848893111279762)) (node (lf 15637881001) (lf 7583965201) (lf 3522881) (lf 15637881001)) (node (lf 132504104607917) (lf 1612345848116297766) (lf 3416479) (lf 132504104607917)) (node (lf 66524279136281) (lf 13577380161131920359472) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 32437539397643) (lf 1745097) (lf 8658034753) (lf 32437539397643)) (node (lf 129205167022219) (lf 6241853525) (lf 3473751) (lf 129205167022219)) (node (lf 11289668611578937106450) (lf 132506789404873) (lf 105563317338136) (lf 11289668611578937106450)) (node (lf 136902151184553) (lf 134706483716307) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1138699) (lf 35738222026797) (lf 139104933028021) (lf 1138699)) (node (lf 12081004712) (lf 15638143177) (lf 3260709) (lf 12081004712)) (node (lf 11142112670088899641358) (lf 5973286937) (lf 3359083) (lf 11142112670088899641358)) (node (lf 12416622771) (lf 129758144512170) (lf 105565599039546) (lf 12416622771))) (node (node (lf 10035389090457605750796) (lf 139101174472885) (lf 136905641238745) (lf 10035389090457605750796)) (node (lf 1035923583082487942) (lf 14832771277) (lf 3506487) (lf 1035923583082487942)) (node (lf 35737416572945) (lf 8389369885) (lf 3506547) (lf 35737416572945)) (node (lf 101167352135846) (lf 139104127393965) (lf 131956831289446) (lf 101167352135846))) (node (node (lf 1677910023) (lf 1581121) (lf 139104664527037) (lf 1677910023)) (node (lf 32438747488267) (lf 131955422757064) (lf 3293509) (lf 32438747488267)) (node (lf 132503030800529) (lf 127558852821190) (lf 3408255) (lf 132503030800529)) (node (lf 106115288719541) (lf 132506990739664) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 3959644171) (lf 598087) (lf 3187075) (lf 3959644171)) (node (lf 1417261) (lf 14832804051) (lf 3359067) (lf 1417261)) (node (lf 133602945179827) (lf 136905372803273) (lf 138548666662936) (lf 133602945179827)) (node (lf 9150449853405433594024) (lf 134156727894194) (lf 9150449853405433594024) (lf 9150449853405433594024))))) (node (node (node (node (lf 1138823) (lf 11584834534455804051498) (lf 68727597867123) (lf 1138823)) (node (lf 1286297) (lf 15436677319) (lf 3449251) (lf 1286297)) (node (lf 11879686315) (lf 16443482325) (lf 3539291) (lf 11879686315)) (node (lf 133602945163411) (lf 1117024664621220008) (lf 102266258800686) (lf 133602945163411))) (node (node (lf 13624500363) (lf 68723839311917) (lf 1135041812513849524) (lf 13624500363)) (node (lf 56628540203047) (lf 7181262859) (lf 3408175) (lf 56628540203047)) (node (lf 11812593830) (lf 136354006204616) (lf 3539307) (lf 11812593830)) (node (lf 16443187381) (lf 62129722712109) (lf 126456722931776) (lf 16443187381))) (node (node (lf 5570256915) (lf 139100905906333) (lf 136905574121656) (lf 5570256915)) (node (lf 7046832169) (lf 183623811153990) (lf 3473723) (lf 7046832169)) (node (lf 132503030849709) (lf 63229100089443) (lf 3252619) (lf 132503030849709)) (node (lf 35737953558581) (lf 70926084186217) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 31337759301641) (lf 11806492703664705568816) (lf 139104060407996) (lf 31337759301641)) (node (lf 129204361732267) (lf 942163) (lf 3440975) (lf 129204361732267)) (node (lf 8855301943827497287824) (lf 1908841) (lf 3277185) (lf 8855301943827497287824)) (node (lf 136902151184567) (lf 1990771) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 1543626759) (lf 103916399648939) (lf 13724936103172250435636) (lf 1543626759)) (node (lf 1581209) (lf 7047159881) (lf 3383707) (lf 1581209)) (node (lf 15906250925) (lf 188022394601494) (lf 3408231) (lf 15906250925)) (node (lf 1089971177462849682) (lf 1630362445917470794) (lf 102266795671606) (lf 1089971177462849682))) (node (node (lf 1140973579) (lf 106115557187765) (lf 66528306077785) (lf 1140973579)) (node (lf 100616656707719) (lf 7315497035) (lf 3522863) (lf 100616656707719)) (node (lf 26941189365777) (lf 5570650139) (lf 3408241) (lf 26941189365777)) (node (lf 31339772796951) (lf 132507057873069) (lf 1884262) (lf 31339772796951))) (node (node (lf 115460667506835) (lf 9298023808193998979228) (lf 2072701) (lf 115460667506835)) (node (lf 12416589993) (lf 1712209) (lf 3375425) (lf 12416589993)) (node (lf 132504104607919) (lf 16242262243) (lf 3187075) (lf 132504104607919)) (node (lf 66524816023607) (lf 13577380161132188991568) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10330573028832560988168) (lf 106115490054320) (lf 8658067569) (lf 10330573028832560988168)) (node (lf 102816082649227) (lf 14228807826) (lf 3359063) (lf 102816082649227)) (node (lf 63225610018867) (lf 13282196222757367775272) (lf 131951059927056) (lf 63225610018867)) (node (lf 106115288703129) (lf 1666395641519816754) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 13745036271623) (lf 12550815914) (lf 139104664576213) (lf 13745036271623)) (node (lf 1417385) (lf 15638012103) (lf 3473689) (lf 1417385)) (node (lf 26941189316623) (lf 8120901717) (lf 3539303) (lf 26941189316623)) (node (lf 4094074931) (lf 130307900334251) (lf 131953610063926) (lf 4094074931))) (node (node (lf 3154239499) (lf 139100906021045) (lf 13872528070710125199416) (lf 3154239499)) (node (lf 127005338427527) (lf 14832738507) (lf 3408183) (lf 127005338427527)) (node (lf 62126769446959) (lf 190221015138330) (lf 3391859) (lf 62126769446959)) (node (lf 11437260579666835849238) (lf 139104396091597) (lf 2031736) (lf 11437260579666835849238))) (node (node (lf 30238247673875) (lf 4228341815) (lf 14020102025498824769596) (lf 30238247673875)) (node (lf 1400875) (lf 12396716465226405969936) (lf 3547567) (lf 1400875)) (node (lf 132503030833297) (lf 1612345848116068390) (lf 3473789) (lf 132503030833297)) (node (lf 35737953542169) (lf 132507057856721) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1946378251) (lf 1745101) (lf 8657969217) (lf 1946378251)) (node (lf 837765199746654346) (lf 7852466261) (lf 3490135) (lf 837765199746654346)) (node (lf 11289920813158069854226) (lf 132506789404841) (lf 1245208) (lf 11289920813158069854226)) (node (lf 136902151184537) (lf 134706483585203) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1812062219) (lf 35738222026781) (lf 136905641074869) (lf 1812062219)) (node (lf 1368103) (lf 1663051) (lf 3309861) (lf 1368103)) (node (lf 11142112669538808283150) (lf 8120901657) (lf 3391851) (lf 11142112669538808283150)) (node (lf 12685058227) (lf 129758144315562) (lf 1523770) (lf 12685058227))) (node (node (lf 10035389090457605750792) (lf 106115557073053) (lf 136905641238713) (lf 10035389090457605750792)) (node (lf 1035927981128999046) (lf 15906513101) (lf 3522871) (lf 1035927981128999046)) (node (lf 62125695639569) (lf 139103053717661) (lf 3539315) (lf 62125695639569)) (node (lf 12349530290) (lf 1080994218401956012) (lf 133056342933606) (lf 12349530290))) (node (node (lf 3691192343) (lf 11806208975238779568176) (lf 139104664395965) (lf 3691192343)) (node (lf 58827831894059) (lf 114912656949392) (lf 3342661) (lf 58827831894059)) (node (lf 132504104607889) (lf 127558852821158) (lf 3441023) (lf 132504104607889)) (node (lf 101717107974297) (lf 132506990739632) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1286173) (lf 843847) (lf 3260675) (lf 1286173)) (node (lf 4094009387) (lf 16443416787) (lf 3391835) (lf 4094009387)) (node (lf 102816485367955) (lf 136905372803241) (lf 1277980) (lf 102816485367955)) (node (lf 9150418326558640242840) (lf 134156727763122) (lf 9150418326558640242840) (lf 9150418326558640242840))))) (node (node (node (node (lf 1204359) (lf 11584834534455804051482) (lf 66528306159701) (lf 1204359)) (node (lf 1286289) (lf 13423403142) (lf 3482023) (lf 1286289)) (node (lf 12684992683) (lf 5973368903) (lf 3318163) (lf 12684992683)) (node (lf 133603213598867) (lf 1925227) (lf 105564793733166) (lf 133603213598867))) (node (node (lf 15944059559947) (lf 68723839311901) (lf 1135043461982617780) (lf 15944059559947)) (node (lf 56628540137479) (lf 13691871370) (lf 3440943) (lf 56628540137479)) (node (lf 11745444006) (lf 119311240331416) (lf 3342701) (lf 11745444006)) (node (lf 16443220149) (lf 13429788193594314162220) (lf 128655746220096) (lf 16443220149))) (node (node (lf 82814444134824463330082835) (lf 7084401006900703232156) (lf 136905573990584) (lf 82814444134824463330082835)) (node (lf 11879653543) (lf 183623811153934) (lf 3506491) (lf 11879653543)) (node (lf 106114751783081) (lf 133606435250403) (lf 3375481) (lf 106114751783081)) (node (lf 31339772813337) (lf 62129722695761) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 48932092846103) (lf 12953559225) (lf 1056831) (lf 48932092846103)) (node (lf 102815948431499) (lf 679955) (lf 3457359) (lf 102815948431499)) (node (lf 8855301943827363070096) (lf 66528037642343) (lf 95667175669776) (lf 8855301943827363070096)) (node (lf 101717107875993) (lf 64329148555347) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 4764917767) (lf 103366643826858) (lf 139104933028083) (lf 4764917767)) (node (lf 1581201) (lf 99135754527527676485877768) (lf 3490065) (lf 1581201)) (node (lf 15906349229) (lf 188022394503190) (lf 3424615) (lf 15906349229)) (node (lf 1089973376486105234) (lf 1630362445917470762) (lf 105565330604086) (lf 1089973376486105234))) (node (node (lf 25839664226311) (lf 106115557187757) (lf 70926621024313) (lf 25839664226311)) (node (lf 127005875314855) (lf 6241787981) (lf 3162419) (lf 127005875314855)) (node (lf 35737416622121) (lf 190221686292554) (lf 3457393) (lf 35737416622121)) (node (lf 31339772698647) (lf 139104127639757) (lf 1917034) (lf 31339772698647))) (node (node (lf 15944596496403) (lf 4362592315) (lf 68727329366109) (lf 15944596496403)) (node (lf 11879653513) (lf 7583965261) (lf 3408193) (lf 11879653513)) (node (lf 132503030849681) (lf 1892455) (lf 3375485) (lf 132503030849681)) (node (lf 31339772715033) (lf 13577380161132188991536) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 14564139161) (lf 178126521466952) (lf 8658067521) (lf 14564139161)) (node (lf 129205167055019) (lf 7852433491) (lf 3408215) (lf 129205167055019)) (node (lf 32439284424723) (lf 13282196226605859799080) (lf 100065759117336) (lf 32439284424723)) (node (lf 136902151184565) (lf 1666395641519685682) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 22541666230281) (lf 1548349) (lf 139104664576181) (lf 22541666230281)) (node (lf 1482921) (lf 14564335817) (lf 3490073) (lf 1482921)) (node (lf 11142112670088899674150) (lf 5973385241) (lf 3309929) (lf 11142112670088899674150)) (node (lf 7852204085) (lf 130307900137643) (lf 136351656640566) (lf 7852204085))) (node (node (lf 3154239495) (lf 103916399599773) (lf 13872528070710125068344) (lf 3154239495)) (node (lf 127005875298439) (lf 15906480331) (lf 3424567) (lf 127005875298439)) (node (lf 62125695688721) (lf 1810525) (lf 3424627) (lf 62125695688721)) (node (lf 11437260579116744491030) (lf 139104396091565) (lf 2064508) (lf 11437260579116744491030))) (node (node (lf 1677910035) (lf 4228341807) (lf 14020102025498287898684) (lf 1677910035)) (node (lf 32438747504683) (lf 132505178579089) (lf 3178821) (lf 32438747504683)) (node (lf 106114751733905) (lf 1612345298024710182) (lf 3359103) (lf 106114751733905)) (node (lf 35737953443865) (lf 132507057856689) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 3959660571) (lf 14228750536) (lf 14167680481138641338432) (lf 3959660571)) (node (lf 1053937981860438154) (lf 7852499029) (lf 3539287) (lf 1053937981860438154)) (node (lf 102816619602099) (lf 136904835915977) (lf 131951596797976) (lf 102816619602099)) (node (lf 136901614182553) (lf 133605898215603) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 2885804043) (lf 68723839311931) (lf 139104664330421) (lf 2885804043)) (node (lf 30239724216359) (lf 630859) (lf 3326245) (lf 30239724216359)) (node (lf 97318524510375) (lf 12691900403601361141784) (lf 3441003) (lf 97318524510375)) (node (lf 16443154611) (lf 129207784521898) (lf 128655343566906) (lf 16443154611))) (node (node (lf 1204243) (lf 139101174472877) (lf 136905641107641) (lf 1204243)) (node (lf 1384489) (lf 15906611405) (lf 3359035) (lf 1384489)) (node (lf 62126769446929) (lf 139103053652125) (lf 3178869) (lf 62126769446929)) (node (lf 12349530278) (lf 1135037413930401964) (lf 131957099724906) (lf 12349530278))) (node (node (lf 3691175955) (lf 96718788228421268288241712) (lf 139104597410012) (lf 3691175955)) (node (lf 58827831861259) (lf 1728595) (lf 3490121) (lf 58827831861259)) (node (lf 8855301943827497320616) (lf 1044962122311188646) (lf 3473791) (lf 8855301943827497320616)) (node (lf 136901614297269) (lf 132506990543024) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 33537051025429) (lf 581639) (lf 3293443) (lf 33537051025429)) (node (lf 7315234859) (lf 14832836821) (lf 3440987) (lf 7315234859)) (node (lf 133603213615283) (lf 136904835670185) (lf 128653330300956) (lf 133603213615283)) (node (lf 1531963) (lf 1099011914909499570) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 13724918087124272185396) (lf 1204363)) (node (lf 1581213) (lf 7047028807) (lf 3514795) (lf 1581213)) (node (lf 15906218155) (lf 5973270551) (lf 3514795) (lf 15906218155)) (node (lf 837769598330101906) (lf 59930565173291) (lf 1425454) (lf 837769598330101906))) (node (node (lf 24740957921293) (lf 68723570810909) (lf 2039929) (lf 24740957921293)) (node (lf 100617059377319) (lf 5436448843) (lf 3457327) (lf 100617059377319)) (node (lf 1450033) (lf 136354006204568) (lf 3285391) (lf 1450033)) (node (lf 9002857885867424759956) (lf 139104396091627) (lf 136352327729216) (lf 9002857885867424759956))) (node (node (lf 14161191059) (lf 9298023808194401697964) (lf 136904768684216) (lf 14161191059)) (node (lf 12416524455) (lf 183623811121166) (lf 3522875) (lf 12416524455)) (node (lf 97318524493969) (lf 15705358563) (lf 3424633) (lf 97318524493969)) (node (lf 35737953558569) (lf 70926084186161) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10330428896601853558792) (lf 12953559217) (lf 25636634686) (lf 10330428896601853558792)) (node (lf 129205167038635) (lf 7718199315) (lf 3490127) (lf 129205167038635)) (node (lf 1466419) (lf 66527500754985) (lf 105562780467216) (lf 1466419)) (node (lf 136901614297257) (lf 64329148424243) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 13356032135) (lf 12617998514) (lf 136905641320661) (lf 13356032135)) (node (lf 105563586494608) (lf 14027399367) (lf 3391763) (lf 105563586494608)) (node (lf 8707709976289488486540) (lf 188021991850006) (lf 3457383) (lf 8707709976289488486540)) (node (lf 1482805) (lf 1630362445917274154) (lf 1490998) (lf 1482805))) (node (node (lf 1140973575) (lf 106115557187741) (lf 70926620893241) (lf 1140973575)) (node (lf 100617059360903) (lf 7315529805) (lf 3277107) (lf 100617059360903)) (node (lf 26941189333009) (lf 190221686292506) (lf 3482023) (lf 26941189333009)) (node (lf 11437260579666835947558) (lf 139104127639725) (lf 1966192) (lf 11437260579666835947558))) (node (node (lf 29139004497941) (lf 4362592311) (lf 14020102025498824900700) (lf 29139004497941)) (node (lf 15637815465) (lf 7583965257) (lf 3473729) (lf 15637815465)) (node (lf 106114751766673) (lf 1612345848116297798) (lf 3391869) (lf 106114751766673)) (node (lf 66524279136297) (lf 13577380161132188794928) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 32437539397651) (lf 1679561) (lf 8658034801) (lf 32437539397651)) (node (lf 129204361715851) (lf 5704933397) (lf 3424599) (lf 129204361715851)) (node (lf 63225878470707) (lf 136905372803303) (lf 102264782405656) (lf 63225878470707)) (node (lf 136901614280857) (lf 1666395090623021106) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 40133852274697) (lf 35738222026805) (lf 139104933028053) (lf 40133852274697)) (node (lf 1482925) (lf 15638077641) (lf 3178789) (lf 1482925)) (node (lf 11142112670088899674126) (lf 8120901705) (lf 3342697) (lf 11142112670088899674126)) (node (lf 7852236853) (lf 129758144512202) (lf 138550679928886) (lf 7852236853))) (node (node (lf 44533509398543) (lf 139100906021037) (lf 13872528070709319761976) (lf 44533509398543)) (node (lf 819750800968704134) (lf 13758980237) (lf 3473719) (lf 819750800968704134)) (node (lf 35737416605713) (lf 8389369933) (lf 3473779) (lf 35737416605713)) (node (lf 101717107957927) (lf 132507057627309) (lf 128658296356966) (lf 101717107957927))) (node (node (lf 30238247673863) (lf 4228309039) (lf 139104664527069) (lf 30238247673863)) (node (lf 58827831877675) (lf 132505178546321) (lf 3227973) (lf 58827831877675)) (node (lf 132504104607913) (lf 128108608643239) (lf 3383707) (lf 132504104607913)) (node (lf 66524816023577) (lf 132506789224625) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3959644179) (lf 1630279) (lf 3162371) (lf 3959644179)) (node (lf 1053944578930204810) (lf 14564368595) (lf 3178841) (lf 1053944578930204810)) (node (lf 100617462112403) (lf 136904835915945) (lf 136349643374616) (lf 100617462112403)) (node (lf 7084382990303170461848) (lf 134156727894226) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 5033287691) (lf 68723570860061) (lf 1135043461982863540) (lf 5033287691)) (node (lf 56628540153895) (lf 876619) (lf 3309867) (lf 56628540153895)) (node (lf 96768768688294) (lf 136903762026649) (lf 3457387) (lf 96768768688294)) (node (lf 12685090997) (lf 1941613) (lf 131953878499386) (lf 12685090997))) (node (node (lf 5570224147) (lf 139101174472861) (lf 136904835801273) (lf 5570224147)) (node (lf 7046766631) (lf 14832738445) (lf 3391803) (lf 7046766631)) (node (lf 106114751783085) (lf 121510263619740) (lf 3309941) (lf 106114751783085)) (node (lf 12282380454) (lf 1135039063399170220) (lf 136355146301546) (lf 12282380454))) (node (node (lf 3691175943) (lf 11806492703664705601592) (lf 139104597409980) (lf 3691175943)) (node (lf 10994520702001000833034) (lf 696403) (lf 3359055) (lf 10994520702001000833034)) (node (lf 8855234388183685070992) (lf 127558852591782) (lf 3506559) (lf 8855234388183685070992)) (node (lf 106115288719529) (lf 132506722107568) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14832607389) (lf 6912794631) (lf 3326211) (lf 14832607389)) (node (lf 4094042157) (lf 16443449557) (lf 3473755) (lf 4094042157)) (node (lf 102816619585683) (lf 1080992019110232232) (lf 136349911810076) (lf 102816619585683)) (node (lf 33539064487979) (lf 133605831098546) (lf 33539064487979) (lf 33539064487979))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170e2b481350b0d 0x171609a813d0b09 0x17142b281330acd 0x159e14a82748acb) (w 0x12922e2c5570a11 0x172628685c78a92 0x172e2d583650b65 0x13422e6c5570995)) (q (w 0x15242a344d18912 0x173e1a283588a8f 0x16022e8c5570941 0x10c22c0c251049e) (w 0x157c23345d386ca 0x122c2aa84668bab 0x15122ecc5450baf 0x17142a245db8aae))) (q (q (w 0x12f62ab84bc8bbb 0x24426c85050935 0x176421a45df84da 0x178e242850e8bc3) (w 0x17642e945e586aa 0x12862e684a08ba7 0xe0a2edc5db0961 0x155c29445e78192)) (q (w 0xf442f5c5550bd3 0x141c24645ed88ce 0x17be0768124891b 0x8322f8c0a30229) (w 0x4cc13145f38302 0x17de12a85848beb 0x17e6126824f0b15 0x160a2fdc0db022d)))) (q (q (q (w 0x12b22c1c251049a 0x2440b984970a96 0x12b610e825c82e7 0x482284c5e90a11) (w 0x17fe07185fd8286 0x117a300c199030d 0xf62301c105020e 0x10341fd4605874e)) (q (w 0x122e245854c8c0f 0x1392304c24d04c1 0x141c27344e58a5e 0x12d2305c4a909cf) (w 0x154426644838906 0x155c27c460d8a9e 0x183e24384c489f3 0x1402308c551097d))) (q (q (w 0x11b42da460f8c1e 0x185627c854c8c27 0x47a2adc55b08cd 0x121425346178162) (w 0x12c62ab84b08c33 0x13ba243c4870971 0x155c27544ef8a92 0x175c26544eb8a8a)) (q (w 0x129c297855c8c37 0x12aa253c11908ce 0x2c40df44ab8912 0x187e2a8854e8c3b) (w 0x16ca310c0c90131 0x188e2c785a10396 0x9b2312c13f0131 0x120424e462789aa))))) (q (q (q (q (w 0x103422244818122 0x18960a28624893b 0x111422384110c41 0x18a6118820e8c43) (w 0x163a2c2c2570b09 0x9aa315c5a1049e 0x1844259462d8296 0x18c60da82050c5f)) (q (w 0xe62319c40d07f1 0x155c26f4635868a 0x13ee2a884fa8c6f 0x1034220463989da) (w 0x18f623485b28c77 0x16ca31fc46f0b65 0x13c2320c5a108e2 0xc341a986438bc6))) (q (q (w 0x12d62e384b48c8b 0x4922e3c0b106bd 0x17342aa46478162 0x8942aac46704c2) (w 0x19261b283528b9b 0x482325c3430b59 0xa5c1c0464d81d6 0x48a327c3dd07b6)) (q (w 0x157a328c0a7028a 0x18fc2d7455f8a0e 0x19560bf81ba8ca7 0x195e14a829907bd) (w 0x16d232cc4850a59 0xe6a32dc57b0672 0x146232ec105021a 0x36c103465f8aae)))) (q (q (q (w 0x25c0fd4661843e 0x4c413146638126 0x199e2a485348ccb 0x17a428c46698982) (w 0x155e2ab85308a33 0xf7c1ed82bb0779 0x114c306825e8cd7 0x122e24585308c1b)) (q (w 0x14661e78519071d 0x14c60cc819f041d 0x12d608d84b5035d 0x125c2a5c54b08ed) (w 0x10d2336c0910002 0x1544299466f880a 0x155e2ab85448ce3 0x15ca339c0830af5))) (q (q (w 0x142a33ac08b03a2 0x188a285c5330aa2 0x19d60d485b30cea 0x128608b84a104c1) (w 0x11de23c84770001 0xfb223cc61f0a55 0x176c21b452b8806 0x40c07b45db8366)) (q (w 0x19e62a884a28cef 0x72c2bb467b897e 0x1224263467d8392 0x131e20184528913) (w 0xe6233fc485096d 0x17a426f4681874e 0x121624284ce89bf 0x14b22f4c13d0b5d)))))) (q (q (q (q (q (w 0x8542304485890a 0x18bc0d7452d8802 0x1a161d3845c8d07 0x14ca343c19d08c1) (w 0x14bc28f45338cf2 0x118c0d2845c8a3f 0x41408481208a5f 0x1a2e06281208d13)) (q (w 0x812287c67f0a1d 0x36c1c7467f82de 0x1a3e2a8851a8d1b 0x152428e46918966) (w 0x122410145358a6a 0x146e33c851a8d27 0x15ca33cc30308c5 0x8c4230469580b6))) (q (q (w 0x1624098856a8d2f 0x26c0d945658aca 0x1a661d084548b13 0xf3a2d3c1d10b4d) (w 0x1524286469b8742 0x152617e82748a1b 0xe0234ec09702c9 0xe061ec83dd019e)) (q (w 0x6fa34fc29104e9 0x68c21146a182ce 0x10d2351c441088e 0x582352c4030636) (w 0x6ca0b0c1630126 0xe3a0b1c3530a1e 0x152c26a450f8a3e 0x19b226ac26d0002)))) (q (q (q (w 0x6fa0b4c16902da 0xd8c221454b8302 0x1aa60c082128d4f 0x1172355c22d0421) (w 0xa4414246ad85fe 0x1ac618183f68d5f 0x1ace22080d10889 0x17820bbc1770375)) (q (w 0x13ec2ac46b58806 0x1ae6233832d0d6f 0xa7614e82a109a9 0x1aee14b828f06bd) (w 0x97a35ec10d0131 0xf6a35fc46d044a 0xe841c546c182ae 0x1b161b783de8d87))) (q (q (w 0x1b1e0ce81a50419 0x14e2345c68b0249 0x1b2628083e90a0e 0x121e0d8848709e5) (w 0xd6a365c1f10131 0x13ca366c0ad06e6 0x119a2afc4670abe 0x41c07946cf8ab2)) (q (w 0x153c2a885588da3 0x113e227854f88ce 0x119a26dc4db04d9 0xf4c22045598aba) (w 0x13ce28384f28abb 0x158425dc4d30975 0x744269c4670362 0x87c10246d380b6))))) (q (q (q (q (w 0x1b5e0ab826a8dab 0x6f236cc4bb0369 0x17ac23346db801e 0x1b761b2834e8bd7) (w 0x111a36fc0cb0379 0x1b861bb835b018e 0xfe2371c0ad06b5 0x9b2372c41102f2)) (q (w 0x3c14244d789ae 0x1ba61ac86e786b6 0x179e1ac85e706c1 0x12fe25f85510d9d) (w 0xdbc22046eb840e 0x1bbe206845c8ddb 0x1bc6069829b0735 0x111c379c0c906fd))) (q (q (w 0x10440bc83fa8deb 0x1be61a0834e8def 0x1402136c4d904d9 0x12fc10244d98a0e) (w 0xe5c01182a4897f 0x85413545018732 0x119c35b832e8df7 0x1bf613d82c28d6f)) (q (w 0x1bfe105810501e5 0x98a380c36f07b1 0x78c22247038392 0x159612c85648e0b) (w 0x18c2256c24d0959 0x11b42e6463184a6 0x11f623e80008b9b 0x223fc47f0001)))) (q (q (q (w 0x1244022400188f6 0x116247804488f7 0x242247c4970121 0x126c04844918932) (w 0xa3626e828c8123 0x11d2233c56108cd 0x154402244758ac6 0x12562838494808b)) (q (w 0xa3223dc50708f5 0x150c26b428d8a0e 0x62938000892f 0x11f2248c5270921) (w 0x1414136447d8a0a 0x11fe264847e84db 0x198224cc46d0959 0xc4c136449b84aa))) (q (q (w 0xa7c37e44ad862e 0x135e27d84e08993 0x97a26ec0750da9 0xa7c35c45058436) (w 0xbac02483f88a0f 0x150e15e83dc8a4f 0xc2a2a8c5eb079d 0x1ac221ac43509d6)) (q (w 0xbec1ff44eb85f2 0x4341dd42fb87f2 0x88c240456188c2 0x115430a83308447) (w 0x158e10f833900ea 0x98a2f5c40f0dd9 0xb741fd46158c36 0x1ac604d835e8cc3))))))) (q (q (q (q (q (q (w 0xe2a35cc1830375 0x8c423146d58d1e 0x15461d085508e0f 0x9fe017827f058d) (w 0x10d2384c4d70659 0x1b54270443580b6 0xcb426c851089c3 0x1b5614f827b069e)) (q (w 0x1b2a385c61b0d7d 0x186c12f46cb83da 0x13741f3832e8e1b 0x74421a43e788a6) (w 0x1c3e13c829c886b 0x13c2136c26d0a29 0xd0c184838b0a3e 0x1456171829f04f6))) (q (q (w 0x1ba22b0c56108b9 0xeac1ed471186de 0x1c5610e85548e27 0xf9e19c807507cd) (w 0xcb238bc1a508c5 0xacc1cb46c98d92 0xcec19e82748e33 0x149624085248677)) (q (w 0xf6a356c2fd0d59 0xe5a38dc3dd052e 0x10541fc471d868a 0x1c8605681bc8e3f) (w 0xaa615682a90585 0xb0c00f800b08fd 0x120428b401f858e 0xd84149835a855b)))) (q (q (q (w 0x8440cd818a8527 0xa64302447f8426 0x9ec1844517852a 0x1c9607382108e47) (w 0x6040dc4727845a 0x1784296825e8e53 0x1cb624085408e57 0x2da397c1e304d5)) (q (w 0x3e1ad8359001e 0x6fc0de81990319 0x1112399c0b50e63 0xde413a47358622) (w 0xd6414886e88e6f 0xc8418f82748e73 0xbf415c85668e77 0x9c41bc86a28acf))) (q (q (w 0x1cfe0cf80988e7b 0x11823a0c21d04bd 0xfa23a1c4190466 0x11123a2c55b0cce) (w 0x694211474783ba 0x1d2e0f384468e93 0x32c223474d86ee 0x1d3e1d3837b07b6)) (q (w 0x6f23a8c4190131 0x5fc004475386ae 0x86610c848e8eab 0x157e2af82e30e45) (w 0x11823a3c4110e8d 0x6041074757821a 0x10440be83fa8eb3 0x1d761da845e8eb7))))) (q (q (q (q (w 0x9aa293c52707ed 0x87c1f3475f845a 0xdfe067837e87cf 0x11123b0c3a904e9) (w 0xdbc05c441b8836 0xebc22f476386f6 0x8f411c80988ecb 0x1da6138833e8ecf)) (q (w 0xd9e1b3809f06a1 0x15220b9c19102e5 0x1cb420341918566 0x152620783f6880f) (w 0x9d2396c2f70649 0x145e1d385170d5a 0x61a3b5c0cb07bd 0xdcc360476d8336))) (q (q (w 0x6160c282128edf 0x111a0b8c4af02e1 0xc2a257c37703ea 0xb8c184477185c6) (w 0x100c17184348ee7 0xcb431c830e886b 0x183e30782068eeb 0x6e23bbc05b0365)) (q (w 0x176421b41b982ce 0x1de620c84448bb3 0x9aa3bdc41908c1 0x159c220477d8d96) (w 0x1c24264477f88ba 0x105422f4709853e 0x1e0e27385208f03 0x1e1613a82bd07b1)))) (q (q (q (w 0x117a3c3c1f1088d 0xbfc21147898216 0x110a3c6c4430f17 0x1d4197478f834a) (w 0x179e1a285e68f23 0x16523c9c0eb0421 0x3b4109459583ae 0x1e5e10d86088f2b)) (q (w 0x114a3ccc3450739 0x1e6e110825f032a 0x1e76094812d091d 0x85e10b81d304bd) (w 0x4a6094812d0121 0x4b6108819b0425 0x1e7e17f82f707ed 0x1e7a3d0c0ed0421))) (q (q (w 0xf5c09147a3868a 0xbdc17543d786ae 0x48c33b81248f4b 0x1e9e054835a8cef) (w 0xa923d4c17d0419 0x1eae1ce8399056a 0xc9e19382710651 0xca621b85dd06a5)) (q (w 0xfe22eec0c90175 0x47a3d6c17d0822 0x4241ee47af8152 0x126e03a849a8f63) (w 0xb3416182ab0795 0x1714294851109ce 0x1ed60b783ea8f67 0x62a1f4c50b07d1)))))) (q (q (q (q (q (w 0x26c2ed450b833a 0x1ede1ac836106c6 0x1ee604981430c9d 0x92a3ddc2b105b5) (w 0x1efe08487bd8336 0xffc1fb819d030d 0x1f0e1ff85b08f83 0x6f223fc0eb08fd)) (q (w 0x52c04747c58162 0x1f1e33d8206811f 0x1f262cd80db0b59 0x4a609480d908f9) (w 0x80a341c6830409 0x1b441cb47cb8cf6 0xa641af46d1873a 0x117c15e833e8f9b))) (q (q (w 0x5bc1f647cf88c2 0x1f4e33883ec8fa3 0x1c0a3eac16f035d 0x5443af47038266) (w 0x1f6601881188faf 0x15ea22dc45b0e91 0x1f2c08d4749810e 0x1f6e20683f68f97)) (q (w 0x6e23eec6330b61 0x122408a82030136 0x28c2d541b98956 0x1f861fd85b08fbf) (w 0x1d823f1c3b908c5 0x26c35047618cae 0x94013866c8d43 0x9e1bc83d8804b)))) (q (q (q (w 0x1e7c3f2c40d0a4d 0xebc11b845e8fcf 0x1acc30081990132 0xfdc02487e7088a) (w 0xe723f4c40d07f2 0x149a15ac399056a 0x9ec163439d8f3e 0x1fb616883d08fd7)) (q (w 0x16062c085850b19 0x15a22c2c7df0b1d 0x95c2c747df85a2 0x1fc6112857a8fdf) (w 0xe623f9c0cb0885 0x43410847f58756 0x26407383990fef 0x111430086b30332))) (q (q (w 0xfdc1ce83f90092 0x1a4e3498466873b 0x37e06f847d093d 0x84224fc4d70589) (w 0x137c16244d781c2 0x137e168829f0d36 0x118c22f83030841 0x1fee07080988ff3)) (q (w 0x168226fc46509bd 0x2240b247fd8116 0x1ffe0a1812282cb 0x20061098105041d) (w 0xa122fbc5f70b31 0xd141ad48038526 0x201e0cf820c900b 0x202606580c7023d))))) (q (q (q (q (w 0x1fea405c27706c1 0x203609281230196 0x1082407c2370421 0x1d5c22e44218cf2) (w 0x49407186768cf3 0x1d5e40080988cef 0xe623dcc3b50f71 0x842408c0e3075e)) (q (w 0x264409c0e10d12 0x166c0f281db102b 0x161a40bc7fd049a 0x163c40b87fd04a2) (w 0x201a40bc7fd049e 0x108420f48078332 0x7940ed8098883f 0x160e2c185f68843))) (q (q (w 0x161a2fbc5e306a5 0x6640df481984aa 0x1664129858c9037 0x94c2c745998bf2) (w 0x17e61d383da84a7 0x15a240ec29f0585 0x9442d0481f811a 0x262411c5871043)) (q (w 0x7b404c48258a62 0x1fbe3f78586904f 0x262414c0e50421 0x10d2415c1df03b2) (w 0x117a21ac31b08ca 0xaf41dd482d881a 0x20be07687aa8777 0x1462330c4010cc1)))) (q (q (q (w 0x1466232829f05a2 0x16a62d4824f0b2d 0x1182418c0ed1011 0x48a1ddc45f0776) (w 0xf4c16c48338166 0xcfa16cc2bb052e 0x20d6181833b0572 0x41408384630c06)) (q (w 0x20e607187f4906f 0x110c22282990de5 0xbfc13886f48de7 0xb6a211c6f30846) (w 0x42c08f46f584e6 0x31c091483b820e 0xd941e6483d8196 0x2106118826a907f))) (q (q (w 0x1c5e1d387170d09 0x20d622f883508c5 0x117a421c36f07b5 0x2102422c4190466) (w 0xe9c22f484783e2 0x212e0f884429093 0x9d2426c29f0661 0x187c276484f85ae)) (q (w 0xfa61f4834e90a3 0x173a429c0db0719 0xd6a42ac2990522 0x182c08c485786ee) (w 0x5c00a85de90b3 0x5e0f1875e802b 0x16822efc63d0b69 0x17942ac46138c26)))))))) (q (q (q (q (q (q (q (w 0xb8c3ba45e58686 0x216e18d85728c7b 0x9342d0485d8b66 0x21860f1885c90bf) (w 0x108c31686890131 0x219611e809890c7 0x219e09f823d04d5 0x9aa434c19d0132)) (q (w 0x1884435c13f0d12 0x2c40ce886910c6 0x1c1432881bd0376 0x94c188886110ba) (w 0x1c1612a858710be 0x1c16382824d0ff9 0x19ac22182ff0ec1 0x3240914761888e))) (q (q (w 0x19aa430c0cf0ffb 0x5ec107486386f6 0x9ac08e821090d3 0x21a43c9800890db) (w 0x111c42e486f8456 0x2a404c48718622 0x1a6243ac34710e7 0x9ec2d7830d10a2)) (q (w 0x16d4335887100b6 0x16b42c785730b56 0x196c07688730bba 0x99c11682310242) (w 0x21b4043808b042a 0x2443784650caa 0x1e4c133864c8bbb 0x6dc43980ba90a3)))) (q (q (q (w 0x31c409820f0a62 0x177642885dd04ca 0x177400486550c55 0x66c06280988bbb) (w 0x3ac3c9864d0426 0x20922eec8130bba 0x17744098655818e 0x1e4e0a880988bbb)) (q (w 0x107413a482582ae 0x21b6139832490a3 0xc0c22d486f84de 0x1a6e235869a88b7) (w 0x1a62263c469098d 0x93410b469988d6 0x1cce0028732842f 0x218a381c24f0e05))) (q (q (w 0x11bc2e948638126 0x1ad623486b48ba7 0x1e6a306c46d0c19 0x944250479b88da) (w 0x93612687148943 0x11fa0dcc2550371 0x11cc381447f800e 0x936236824c8e07)) (q (w 0x1cc238ac1a304d5 0x10fc1ed4731815e 0x173c1a286e6887f 0x1b9e15d82da8b9f) (w 0x9aa439c34306a1 0x8e413548778cc6 0x764135487983b2 0x21f613d835290f7))))) (q (q (q (q (w 0xb6a43fc2b10549 0x66c0dd486d90da 0x20ac04c826b1103 0x1a24397864e9107) (w 0x2c43288121020e 0x94c32888830246 0x2e2441c81910be 0x193a442c18d000a)) (q (w 0x922327c0b1014e 0x221e04385870d12 0x221c2c18689048d 0x9540fe840d034a) (w 0x7740f38098848f 0x221e05886f28d13 0x217c0f185870246 0x94c4418255048e))) (q (q (w 0x91c397885e848f 0x194404c424784a6 0x1c0cd86ff020a 0x954090881884ab) (w 0x7f40dd819b031a 0x78c397824704a6 0x6f20c6c85f04a6 0xa4c1c14247910e)) (q (w 0x220c2d7425586b6 0xca623283288527 0xe0e42f808d0fbd 0x136a37fc8830b5e) (w 0x16c400f830905c2 0x1ae427384f3051a 0x70428887b300c6 0x9ec19483530c8a)))) (q (q (q (w 0x16cc2e585ab0ae6 0xf4129870508ca 0x48c058809b031a 0x1bfc42f808b04a6) (w 0xbb4313401f8526 0x11dc14683090862 0x16403184f30a8a 0x14442e287b300aa)) (q (w 0x6432486450652 0x16ac2b9800904f6 0x6638284650b96 0x7c14986ff0136) (w 0x2c442f808b031a 0x16cc1298123015e 0x3ca00fc819031a 0x8e1cc83970046))) (q (q (w 0xdaa01dc02f0075 0x2bc004403d855a 0x6740dd4063837a 0xefa0c6c44301e7) (w 0x1892146c399056a 0x200c1b0429383b2 0x94c149885e855b 0x16c2149c819003e)) (q (w 0x67404c42e18ee2 0x6ec2d988870613 0x217c09f8145037a 0x206400f82530526) (w 0xe0c00c42938782 0x26c0458293084e 0x94c0ec87c5037a 0x26440c80070006)))))) (q (q (q (q (q (w 0x206400f8145027e 0x7c31288188033 0x7640bb80628527 0x206412980190526) (w 0xa7c1c8401990be 0x52c00c85ae84a7 0x6600f881910be 0x7e116822b0131)) (q (w 0xf6a00bc151002d 0x107c3ae42938726 0x5d404c4329876a 0xe0e09f875e86d7) (w 0x1b0a20fc48b07d9 0x51413543e587ca 0xd94219443183e2 0x171605683488a8b))) (q (q (w 0x11e634c84790d35 0x6ea2e5c14d0241 0x2ae055862786d6 0x191614b8295088d) (w 0x1ae6146810b0731 0xdaa36ac2e30da9 0x2b60dd81bd015a 0x131a245c48b098d)) (q (w 0x114a37fc4690a9e 0x13642a6832f0cc2 0x111a330c5d50bae 0xddc382c4430f16) (w 0x16c2ed47b383e2 0x6c22edc1d10636 0x212c413480382de 0x8cc10748198886)))) (q (q (q (w 0x212e27382c8904f 0x29c0de485f8baa 0x262443c1e51107 0x6ec444c19f018e) (w 0x20d41ee488b837e 0x223e2e48118911b 0x224622f83d50885 0x9aa36ac3430da9)) (q (w 0x14d41f548919122 0x45229ac34310a6 0x2242299c3eb0a66 0x9ac0a886d70ea2) (w 0x1b023a8c7670daf 0x1b5c1bd844308b2 0x103422146d78ea2 0x6412b858a8ea3))) (q (q (w 0x7b41da80988b17 0x6ba448c6d703e2 0xd0c05188530d22 0x9b2348c16f04ae) (w 0x30c1b682ab05da 0xe441f783eb050e 0x1a4408a835106aa 0x178c30c834301b6)) (q (w 0x12cc33884b70a3e 0x95c051816f035e 0xa1e36586d684db 0x3a1b6c23108bd) (w 0x34c08f469186de 0x10ec3ae48938136 0x8f40a886d707b6 0x58a143c891050e))))) (q (q (q (q (w 0x643ea41638146 0x45c30582c48daf 0x6423585588c17 0x12fe00c84be8fab) (w 0x6f2130c13304c1 0xddc3c340ab8156 0x184c20c86409123 0x225e20a85b0912b)) (q (w 0x10442d848998b6a 0x11ac20c85b49137 0x3ca44ec5af0ca6 0x134022489f8346) (w 0x24423e816d05ca 0x36406a809d0142 0x1b3c25581170232 0xc402d807508ce))) (q (q (w 0x15a42b9857b0b36 0x2340458087041e 0x1fbc2c3819d031e 0x9ac093889f0b1e) (w 0x11d2450c1a50346 0x6c418584dd085e 0x11ec25984ed098a 0x5b4172804d008a)) (q (w 0x284048849108fa 0x36403a805b013a 0x5bc44d404581aa 0x120c0d981b50cea) (w 0x2262026c119094a 0x81c104821f02de 0x11408b84a30c22 0x166c02d8075009a)))) (q (q (q (w 0x83c2b9857b0062 0x56c2b4808b010e 0x49c450889d0782 0x6740c7825904d6) (w 0x1fbc2c381a3034a 0x15ea022c89f0b1e 0x134442e80830d7e 0x188c2da84670bc2)) (q (w 0x100420884150b66 0x11444a85a10fde 0x83c2cd404d913e 0xfb406ac16f0143) (w 0x16c4171855b0cce 0x1fbc0228895009a 0x674200889f0b1e 0x1e5c2bd4045834a))) (q (q (w 0x13604580830b42 0x1cd206cc2e30fa1 0xa7c2db416d8802 0x96616382c504f6) (w 0x1852172c0cb02b9 0x6dc08f442f8396 0x183c19841b7841a 0x11ee058883a88eb)) (q (w 0x262110c2210445 0x952111c141028e 0xd4212ac35b10c2 0x3bc09044918146) (w 0x16de1b7844289bb 0xd14307c0a910ad 0x210c083866a8d7f 0x17ae18885ea8fa3))))))) (q (q (q (q (q (q (w 0x114242bc13d0fd9 0xbec175454f8a9e 0xe24198489587fe 0x7b4222438988aa) (w 0x66431648998822 0xbb4205489d8336 0xdec39d8446913f 0x1a1a450c1f50766)) (q (w 0x642eb46878336 0x229609386149147 0x118233fc0190cfd 0x5bc25f48a7881a) (w 0x132c25e867e9153 0x151623785449157 0x932456c71b1119 0xd0442948af8266))) (q (q (w 0x6406d86929163 0x1a0e00c86828d27 0x227e1f5889f07dd 0x2062459c3450fd1) (w 0x1240c3481986ee 0x22d61d383dc830f 0xe6a45bc21d0e19 0x1cda45cc1030216)) (q (w 0xede1ee83df076e 0xedc16ac2d5109d 0x213e06d82028e6f 0x101e229879b080d) (w 0x81c101804102e5 0x67421141738032 0x67c22f44238de6 0xd0c1f7479b8346)))) (q (q (q (w 0x22f638d88349177 0x12743a8829906fd 0x22fe19a868486ff 0x17d2460c0d10dc5) (w 0xbcc20448c38c36 0xe9221bc433086e 0xb5c1ef43a58a4a 0x10641dd452586e2)) (q (w 0x1a3614f868c918b 0x17ee06d87c70bf5 0x2623b0c76107b5 0x38433547c7846a) (w 0x84c082824a918f 0x41c108424b841e 0x18ac311870a9193 0x107c263470b8b42))) (q (q (w 0x16c420fc40305c6 0x6ea263c1670302 0x1c2c263824b0a62 0x20c2bd82250cb6) (w 0x16d42d985a10c26 0x2641bd85928497 0x44c0918586898f 0x218a089c1270136)) (q (w 0x4e4131470b81da 0xec41cd41c7838e 0x232e1bd87608763 0x3b410887bd0425) (w 0xfcc1fa839c8f7b 0x434084884287e7 0x23360f481ba87eb 0x233e409888706d5))))) (q (q (q (q (w 0x199c185816d07d9 0x17542ad81c109e6 0x4c42aa416d89a6 0x4e409b840691a3) (w 0xb7c17184cb0a9a 0x4de28385d70aaa 0x204c09b87bd0b59 0x196c11288d10b0e)) (q (w 0x109c30980830af6 0x4de2da85a10496 0x4e604485690c56 0x4de04481370ad1) (w 0x9442c388cf1199 0x92c2d08139026e 0x4e60ab88ca826f 0x92e3af81030d55))) (q (q (w 0xd7a09bc08b026d 0x132c332440786ee 0x11ac2d746658bae 0xbf414c83248ebf) (w 0x111a3dec4450886 0x50409048cf864a 0x16542b648d381c2 0x169c2b845958cfa)) (q (w 0x39c3fa45a78cfa 0x235609985548cfb 0x235e20c81ef0889 0x236611b82330131) (w 0x842210c4210375 0x10640c5800701ea 0x1c9246dc8c90776 0x8dc4644725846e)))) (q (q (q (w 0xd1c1d6873a9193 0x1d4418f83770a4e 0x5f404c81f50d66 0x235c0c5431f881a) (w 0x3d41d980070e76 0xeb6464821111b6 0x128609880310941 0xcd42d882e30a0d)) (q (w 0x2324231882d0b5a 0x2342392c2370e4a 0x103418f845f042a 0x98c0d6811891b7) (w 0x5b423384d10956 0x59c46d85b105c6 0x5b601881310b1e 0x84c10a80d30941))) (q (q (w 0x15a4392816d041e 0x161c09b80890b42 0x105c45e83b682db 0x2324108875d0206) (w 0x8cc1d644a1846e 0xc7c45083a70132 0xe6c12c431f8942 0x14dc105835f09ca)) (q (w 0x141f688350d5e 0x19143dd80c505c6 0x16c40c584010596 0x110c1ec83db088e) (w 0x2640fa837b0ea2 0x12840b3831f108a 0xb840d5825a84b3 0x13bc26582e307da)))))) (q (q (q (q (q (w 0x16c420083110ce2 0x111c25184a50ba2 0xdec08b87510886 0x85446c80d303ea) (w 0x16bc12c820f0426 0x15a423981310062 0x4dc04485a10b1e 0x10ba0b6c16d0b0e)) (q (w 0x16cc2c785690262 0x161c04485a104b3 0x2aa0b6c16d0c82 0xc425340ab83d2) (w 0xc7e2d085690262 0xf6a1d6c09b0b0e 0x2643b180c51142 0x11cc2d784a10156))) (q (q (w 0x6f40ba83ad0b42 0x4dc0f480890376 0x23243fc40ab82da 0x8dc10780990302) (w 0x7940ed8099075b 0x6f404d831e8943 0x161c09b80890942 0x2ae055864102da)) (q (w 0x2aa09bc0930759 0xdac21040ab9046 0x15a410e88d082db 0xc7e309859b0b6a) (w 0x15a4098861b0099 0x2ac2c385830b36 0x28c4478352809b 0x1c041b185ab04f6)))) (q (q (q (w 0x1faa1d6c3a70c0a 0x362210c0a310b2 0x16c4200867f0cd2 0x16ac1b788b30efe) (w 0xe9c1d682cb0842 0x86c03a85fb0b5a 0x16bc2bd80310262 0x11cc041858f0ad2)) (q (w 0x161c18f804d0b36 0x13604480ab0b06 0x2ac2c182590b0d 0x1684044804d0c82) (w 0x9660b384be809b 0xc7e08c867b0409 0x2342098c1310062 0x2242bd85690436))) (q (q (w 0x160c2c3859b0106 0x26c09843ad8156 0x86c0de856900ea 0x59c041857b0112) (w 0x19042cd81e9119a 0x2ac2c18587075a 0x17140de404d809a 0x22d438d87ba8157)) (q (w 0x1682098c3a70736 0x7040de404d809a 0xeb608c82630136 0x46a250c36f088d) (w 0xdac41344a781a6 0x8d4414436b8132 0x160e1bd8446846b 0xcf6121833d0fc5))))) (q (q (q (q (w 0x17161d782431059 0x23522e8c1e50e41 0x31c1ad45fb88e6 0xa7c2d6461b81a2) (w 0x160e0fa85828cd3 0x19ee0f784110889 0x94a392c0a310f9 0xb8c1f7475d81b6)) (q (w 0x414011476382de 0x12430047e38732 0xfe2414c3f707f2 0x11f2422c3f7030e) (w 0x110a42cc07700f2 0x9bc2f3487d8822 0x223e08180988bcf 0x22c02648a1819e))) (q (q (w 0x22f60518872809b 0x262464c23d0651 0xeea466c20f045a 0xfe2468c0970472) (w 0x1ac246ac19b034a 0x36c2de46b186de 0x25c0af459f8b3e 0x3140de45bd812a)) (q (w 0x1f2e06d87ca91b7 0x118246ec15104d5 0x238620c88df8f7a 0x1de2471c3a70edd) (w 0x236c135477983ba 0x3240de48e583be 0x1e64083871c91cf 0x1e660bc81ba8e3b)))) (q (q (q (w 0x922474c14f0131 0x24c04a8249810e 0x1e7c1be832491d7 0x23221bec751093a) (w 0xe9c01148c9812e 0x78c00b862691db 0x189e11e88dc802f 0x1d923c4c7890775)) (q (w 0x10343794765847a 0x23be1b285d891bb 0x24c0ab83730cd5 0x23ce085815e91e3) (w 0x22160dd88850379 0xf8247ac3a1089d 0x55447448f7877a 0x81600c820491d3))) (q (q (w 0x822103c019040d 0x6410142098032 0x215e23988568407 0x632464c2871191) (w 0x2543d9418d83ba 0x17d623985f48f67 0x4da41fc46f107d 0x93c0e34137812e)) (q (w 0x23e60cf8880838f 0x222a194c0970651 0x6423a488b820a 0x23ee0f3872088eb) (w 0x10ba0b1c25702c5 0x64375442f849e 0xf9e00c83e68dd7 0x200a09cc2870271))))))))) (q (q (q (q (q (q (q (q (w 0x9442fa48038032 0x213e00c884e8beb 0x1542217c471085d 0x54c39b455188d6) (w 0x108612b84208e6f 0x26237ac2710de9 0x16f443d48fd820e 0x40c07a45bd8472)) (q (w 0x240600c859a91ff 0x15fa000c00102e1 0xc0c1fd4171810e 0x240e11084da8aff) (w 0x8de108823706d5 0x8de11b80e506d5 0x19921b5c4850be9 0xb8c45d448584a2))) (q (q (w 0xc3413d85ba8beb 0x20c32d45bb8ee2 0x175c265872a8ccb 0x1a0408288ec8e57) (w 0x23b602481ba9177 0x14aa482c34304a5 0x4cc1e6448b8916 0xfa61a183e8920f)) (q (w 0x89611284030c19 0x1a4035804f0029 0x13e1b78738802b 0xdbc1ad80c510c5) (w 0x5ac336406b8d22 0x18361d3850082d7 0x1d022d3c5a70b19 0x87c23a46918032)))) (q (q (q (w 0x19823a0c29f00ea 0x96603a801904b2 0x1bb2330c0db0e81 0x70434847418822) (w 0xae42a14909888a 0x242e1bd874a8a87 0x24362d683a10b5d 0x6ca12cc21f04b1)) (q (w 0x2422487c1cf013e 0x1a32484c4530802 0xa7c361468d8742 0x1d410d84748d87) (w 0x16b42bd829f01b6 0x244603a857a88eb 0x1492489c14d0245 0xe9c38d4915829a))) (q (q (w 0x1da61378768922f 0x98248cc4750b41 0x9442fd426184a2 0x246e0be87fa8bf7) (w 0x15fe13a82f90afd 0x246e108891b041d 0x16d2203c0a9080d 0x33c08f491d921a)) (q (w 0x248610a8210923f 0x28c2c9492384be 0x1d7c2da45b98b72 0x2496065837e8ebf) (w 0x127e14f849f0659 0x1e1a493c4d90ba9 0x7b420d478786f6 0x7c43c687868837))))) (q (q (q (q (w 0x1e36143809506f6 0xc2a494c4f30619 0xeda243c465090e 0x143437c43b782a2) (w 0xa6c16184e309d6 0x6ec0cd888489c7 0x40401e4017802e 0x7da01ec3d1079e)) (q (w 0x36c30541018346 0x1f142c346f9853e 0x986130825f0382 0x47c15680e30695) (w 0x1ec2442c1411066 0x105c37647b1876a 0x1c0408586c49257 0x24be1d58842925b))) (q (q (w 0xeb626884ab0759 0x262238c4710e55 0x1cae07588130d16 0xd82498c1e70375) (w 0x2cc2ee49338162 0x6ec0828888926b 0x6042a586a90eb2 0x1aa617186b68a97)) (q (w 0x6fa35bc1db0375 0x159c2224759816a 0x22260d2819f0a5e 0x24de16e82e30fc1) (w 0x96c10281ab0615 0x13f4268848909de 0x163c49b87910a06 0x854093846511f2)))) (q (q (q (w 0x15ec03a819b066a 0x2640cf84450622 0x23643d8833b0b36 0x184c1ee845f08ba) (w 0x16bc1ec837b004e 0x13f632085a108e6 0x118c2d683350da9 0x16c40818109056a)) (q (w 0x103404c82750692 0xdec27e8419082e 0xf6401385ab06c6 0x184c32083dd0e02) (w 0x13f62d084730b5e 0x22ec1cd84e30691 0x9ec2e5858708ea 0xb2c23985af0dea))) (q (q (w 0x1da441a82b9067e 0x2364301859b0b56 0x1dfc359809906c6 0x20d449584171112) (w 0x184c3208769067e 0x159c15c84730b5e 0x1b2215cc4fd0b42 0xe6c340829b0682)) (q (w 0x161c018849f0b5a 0x16c4081814305c6 0x15a4200840d0132 0xb5c3bf80cb0f36) (w 0xb2c38d82970c8a 0x1a0438485ac852f 0x1bbc2d8834905c6 0x90c41b85ab0572)))))) (q (q (q (q (q (w 0xa5c41a82cb07ea 0x184c32084730b5e 0x233a15cc4fd0b42 0x5240658417009a) (w 0x2641bd83db0efe 0xa5c41a88890572 0x11cc2d786130c82 0xc9214bc5a109fa)) (q (w 0x32c02684470c8a 0xae61bd83db0292 0xd8c13d83e90b59 0x4141ed85ab0262) (w 0xae404c810907ea 0x100420b82e305aa 0x118c297845d0b62 0x190414b83350dde))) (q (q (w 0x13f423985af0c26 0xd7c2d541318b42 0x96a14bc27704f6 0x13940d982c70226) (w 0x13d427884d10976 0xb2c2328297061a 0x31c10a81c10622 0x2640f3858f00b6)) (q (w 0xed42b38461033e 0x1cec2b983d30886 0x11cc2d783b30aba 0x190409886130b42) (w 0xa7c27084c884b7 0xa3c1ac85ab0686 0x103413a85b10696 0xb2c1e9825b082e)))) (q (q (q (w 0x16b41d9839f0c82 0x168423985af074e 0x16aa12dc6130262 0xd6c43882d78a2a) (w 0xdec1ef80c50196 0x103404c85b10696 0xf7a1e9c5ad0832 0x6ca1f4c37b0fe6)) (q (w 0x9ec25d85ab0d62 0xcb43ba850304ee 0x24dc2c7833500b6 0x67c0cc81dd08c2) (w 0x16c223ac4650382 0x118428a849f91aa 0x1ef418885ab068e 0x26423a84450b6e))) (q (q (w 0x16bc03083d307d2 0xf4e2d6829f08e6 0x1cec2c188d70131 0xe9c1cf83d287d3) (w 0xecc1f4857304b6 0x168423985af076a 0x4c632086130262 0x118212dc2e30665)) (q (w 0xacc15243d3833e 0x11d63f385b087d3 0x1194051816f0a65 0x15c402d858c89c3) (w 0x13c62ca85a689c7 0x182a243c16f090d 0xd1c29344fd8062 0x145600d84768a07))))) (q (q (q (q (w 0x18ec370874f0695 0xb8c187452f86f6 0x166c282857a8a67 0x20d22aec1310b42) (w 0xac42804583874e 0x79c4414595872e 0x1ba414783588b4f 0x182e09e83ce851f)) (q (w 0x10ba12cc33904b1 0x1894091442f827a 0x1906279830e8c27 0xfea340c7d30d9d) (w 0x1562358c1a50336 0x143c2ac46c989ca 0x1b861b983de8a1f 0x1aaa380c19f0f1d))) (q (q (w 0x7b443e470981c2 0x1dd602683248e9f 0x4062208101088d 0x153a3bfc3f509ad) (w 0x1ef22a7c3a108d6 0x1e3e206849d0e76 0x1ec60be88d5041d 0x47a3e9c10d0f41)) (q (w 0x11cc46147e791ba 0x20d607689228fe7 0x231241bc4310131 0x2a4091487d812e) (w 0xf6c3fb866a9113 0x1fde49a81228cd7 0x1e2e2db878b0941 0x143a461c0951235)))) (q (q (q (w 0x4143fa450f853e 0x19ae463866a8feb 0x13220f5c1eb0c59 0xb3426d44c98d92) (w 0x86c37542cd859e 0x1a2c05d42cf80ea 0x24a42ea48c5824a 0x8a424748c784f6)) (q (w 0x42404c4227844e 0xe9615583a48453 0x1922247c90d107d 0x9ac3114649860e) (w 0x4cc08a48d58382 0x248e23585d491af 0x4fc070822d036d 0x33c30241b78706))) (q (q (w 0x3142f7422d916a 0x8421c1c0ed0242 0xbf43e740f181e2 0x192e32585aa8c0b) (w 0xb82299c27b0a65 0x1752494c55b09de 0x241a495c1311042 0x4c42d085af123a)) (q (w 0xfb617183ec920f 0x16ba3f8c7f10b41 0x1e2c05c49398fbe 0xdec38240b9837a) (w 0x2b4211470583ce 0x70405c85ae815b 0x175c2fd84cb04be 0x85404988210262))))))) (q (q (q (q (q (q (w 0x1efc09085870b42 0x5d407282350422 0x6f205cc1810006 0x2640f38705015a) (w 0x2e2056c1750302 0x2e605680e50d56 0x92a072c6a90b61 0x155c295423583c6)) (q (w 0x16d42b982e30d4a 0x78c2ef85b30b62 0x6040b3824b0382 0x4da0dbc1b7009a) (w 0x26209bc1b7046a 0x5d411881b791ca 0x5d40db4235826e 0x196c20f452b826e))) (q (q (w 0x8bc2d985b10b6a 0x6040b3852b042a 0x3b41cc422f846a 0x8d4056822e883f) (w 0x4de0dd80ad826e 0x4dc0ec81df1199 0x13ac29340ad815a 0x20fc4518528826f)) (q (w 0x8be0bc86b683bf 0x21aa11ac0b10c25 0x41c32744eb83c6 0x23ba295c6130242) (w 0x166c2d5801910b6 0x7040f082350b66 0x25c32985af10d6 0x14aa0f0c4eb015a)))) (q (q (q (w 0x13ac0f0813f012e 0x2640ec888083c3 0x117a11ac1e10ca2 0x123c2d944eb81e6) (w 0x6ec08e8423051a 0x16d43ea8659037a 0x16bc2d5834909d6 0x21ec3e281270f32)) (q (w 0x2640ec82350c5a 0x2b42cd81e10ca2 0x18fc09381de823b 0x16bc123887b0b66) (w 0x22740ce819b0b56 0x2640ec81bb0f8a 0x166c08e839f0ca2 0x9aa08ec1e1015a))) (q (q (w 0x77e0f180ad0492 0x2640ef826711c9 0x78634985ac83bf 0x14ea11ac1e30379) (w 0x36c34983c70372 0x16b429a864b07d6 0x166c2d785ab0b62 0x59c056811d0b0e)) (q (w 0x85447d82871262 0x2ac3f181e304d6 0x1bcc46e840108b2 0x23ec46d826b046a) (w 0x47404c81df050e 0xc7a055c1e3015a 0x15ec0de80750136 0x15a42e180870062))))) (q (q (q (q (w 0x166c00c81e3011a 0x2b408e85870b5e 0xacc20b833e8373 0x16d445c876508c6) (w 0xc437c821f0b5a 0x6404387df0af6 0x15a40858127042a 0x161c10a872f029e)) (q (w 0x474056859b0156 0x59c0dd414f8b5e 0x53e0f1814f0372 0x197404d87cb0b59) (w 0x1eec2b481bd0062 0x6408e8587011a 0x59c10a80ad0b36 0x43438d83dd0376))) (q (q (w 0x78c0a7815104d6 0x96407240ab8156 0x16d42bd801900ea 0x2b42ef865b0b36) (w 0x118c2a182da81cb 0x3941da871b07ba 0x53e0a8808d010e 0x53c11e823b01c9)) (q (w 0x6e60f0859a829f 0x15a42d680310f95 0x17e40dc84650b36 0x6ec04d80c902ce) (w 0x2640ab808d037a 0x2b42c382150492 0x2ac08e814f1056 0x326055814f036e)))) (q (q (q (w 0x4641b1809b052d 0x1f7c01887ed058e 0x196404685c30ad2 0x17542ac84ab09ce) (w 0x166c2d7801908ce 0x4742c380c90ca6 0x15ea055c0ab015a 0x166c2d685b50cc2)) (q (w 0x4742c380870cb6 0xb5c2d840c9815a 0xe7c1ea86e90b5a 0x1a1c22f834b0ed2) (w 0x6ec42e819d02f2 0x8e443c8287010e 0x76408e804d0192 0x3cc42440c98156))) (q (q (w 0x46605581d90472 0x5c01183d510f5 0x1e642db84430692 0x3cc0ec8097012a) (w 0x32408c808701ca 0x2ac0ec811d015a 0x32611c88e0802f 0x47402686530ebe)) (q (w 0x39600b80ab03b2 0x2c415680030ced 0xbfc32b832481e7 0xc3208cc5b70942) (w 0x3843be414f80b6 0x17ba0bcc121003e 0x29c09141b7926a 0x6e604685c2814f)))))) (q (q (q (q (q (w 0x23420ecc40d0f11 0x2620efc0990832 0x59c49b41e187ea 0x396072813083c7) (w 0x1a420bbc1db02ed 0x95c2f8423588da 0x91e00c87ca8477 0x1412124c4690d49)) (q (w 0x94446b428d8032 0xc7e3e9841e85af 0x23d209cc1f10271 0x11cc13043c788d6) (w 0x107e0a4888884c3 0x1b8a128c2510759 0x3b409043ad86ee 0x4e604981388847))) (q (q (w 0x1182234c377068d 0x146c08d446b91b2 0x2342de446d871e 0x1eaa055c11d0156) (w 0x13ec1f3411d81ce 0x228c367854d0c22 0x166c2d8857b0032 0x21c05580e50b6a)) (q (w 0x166c12c857a88e7 0x11cc043848f8b6a 0x2ae05680ab01ca 0x2aa056c3bd07b9) (w 0x19c41f64017802e 0x2641b987a68157 0xefc28040e59072 0xefe35c812086e7)))) (q (q (q (w 0x16541ee88a107b1 0x4821ecc2b50752 0x11ce04c83ed81c6 0xade16082b7072d) (w 0x143a160c0c50dbd 0xe5e3af85ad123a 0x13ae45386bd0ddd 0x1bba1ecc3d90c19)) (q (w 0xb12086c8a7021a 0x159c3c242c58f06 0x190c187450585fa 0x1fe03f82448a37) (w 0x91620886e50739 0x142641f85090db9 0xb8c3b98065061d 0xc409a842080cb))) (q (q (w 0x1086493884c826b 0x14ae13d83430db9 0x1b7229ac40d0d65 0x55c370454384f6) (w 0x19fc29680d88aaf 0x262296c6710c22 0xb4430545678a6a 0xf4e0d183d285a3)) (q (w 0x29614080a506a9 0xb8c3b886390f21 0x5b6443816c8b2b 0xe2a2dec3e30e79) (w 0x1b12153c2a7055e 0x1cfa2f8c8430576 0x182e453849d0a6a 0x1112309c8f10f25))))) (q (q (q (q (w 0x48402646399052 0x182e086860a8c7f 0x190e1d387190c19 0x211a327c22b0f51) (w 0x193e3278099124a 0x19463d1885504e9 0x102a330c0170b41 0x2ac367440b8a82)) (q (w 0x166c12685b48157 0x16bc45785b48cef 0x13cc18546878b36 0x1a4e00287308d23) (w 0xe6a34ec0950d39 0x2cc12a46a58756 0x27c32485d88d6f 0x12ec1b281cf121e))) (q (q (w 0x121a0e7c46f08ce 0x1dac223446f85c6 0xf2c2d7448786f6 0x16cc1b78939123a) (w 0x11942258573086a 0x19642d5858f06c6 0x22c32d832d09fe 0xb8c2258087011a)) (q (w 0x18740cc888e8797 0x1b6c32388c10246 0xd2c0588933055a 0xc2ee8124886b) (w 0x203403140eb81d6 0x18f2031c005015e 0x222c107463d84f6 0x6fa323c7550426)))) (q (q (q (w 0x191c057806302ea 0x2404315806381d6 0x162c2c340af9046 0x5d600b87ee81d7) (w 0x99c10841bf815e 0x642cd80ed0846 0xcc22c5c1bf015e 0x13e406f832d0086)) (q (w 0x3ec294802f0056 0x11e434d84df0a32 0x16b44868569053e 0x162c0df81110032) (w 0xf0449c80870cb6 0xbe057844b011a 0x34c09040fb824e 0x3ec0df851f071e))) (q (q (w 0x19a1e0c3a1053e 0x89c23b80570026 0x1154021807300fa 0x13fc2a9884d065a) (w 0xbc09d83c10926 0xe842b4857b0b1e 0x162c23285ad053e 0x5c043865b011a)) (q (w 0x1152017c0af0896 0xe841e085530df6 0x119401785ad0382 0x112c043865b0b16) (w 0x15ca017c0fb015e 0xbc05780438116 0x4e009803a805f 0x196c2c586d50795)))))))) (q (q (q (q (q (q (q (w 0x2bc2258017010e 0x7c48d403b853e 0xdec212850280af 0x19ac02b809511e2) (w 0x1bd405640578296 0x234384805704e6 0xec33540578296 0x162c2d680570b62)) (q (w 0x112c48085af0296 0xee05781bf005e 0xd8c2d7814b0cd5 0x162c480802f0076) (w 0xbe22580af037e 0x16cc33a885d0bb1 0x5c01785df0b1e 0x22c225866b06c6))) (q (q (w 0x18b407086ca8077 0xec431801f0242 0x176c2d9403b8896 0x16b202bc58f0ae6) (w 0xbbc03440678842 0x2cc0924015802a 0x48c489808e80e7 0xee0a5803a811f)) (q (w 0x3b440386c70885 0x2be18d814e815b 0x118207dc9170b05 0xcd4238413b883a) (w 0x24b41b7828e829f 0xbbe1b787d0844f 0x17ba07dc0fb1169 0x1b2440e431b8166)))) (q (q (q (w 0xf0610e89088743 0x122436b88930405 0x14021e5c16f0976 0x1ba216cc2d907ae) (w 0x2172149c2d90526 0x48a16cc3110202 0x1e841dd43d78caa 0x83a20ec14b0462)) (q (w 0x26420e8231033a 0xf5c135441d828a 0x203a1ebc231083a 0xf5e1eb841d81c2) (w 0x12cc338864b07d5 0x1a5400b858f0362 0x108600b84650b1e 0x3c21087ef0155))) (q (q (w 0x16c4049862902ce 0x7cc21d84010696 0x9ac0e080970ff2 0x180c08382310206) (w 0xf5c00b880f01ce 0x170c14f84fc8843 0x24e42d685690b5e 0x103443b44258b0e)) (q (w 0x8c400b86030206 0x11c6369857288ab 0x108404584550d55 0x1fa41c9864e8843) (w 0x103441683bb1166 0xa1c2108231002e 0x69e0f681a688ab 0x32c06786050891))))) (q (q (q (q (w 0x8c40438099108e 0x210404688f28893 0x18a422480950332 0x233a1b6c28706da) (w 0x32c06783030ed2 0xdb420c8099108e 0xc0e21083d7010e 0x163c2b481350b5d)) (q (w 0x4d649c85870b56 0x1c07a839306b6 0x3140aa86290a16 0x2641088847019e) (w 0xc0c34b87070e86 0x8c400b828708aa 0x18a207ac42107ae 0x16c2c9415582fa))) (q (q (w 0x1a542c743038aea 0x9ec186436d802e 0x6cc25c84f30893 0x16ac2c7857303a2) (w 0x5d42c385b30b0a 0xf5c00b80f510ba 0x5c2c7417586da 0x6c40b3820e86db)) (q (w 0x19d417084f50976 0x5c1eb82310fde 0x55407a885d06da 0xb6e35d82da82ab) (w 0x1dbc13582bb018e 0x55404c81570aae 0x5d404684210462 0xb820aac36d0d2a)))) (q (q (q (w 0x13cc0bac57300b6 0x16cc3f7847085c3 0xf5c118820f02ce 0x3d4329836d002e) (w 0x1d7c07ac08b02aa 0xf5e3e481558262 0x2641a583f10eb5 0x5c47885b700d6)) (q (w 0xfc609887d70bbe 0x177a1b6c36d0261 0x108609887c901ea 0x4c409686ab0131) (w 0x9bc14a88f688e3 0x1e1c22182ff064a 0x1aac238826506f6 0x11c609882870422))) (q (q (w 0x108404587c901a6 0x4c223cc13107ae 0x18f42d8401f803e 0x16ac32d86690f5a) (w 0x5441f88099068e 0x16c23c826902ae 0x21c3e4811106da 0x1084143808b0ae6)) (q (w 0x6d21ebc13107ae 0x172445e43f180b6 0x11e635384218476 0x4c4021c05b0085) (w 0x120c0da849386da 0xdb411d80a3094a 0x7b40ce85b70b56 0x59c23285df0132)))))) (q (q (q (q (q (w 0x4c40a88157024e 0x213c03e8208833b 0x12cc24a861100d2 0x15cc42e81b10972) (w 0x21c04586750af6 0x59c23280f50b36 0x67414380170b1e 0x124c09883d70b5a)) (q (w 0x23fa03ec75f00d3 0x1e24108850b000e 0x1e0ec8131002e 0x764003887d0311) (w 0x44409880170ca6 0x2232003c07d00d2 0x207a034c26f0766 0x67608d807d8062))) (q (q (w 0x9dc1ae827b0b55 0x13cc1c6830d0682 0x12dc25c839f0a3e 0x34406381b107b6) (w 0x15cc0fd885d00b6 0x7042c784650116 0xf5c1438131002e 0x4c4135819902ce)) (q (w 0x6c20fdc5ad000e 0xe3429184bb00b6 0x180402487db0682 0x1194416839f02aa) (w 0x163c2d681c102ce 0x194c0f98573002e 0x3d40c4435d8262 0xf5c00b81fb06ba)))) (q (q (q (w 0x1c098826b0332 0xd7603e813083f7 0xb6a249c4650969 0x28c2d5892d0be2) (w 0x2341ae84930136 0x177c1b681f10132 0x9ac0e081990ebe 0x1c0b383d70262)) (q (w 0x11a43ed400783f6 0x206404c41fb8ea2 0x10343ed82db868e 0x8f43b681890092) (w 0x5c329875f0462 0x2112024c19b0262 0x1dbc1cf84591162 0x124e0988231002e))) (q (q (w 0x124c2d580a307e1 0x130c260851f0906 0x166c04582030ae6 0x8f40c480990b1e) (w 0x59c00b84650462 0xfc6098819b042a 0x4c423280430369 0x4c447881e08927)) (q (w 0x18bc24944b58bbe 0x8540b3859b0406 0x22c238449386da 0x124c105801f02ae) (w 0xdb425a85ab0146 0x16b402483f10bbe 0xf5c09880070336 0x177c0ab8862800f))))) (q (q (q (q (w 0x1c40b4419b8262 0xc3c0e682810af6 0x120c27782070366 0x46c25184a50c22) (w 0x16c0518465048e 0x104404c80f90062 0xf5c1ff83f905ba 0xd1c1b685ad000e)) (q (w 0x21c2cd819b069a 0x177c098808d0ad2 0x15cc0cd801f042a 0x5bc018824680e3) (w 0x2342b480710b62 0x28c10a85ad0262 0x66c00f859b06da 0x12d2038c1310116))) (q (q (w 0x1c42d5836f0e02 0x1d3c1a540718bbe 0x82e00b836f00d6 0x110c20084e10141) (w 0x1d3c2d88343000e 0x44410585ab0b5a 0x177c0f6826b024e 0xf5c1b6813100e2)) (q (w 0xbdc02380508143 0x104444c81a707fa 0x2841b184210b62 0x22c10583470b56) (w 0x7b4043826b024e 0x16b400383d70222 0x1c4098836d0bbe 0x28600383f880a3)))) (q (q (q (w 0xb4014805302d5 0x46c0d981af005b 0x4bc28984ab0976 0x2842d88421117a) (w 0x22c0e0843b0ae6 0x544046826b0ad2 0x16ac04c80a301f2 0xd8c1b7837b068e)) (q (w 0x177c2d683d708ca 0x144038813106da 0x16b433483908143 0x6bc097802c82d7) (w 0x12ec11d811b0366 0x15cc0b585230956 0x9ac2b4808b0382 0x54404680a30686))) (q (q (w 0x1ac04c85ab01f2 0x11941f1834b0f1a 0x16b41eb8111002e 0x1c409885df06da) (w 0x16c1b6402d80a2 0x1864018811a825f 0x15cc09781b3096e 0x9ac2b4808b0382)) (q (w 0x66c04c8151011a 0xdb41eb84650146 0x4be02880710262 0x9dc13a85eb0619) (w 0x6cc04d835f0d76 0x147402d84bb09de 0x5ac0e085730a46 0xd042f8826b0116))))))) (q (q (q (q (q (q (w 0x16ac035861307be 0x119401685b1025e 0x177c1eb8111002e 0x144038813106da) (w 0x8e409d402d8142 0xed41d9809904ea 0x74423740518262 0x163c2b9885d00b6)) (q (w 0x4c2035c131002e 0x1d9c09840718116 0x1ac2ca81708143 0x163c2b9805b10ba) (w 0x4c2035c131002e 0xf8c3fc412f81ea 0x4c40ab88ac8277 0x12a427387ea82d7))) (q (q (w 0xb542b480310236 0x163c05184650596 0x1c920b8c131002e 0x5c2c784a50a1a) (w 0xf840ce83630262 0x1c23282fb02e2 0x16ac051834702ae 0xf5c00b858f0ede)) (q (w 0x1f412341718262 0x5c2c780a302de 0x5c42d8407d8262 0x8543b785ab00fa) (w 0x16b40b582310b36 0x11b203ec131005a 0x11941ae816b853e 0x1f41cf85ad07ae)))) (q (q (q (w 0x4c400b858f0146 0xa7c162838e82e3 0x16b41eb835d0337 0x1b84165807d073e) (w 0x4c40ab81710b56 0xf5c165819a80fb 0x28c0b541718b5a 0x16b41eb84650b56)) (q (w 0x5ae09880170b1e 0x1a3c1c68341001d 0xf7c09381170946 0xf5c088846506e2) (w 0x4c403e80170b5a 0xb220cdc16b02e2 0x148404d84e71016 0x119414f838f08da))) (q (q (w 0x16b41eb83e30696 0x544034416b82d6 0xbec38f82750132 0x1420cec1310142) (w 0x49c1ee80690afe 0xe3429184ab022e 0x5ac2d8819d0682 0xf5c23281710336)) (q (w 0x1f405085ad000e 0x11422f4051805a 0x4c405081510132 0xd74028839f0222) (w 0x262022c02d00fa 0x284464845f0e2a 0x198a034c3e30262 0x1e0404c862700e2))))) (q (q (q (q (w 0xe7c02280690b62 0x1f4050835d00a2 0x4c40168287002e 0x4c2022c653005b) (w 0x234098405191d2 0x704200847880d3 0xe341e1826d09c2 0xd0c21084a30d1e)) (q (w 0x4c203ec4270476 0x166c03a857b010e 0x4c20b5c007041e 0xc443b9417184d2) (w 0x7642d88171088a 0x1442124171805a 0xd8413b81710832 0x186427981150136))) (q (q (w 0x5ac10484c3098a 0x166c0b7807d0b56 0x16c409383d708ca 0x83c01681d90696) (w 0x822028c111000e 0x200c259861100ea 0x1f3a0b5c05b02de 0x103430388a705f2)) (q (w 0x21c2bd816b0b62 0x4bc2cd816b8262 0x9ac0e081f30ae6 0x1c1eb813100a2) (w 0x4c400b858f0b5a 0x18cc20682da80a3 0x14c014866c82e3 0x46c09581c50016)))) (q (q (q (w 0x26c08a86d7036a 0xf5c232837706b6 0xe92005c0bd02de 0xe441c6812b038a) (w 0x16ac1a1807d04da 0xb41eb856b0016 0xa605e85ad084e 0x15a403e800b0b55)) (q (w 0xf5c08880290b86 0x1c42b9400b8b5a 0x147c241800b0053 0x80c26184c10c32) (w 0xd2c2cd809902de 0x1c1eb81710b62 0x8e411e82150896 0xdb409880510462))) (q (q (w 0x5c42d8400780d2 0x1e00380448017 0x1d7a022c41511a1 0x1a42003c02d000e) (w 0x1cf413a402d85ba 0x14614388990836 0xd7a034c6070b61 0x28c2d584a10d3e)) (q (w 0x6d203ec36d0136 0xdb4232848301aa 0x3560d284110b62 0x119406a84a50fb1) (w 0xd243f1826a81ab 0x103c0a883ab0fae 0xdec02882750132 0x4441bc836f0876)))))) (q (q (q (q (q (w 0x1c4a028c131000e 0x4c208ac13102a2 0x454223811b8d96 0x352028c00700a2) (w 0x15a404c830900fa 0x49c0ad815700b6 0x1cec08a87610ae6 0x14421e82ff0872)) (q (w 0x4c4143836d000e 0x9bc088877480a3 0x8a03ec05104e6 0x1c02883a90222) (w 0x1f42508349041e 0xc2408d81a50822 0x1974135407d8132 0x4541db843b0562))) (q (q (w 0x356139813102a2 0x35403e837b0d81 0x4c400380510752 0x14408d844280a3) (w 0x69c180877480fb 0x59c0b7859b003e 0x1dc427a84bb036a 0x16ac051811108ca)) (q (w 0xdb4028811b0b6e 0x4c41bd809906f2 0x1b6206ac07d0622 0xd441fd851302ce) (w 0xe743ba834105ee 0x1c088801708ca 0x46c2db85ab0146 0xd8c098836d00a2)))) (q (q (q (w 0x16c2095c07d06f2 0x1dd206ac12b01aa 0x44403e837904e6 0x1f439d869480fb) (w 0x46c222836d01aa 0x1fd4135407d80a2 0x4c403e8151000e 0x144427386fc81ab)) (q (w 0xa6c06a834106a2 0xd8c13581050736 0x28c1ee82cb022a 0xeac0a888430b56) (w 0x4c41b6800700fa 0x144c25d877681ab 0x4ae232834106a2 0x1b5c25b85e30e49))) (q (q (w 0x14400b839d0b62 0x15cc095867d0b36 0xd8c2d580a303e6 0xeac0a88843022a) (w 0x4c403e800706da 0x1da2028c0d50382 0x1e443a4407d810e 0xb8c06c853909b2)) (q (w 0x103423185b1066a 0x8f43b283af0802 0x166c00b80070b1e 0x144098875f01ea) (w 0xcd4438859481ab 0x1dc208ac7510b62 0x45429684ed10e2 0x33c02d87510b62))))) (q (q (q (q (w 0x15ec0af857300ea 0x444043808d0116 0x3d42cd80170b1e 0x35408d81310ebe) (w 0x22cc1bf411580a2 0x18c444885848257 0x15cc0ba805b0622 0x19fc26284f30116)) (q (w 0x5c2c783e302de 0x1d411c8099042a 0x454135823f0af6 0x3d42cd80d50236) (w 0x57e02881310ebe 0x59c045872d07f5 0xd442898489040a 0xd041b182990146))) (q (q (w 0x10342b387510b56 0x57c2d888b30fd2 0x8fc11c857b00ea 0x163c08a826b042a) (w 0x3d42cd8017000e 0x35408d81310ebe 0x1ac2cd405180a2 0x118c19a807101ea)) (q (w 0x54404c87810b62 0x238c05083a701f6 0x177c09880070ca6 0x18a4011406b80a2) (w 0x21240a881570612 0xe9c098811101f6 0x1c02885df0ca6 0x8c11888ba8047)))) (q (q (q (w 0x194c00381110262 0xcc2011c0510bbe 0xcd403a82070de2 0x122410a812f0b36) (w 0xd4428884d90a26 0xe9c3b386c106c6 0x163c0518653000e 0x16ac0118341002e)) (q (w 0x177c11f857b00d6 0xe6a06ac13100a2 0x15a43dd8031094e 0x354342841305aa) (w 0xd8c1a885130956 0x55c11686c1122e 0x177c1d384650ece 0x16ac0518653000e))) (q (q (w 0x4c400b80510b1e 0x1ac01183490682 0x3ec3c088248147 0x1ac01183490146) (w 0x14432985df074e 0x22b2003c131000e 0x1c2c386530296 0x11bc2d840238262)) (q (w 0x21741fd805b0b36 0x4c400b858f01ea 0x70413a82f90ae6 0x18b40d1889d0766) (w 0x4c41da809903d6 0x8c32980070b0e 0xa3 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,1056815),(5,626472924144618949957228265586),(7,8560329705972183711912),(9,10035389090458142646279),(10,46524764910038195076809868639169855505),(11,1581239),(12,516155),(15,103916399558785),(17,1139547061005811841),(18,15717511525130361974661126),(19,1121528814205796553),(20,1056792),(22,235859404849174),(23,1024063),(29,8892384591956231446653),(30,500916914189722934589693033385873897816104),(33,12952461335),(34,9335147007963584536757),(36,1080992566114410625),(38,1425561),(39,1121528813870399705),(40,76473708671091336667267201),(43,74960116115567358192893990),(49,102816619552831),(50,1540294299177394201),(51,1053912687723397146),(52,1139547609016713330),(56,1253505),(57,127005338452103),(62,14832705729),(63,8154325675624409497772),(71,1085463728605069464),(72,222104838832168),(80,139100905865345),(82,1612345298024587271),(83,100617126535337),(85,576524531695861810),(86,9187537022175688433839),(87,1540297597712261145),(92,9298280512273448853643),(100,9335174003719469965464),(108,1666395641519497271),(111,17531121683048928624328710),(114,8892389116449197031599),(117,102266796621887),(120,129205234262155),(121,8523413677836462317741),(122,16980123835),(125,1139543212648005808),(128,75264192533143952200892568),(134,1139547611231649965),(137,3288653839),(140,9187564043223495475352),(141,136901614207105),(142,1058470169796780170),(148,160950038681620837406156668934),(149,626472924476872042703459106993),(150,12550840490),(152,1572993),(154,1080990366621352080),(155,134156727894237),(156,136905372475561),(157,9335169523759611019379),(167,76469022621574281231319096),(170,16107659393),(176,1080969475564880016),(177,31435871654542306642878486),(178,8855301943827363070105),(180,17833685210871661313736710),(181,42041886152208530476320009692377333785),(182,842273747377684633),(184,626472924476844998015682232492),(185,6368958884011645846577117779017768),(186,1540364123668938807),(187,100617461899411),(188,9187347846251589001384),(194,133603213525139),(195,950361788171845811),(198,136904768413877),(200,121510599155912),(219,1058472918575865919),(220,106114549948465),(223,1425471),(227,11806492703664235683857),(231,108203325476538535750590505),(239,76473745650166569039659176),(240,9187564043223831052456),(241,16375242803),(253,76473745663677369062719657),(257,1414163272303001642),(259,1414163272302936090),(267,11806492703664504217625),(268,14314966168713455632424),(272,1842040971433844776),(273,98967926202513),(274,309521584070553915114519986205),(275,1121528813870399661),(276,103915929870504),(279,133602945179801),(282,1441220604597854264),(283,1139513522344231051),(290,1121529913650462901),(292,13872514559911175585817),(293,106115422945453),(294,68723839295536),(296,130872972058111075510771726),(297,199018786078762),(298,9150666051479267565734),(300,1094445086584299549),(301,190223229730842),(304,96722588789153246367694908),(319,1504258905759424519),(323,139104932995265),(326,11806492703664504242205),(327,127558852821201),(329,4888642616121694441512422539124907),(331,15570616391),(334,378343605217148934),(339,1630361895557537869),(340,183624683593798),(342,127008760971398),(346,129207784546474),(347,129207784546445),(348,9187564045974153863337),(352,12282372265),(358,224307956056145),(359,576496490391093277),(360,13577380161132188672017),(362,132505379938449),(363,11142342363015744405542),(364,8560154041396520747097),(368,1932177291250171959),(370,8855301948225745174700),(375,76171514199766513923522731),(385,1080963976328511511),(388,134702188298408),(397,1058472918575865991),(399,1058470169796796589),(403,16644776088),(404,9335169527061702738093),(413,139103053611165),(414,139101979648157),(435,13208413748962376736809),(437,1661890389269217327),(438,1056822),(441,9298240006267967471788),(446,76473745663672969271255192),(448,9150670557827942711496),(449,129205167055017),(452,7708172342585058639872488351555610),(459,1135039063196680234),(464,576519581544792126),(470,1121523315976364201),(472,1058458625931321514),(477,9335151511563211866284),(479,9298240006267967234218),(480,7708108006276379245455877534654523),(483,4612208498113751253054),(485,1072109273214080734491128037431),(489,139102986379445),(492,1139543212648317108),(498,896306371691534365523446489162),(499,940939013525417482116043071517),(500,14832722058),(502,129204428857517),(505,9187573052623585460403),(506,1121528813870096557),(515,1121523314097250473),(517,15053101676479338151988),(526,139100771705005),(527,132506654728361),(529,129205167063215),(530,8855491093360565272618),(535,544997681681326097),(536,1121502422705234089),(538,1089999768187756719),(539,7627107077052457967525339045756980),(543,9187564045974489211056),(548,188023401283606),(551,4722929496601989447742),(554,1139547611231428795),(557,134706416558269),(563,28992077886),(564,1121524965713928361),(565,1139544860908806312),(569,1058444880291160232),(570,1139547610090774642),(571,213856219643910),(573,1067480117562171565),(574,222652312666118),(575,1089973926376104075),(576,224853617901608),(577,3449143),(578,576496490189807633),(579,1121528812863619241),(580,3547451),(581,37783396492987539606962226),(582,3514641),(583,1135040709243666560),(584,13208337187768711438383),(586,3514649),(587,218258695880776),(588,11806479192865622130736),(589,11585118287070851620893),(590,1139547611231617208),(591,124257498996850),(592,1121528813870317752),(597,3547439),(598,222659225526348),(599,1121523315305160857),(600,3383607),(605,3547447),(606,3383611),(607,576493741612089370),(611,75264229273503114548084790),(612,576519583088377918),(616,3547457),(617,4722645736836559159318),(618,3099395317538511470598),(619,103366643802285),(620,3514715),(621,224306009833544),(622,129204428857483),(625,864791194214334487),(626,3481935),(627,3514703),(629,9335174031209676570792),(631,3449175),(632,1116998272919207993),(633,3514711),(636,3383643),(637,3416411),(640,129758144512204),(642,1085495068377948360),(643,576519582350196798),(644,36574175493948582075613232),(645,1103514961828012178),(646,3449191),(647,576520133112479786),(650,1751915099662180358),(651,1139543212648243404),(653,197367840686102),(655,3481963),(658,1085494517279621265),(659,134156727894228),(661,13208413755560453562471),(663,9335174030110903435433),(664,12550873269),(665,188024206712854),(666,1139547611231617193),(673,1612355194636263522),(674,13872496542763753201720),(675,3449209),(676,1121529913046376658),(677,16308986039),(679,4612208498113751007292),(680,4612194984014522073136),(682,576496490592567344),(684,28455206974),(685,28186771518),(686,11806781000567619043384),(687,576523981134954558),(688,9335151511563212128460),(689,4722929492201660964893),(690,1080959577744744497),(704,105565331505215),(706,126456051392551),(708,11437733460926311882774),(716,105565600006207),(719,8855491099955487432747),(723,136901480013993),(724,1135012671428460607),(731,1121530463808970936),(732,8855473083357954695207),(733,1540364128903430166),(734,9298280541962477576307),(738,9335174031210683146397),(739,1044962120432017583),(741,132502896590993),(742,562985691710357533),(743,1094503917638443208),(744,127005875314841),(745,4464634545523806371902),(746,28723642430),(747,27717009470),(748,4722911475605067776056),(750,842269348793991231),(751,16913465473),(752,4722911482202137542712),(753,3481959),(754,38689869460746876463071270),(755,74962367014719950362878150),(756,131945757810705),(758,4722875446807511941168),(759,129205167055014),(760,1121528813870227632),(761,1094478076094898346),(762,1666395091227172914),(763,1914087023149891622),(764,1139543212648366256),(765,62126769537071),(766,132502896615594),(767,132506923163821),(768,837771247731761298),(769,139104596893867),(772,11806492703664571375664),(773,1139547611231650008),(774,1139543212648317132),(775,1121523315976298665),(776,3416379),(778,576496490592534576),(779,1040432131049119914),(781,127008761127081),(782,127005875388591),(783,3416445),(784,9187573042176412975271),(785,136352328237113),(786,106114953126063),(789,12886392895),(790,1085473625686343855),(792,18136064257745605194104854),(794,1094504467595583658),(795,3383631),(796,75264635376617605148655798),(797,1139547611231748312),(799,11812552857),(800,235850747658262),(801,1139543212648317149),(802,136903225057464),(805,128658296430691),(806,102816149790859),(808,1094503917571219660),(809,16644964481),(811,132505715417264),(812,3481969),(813,16912711773),(815,3383659),(816,1499200),(818,16912687197),(819,3449203),(822,1918659564040838266886),(823,113643749955256794804297784),(824,3416435),(825,1253404),(826,16643465271),(827,138550947881008),(828,139104597278893),(829,1121529912375025817),(831,11585073225236054728730),(832,4722888963653842223154),(833,18136064262251954405949466),(835,1135039059975479343),(836,136901614297260),(837,11745444009),(838,13356005721448724783151),(839,3416427),(841,1089973376687399047),(844,14020088508102268911676),(846,1080969475833340048),(848,12281339943),(849,9298280542513307254996),(850,1085496716369961130),(852,576523980396544026),(853,106115422855338),(854,139104060383445),(855,14564253830),(856,133604757184693),(857,136905573990569),(858,4612231017210124419128),(859,9150666051479267565703),(863,9187573052624927580329),(865,1630371792169033826),(866,1121528813870252208),(869,136902151184556),(870,1085494518957400233),(871,27918336062),(872,8670987639222433071242),(875,11437499272096421175334),(878,13208413754460270772294),(883,130306155282576),(884,127558852821192),(885,576493741612023834),(886,1121530463808970968),(890,14295900304),(891,1121529911972389045),(895,4612231017210392854588),(897,11806425149669825175577),(901,623997044324275582642374926505),(902,576496490592567352),(903,378343605150040070),(904,1121528813870399688),(907,1139543212648267957),(910,1094503917571096749),(912,127005942538409),(913,188023401283666),(915,129205569806509),(916,1094477526137757862),(917,102816418226315),(921,1089998115900416135),(922,136905573728345),(923,1121528812594897041),(924,127558852821209),(925,136903761952921),(928,9187573055923462799541),(930,4722888963654916128830),(931,1121529912375042229),(932,1581084),(933,1121523865061089449),(934,1121523315305275561),(936,1139547611231748280),(937,1049465722005553335),(939,102816418250920),(940,127005875388551),(941,1121529911972421813),(942,1630361895557357615),(943,16913399937),(944,76171514199765411257778348),(945,1666395090622832695),(946,1139544861915488429),(947,139101174472872),(948,14832705692),(953,188024206590022),(956,1139547609419407541),(957,1139547609687883957),(959,9187564043223696793773),(963,1121528812863496361),(967,9335174031209743876280),(968,1558296054108479517),(970,129205167079599),(971,11806492703664504176669),(973,139104060121269),(974,1747432393037717551),(975,133605831155925),(978,14564352146),(981,129207784259722),(983,1040428282691272873),(984,133605830910133),(985,9298280542513239957673),(986,13651113095330338922551),(987,38386042693122816755359914631568482326),(988,9335169526511208620205),(990,1121530462466408600),(991,9298023808193931911324),(992,8966135548799832473746),(993,124258908258418),(994,127005942538415),(995,851283145991192733),(998,1040450824424702118),(1006,1139547610090455154),(1007,9664602193),(1008,134154512908402),(1009,8707921672960839467182),(1010,1139547611231699156),(1011,5132066197314535751308738464964778),(1016,105563586273341),(1017,508942496181977135),(1019,1040434330072375359),(1021,842272098110234792),(1022,128104917229737),(1023,132502896615590),(1024,12550815917),(1025,11437499272096421175318),(1026,1094503917638443174),(1028,101716571013289),(1032,1139539913509036205),(1033,12550791341),(1034,102816418226344),(1035,12416393279),(1037,101717107974310),(1038,183625623142470),(1040,12885418031),(1041,12886327359),(1043,139100771754162),(1044,9003105606937009922230),(1046,1139547611231781052),(1047,1058470169796796554),(1048,1058448729185837225),(1049,127005405601927),(1050,792352656434416219274722394168),(1051,9187347846801613250732),(1052,1085496717980590253),(1053,130303873360038),(1054,12416573609),(1055,13577348635934797389872),(1057,1121528814205984944),(1058,9003105606937009897652),(1060,1139544862318485692),(1061,235850210787342),(1064,1139545409590984885),(1065,13355929156955920621615),(1067,1657386792259166225),(1068,222655064268806),(1070,16644243545),(1071,576501438931779598),(1072,15637799081),(1073,9298280541963685331113),(1074,1139516821281865896),(1075,1139516820946280621),(1076,103366643851411),(1078,977396031527518352),(1079,14564303000),(1080,127555698098265),(1081,13208386729564038815782),(1082,8634098642579275219111),(1086,9335174029561348718773),(1087,14027415690),(1089,101167352111273),(1090,8929264559408224190609),(1091,100617059377305),(1095,98967926169768),(1096,1121523315305357481),(1098,133605830836370),(1099,139104664068210),(1100,1121529912375124149),(1101,136905640812658),(1103,921139219441970303187357696050),(1106,797207507151339576),(1107,1139547611231649980),(1108,4722884429816101527578),(1109,11843327642267988451354),(1113,9335174031210683621558),(1115,4722929468561355661368),(1116,129206173704365),(1119,1139544862318485597),(1121,1094478076094881967),(1122,1035927981598785670),(1123,576517383058341910),(1125,76171514199739022441808041),(1126,869297544500756648),(1129,102816082665617),(1130,1116996073896149049),(1132,139100906021032),(1134,76473745663680668939780263),(1135,9335174031757284933784),(1139,128105454166185),(1141,1135013221654544553),(1142,116010826260627),(1145,8855504605810728960144),(1148,12685074613),(1150,130304208887976),(1152,1523775),(1153,37782031258274703375573032),(1154,1630366294208208938),(1155,111230473644551600002105391),(1157,1121528812863414441),(1158,131957099831405),(1160,10469466139),(1161,132502896558225),(1162,1085494517279613073),(1164,8633941003392606756911),(1166,138554573144173),(1167,1049434931854647462),(1168,12550750269),(1169,235303877877822),(1170,76473745663680668939722921),(1172,1089941484473925654),(1173,28724166703),(1174,1121528813870252205),(1175,9187564045425672847533),(1178,1040434330005200959),(1179,16376021075),(1180,16107307089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1184028807d0261 0xed404c862d0346 0x1c2c381310046 0x194c316883d0ca6) (w 0x8e09880070b0e 0x482028c87d0131 0x4c40038587027e 0x219c0e0816a80d7)) (q (w 0x1c2c3808b0ae6 0x4c400b80230b1e 0x34c47e882d0312 0x161c218809700d6) (w 0x8c2cd8017000e 0x161c21880510262 0x4c40118287000e 0x4c4011828702aa))) (q (q (w 0x4c4365802280a3 0x1c41b858680d7 0x1ef203ec1310046 0x4c401184610116) (w 0x1ac011807d0832 0x8c09f83ec8047 0x4c4003858700a2 0x194c43085f88047)) (q (w 0x8c11c823d0132 0x14600385870262 0x2a443887510b75 0x22c091886100b6) (w 0x5c2c784f30052 0x1ae09880070b0e 0x16c406988b30fcd 0x1ac262867f040e)))) (q (q (q (w 0x163c2cd857b00ea 0x26402882870d96 0x8fc11e8215002e 0x4c401182310472) (w 0x8c13380070b0e 0x99c01140518262 0x654336406b8262 0x3406e80d7007e)) (q (w 0xd541c683ef07d6 0x13042f1851f0cce 0x19fc34186310986 0x26c1cf80bd042a) (w 0x16ac2d6834302de 0x1ff41ed81230152 0x161c03580510ca6 0x3601180a1000e))) (q (q (w 0x178c439842d0b65 0x654240840a807f 0xfac06b82ed0852 0x130c29b820307de) (w 0x8c10a844b007e 0xcac1f7403f8686 0xf2c291853b0716 0x5bc1a1800d007e)) (q (w 0xe7c05e85ad042a 0x48c05485ab0136 0x14432987fd07b6 0x284003858700d6) (w 0x21142d8400d8046 0x21d422c800d007f 0x2843fe83db0246 0x161c11e806b0ca6))))) (q (q (q (q (w 0x8e41188051000e 0x360988023002e 0x11dc06e82a30721 0x200c0e2889f0a7a) (w 0xa405282e700b6 0x147c241866707de 0x19fc26184c10bc6 0x5bc21382150896)) (q (w 0xd2c30785ab0686 0x16c42d680070b0e 0x12411e809902e2 0x8c11c800d050e) (w 0x15ec03a813100a2 0xdb40988023047e 0x4c401182310b36 0x8e1fc85b0801b))) (q (q (w 0x1d7a014c00d0bbd 0x1c2c380498296 0x1d7a028c00d0262 0x144090406b801a) (w 0x16c203ec0070b0e 0x69404c40a18c72 0x46c13584450f0e 0x161c035814b0052)) (q (w 0x7a051c131000e 0x52c03e800d0e16 0xa400385870262 0x1f408280a2803f) (w 0xc1415580148147 0xd3c1c8838d07de 0x178c28f84950ce2 0x6c425b84b90966)))) (q (q (q (w 0x1c42b980d300b6 0x2342b480870af6 0xf6c1b180f90382 0xdb4070859b02de) (w 0x23f442185ab0686 0x16b40a5843103da 0x28c316811b01c6 0x119400385870262)) (q (w 0x284014806b00fa 0x5c07083db0876 0x210c08d80e3068e 0x10c431681ed11fa) (w 0x161c0a5807d0146 0xa40358131000e 0x41c21f862c802b 0x1c2c38131020a))) (q (q (w 0x28e00a807d0052 0x9ac1bd86b10131 0xbdc051811b0ec2 0x340988657064a) (w 0x1c43af8029002a 0x16aa028c051001a 0x15cc08c805b0892 0x80c26284f300e2)) (q (w 0x85400f859b02de 0x28c08d836d04d6 0x1f406980290262 0x1442d880150622) (w 0x1c2c3804900d6 0x119c003c00d0262 0x1d1200ac4bb001b 0x147c1c58507089a)))))) (q (q (q (q (q (w 0x1c14f802f0ab2 0xa60c285b0803f 0x1adc13983d50a01 0x1f0440283f305d6) (w 0x1441980b3112a 0x38c1df4049868a 0xd142f3837280a3 0x13ac1bb873880d7)) (q (w 0x1c620681370c16 0x135c3c7804d03ed 0x2364235845f0772 0xd2a03ec4550132) (w 0x28e38888430756 0x16c2052c0070bd9 0xd1412240bd8c6a 0x4160be85b081ab))) (q (q (w 0x16c2083c3f70b61 0xf8c1a54115868a 0x4be00382628237 0x62a098c00704b9) (w 0x10342d8415587c6 0x57e003843282af 0xf3a0b5c3e305d1 0x1c1e64171800e)) (q (w 0x616003845082fb 0x16c20c4c00708a5 0x103c2d841818302 0x60e0c185b08317) (w 0xf420cac00704bd 0x1c304419b800e 0x69631085b0833b 0x19ba0d3c3e30691)))) (q (q (q (w 0xf8c35141b1800e 0x76600384d2836b 0x175a0f5c6f70b61 0x1c2f041f3800e) (w 0x826003855a840b 0x1752105c0070d9d 0x1c2ac422d800e 0x8ee00385068463)) (q (w 0x158a11fc00707cd 0xf8c3994247800e 0x97e29385b084bb 0x157a131c7470b61) (w 0x1e7c2d84267800e 0x85e003821684db 0x1e5a140c3e308fd 0x1c3db42a3800e))) (q (q (w 0xac61f1845a8557 0x16c2162c0070bc9 0xf8c19442db8b9e 0xba62f985b085cf) (w 0x16c2175c7290b61 0xf8c3d942ed905a 0xbfe003844e85f7 0x16c2180c7510b61)) (q (w 0x1c25f430d8eb6 0xcc6003885e8653 0x15521a1c0070711 0x229c2d84345800e) (w 0xd2e24e85b08693 0x10da1a8c8b30b61 0x1afc2d84355800e 0xd7600386ea86b7))))) (q (q (q (q (w 0x16c20e3c007038d 0x1c742d8436d9052 0xde600388a886e3 0x16c21bec37d0b61) (w 0x1c2ec437f91ba 0xe3600384848713 0x16c21c7c5c50b61 0x1c12c43918e82)) (q (w 0x24942d842598b62 0xe9600386a8873b 0x185201ec0070079 0x1c12843a9800e) (w 0xeae3f285b084a3 0x16c21dbc63b0b61 0xf8c44243b99132 0xf2e1f1850a8787))) (q (q (w 0xa321e6c7b10b61 0x1c463428d800e 0xf4646185b0879f 0x20d21ebc0070a1d) (w 0x1c26443df800e 0x4de09b85b087c3 0x16c21f3c54b0b61 0x1a021f5c007091e)) (q (w 0x15242d843ed800e 0x43608685b087df 0xb3a122c2450b61 0x1c38642cf800e) (w 0xb4600382d087e3 0x22921f9c5350b61 0x1e3c2d843f7800e 0xfee32885b087f3)))) (q (q (q (w 0x15a1fec3e30869 0x1c0334057800e 0x2ae00380aa80cf 0x24a21ffc3e30d25) (w 0x22da205c00707c6 0x1c1d0440d800e 0x1e00383c08743 0xb820bac3e302e9)) (q (w 0x7ec2d842e187c6 0x11602285b083f7 0x16c2095c12b0b61 0x8bc2d843c18cf6) (w 0x12602485b0845f 0x16c2035c06b0b61 0x1f42d8407180e2 0x28e1f180a280fb))) (q (q (w 0x49206ac0d50b61 0x16821f1c0b101c6 0x17dc118440f8d0e 0xf94014441184f6) (w 0x8c42cd80d30a3e 0x91c1e3823b07ae 0x16bc2d6891d053e 0xfaa123c5b5005e)) (q (w 0x18442cd807b047e 0xbc105861f09f6 0x16a211fc57b0b6a 0xbc2da43c7805e) (w 0x93e12785a087cb 0xfc2209c02f0b2d 0x16241b044158392 0x72e0e5822486c3))))))) (q (q (q (q (q (q (w 0x7e1c2864b003d 0x81a112c3450b41 0x1d419c821f0686 0xc07788c4843f) (w 0xce600a81b281df 0x21420bdc17b104d 0xd0e23184610766 0xd1600684d10ab9)) (q (w 0xe163f084010409 0x2621d9c0750749 0x51c091441b883a 0x59c3f0441d8152) (w 0x41e16e81068843 0x8c2214c1c10751 0x86c455442d8bc6 0x16942ce8075051a))) (q (q (w 0xb8c11d40758afa 0x10ce10d8378851b 0x1dea21ac6230ab9 0xdd41db42418482) (w 0x10de14887cc876f 0x2404a84dd016d 0x11e02387c2816f 0x17c2210c4010841)) (q (w 0xf941cb4439829a 0xf2c39a840a887f 0x8ac107886900b6 0x5c2c7823f0ae6) (w 0xf9404381ed0116 0x32604581ed0192 0x110c33c83770131 0xecc2cd41ed8f7a)))) (q (q (q (w 0x484115c0eb0af6 0x118422f833511fa 0x7b4134826503e2 0x8aa1d9c0f5002e) (w 0x26408d810f01c6 0x115c19f86e9057e 0x46a087c3350ed2 0x4840078099075e)) (q (w 0x7c4087846311fa 0x5c13482650876 0x3e1d9841701ea 0x1164135862511e5) (w 0x43c4328462821f 0xd0429c87b48457 0x163c39c82e10b36 0x5c44883770622))) (q (q (w 0x2942cf842484cb 0xd8c07585870736 0x111c0938625111e 0xcfc192826b0566) (w 0x43c11587690562 0x100420b800f04ca 0x32414389390766 0x21c045808d002e)) (q (w 0x5d42c7400f81ea 0x5c075c20909de 0x3c480808b10ba 0x2404075400f81ea) (w 0x5d60458017021f 0x24d408d808f04a9 0x5d4075808f836e 0x5d60458087002e))))) (q (q (q (q (w 0xbec3128179021d 0x22c00b81750192 0x210c21f410f801e 0x48406988fd01c6) (w 0x224406480990c4a 0x22c087831110ba 0x544051410f801e 0x5d617d80990b7a)) (q (w 0x2640aa8727048d 0x5c11f88cd0af6 0x95c20941558cb6 0xf6c14a86e682f3) (w 0xdbc496817502a2 0x32417d81550132 0x326007808d010e 0x5e4064885d01d5))) (q (q (w 0x22c007810f0b0e 0x16c205400f802e 0x1ad40d583ec8193 0x15dc171840b0806) (w 0x163a087c56d0af2 0x32642e810f0192 0x16cc0b7821d0915 0x76c0f7858f0b42)) (q (w 0x1bfa087c2e3001e 0x642d085b3043a 0x2641f1811a82a3 0x9740f280b1055a) (w 0x3c0a84155809a 0x1d8c333820882a3 0x38c2ff83bf0682 0x7d42d6858f0132)))) (q (q (q (w 0x134087815502a2 0x38e17180190476 0x10143b9870f0659 0x13bc27d807700be) (w 0x82c1d281d907da 0x5bc17180190412 0x16d433280e280ef 0x15c4206857881c7)) (q (w 0x640e0800f01c6 0x46c14740e38b36 0x43e1b780fb0d8a 0x26c0a8c6d70b1d) (w 0x6410484830246 0x120c0a84155809a 0x4920a8c0190412 0x223c02681510136))) (q (q (w 0x7bc0e081e902aa 0x784087415183ea 0x166c0a88572821f 0x1ba4041876882a3) (w 0x1e6c42483d50236 0x2640cf83d30346 0x556065804d0286 0x4ea0bac0890d39)) (q (w 0x7e404c847b0212 0x3c065815502ea 0x2c4091413b809a 0x55441e81f882ab) (w 0x9520f0c04d001e 0x5aa0f2c11f0726 0x12c05b416b85f2 0x1341dd81e50166)))))) (q (q (q (q (q (w 0xa3403a404b812e 0x6400780830b1e 0x5ac02580fb066a 0x68c0cc879b0342) (w 0x7840ed819f07a6 0x5442b981c10276 0x46a025c0e30b36 0x32c30d87af01da)) (q (w 0xb8c11d85ac80eb 0x132c1ef85a0816f 0x2dc2c781af0962 0x196c3df81230136) (w 0x84440b81c111b2 0x3c03a821302ce 0x13403a87c7009a 0x185a071c2110a62))) (q (q (w 0x1d410880e30452 0x14c43fd8531009a 0x1a9203ac04d00ea 0x46c07880e710fe) (w 0x38e496822707ea 0x12e02580750ae5 0x46c056841f0131 0x38c250836f009e)) (q (w 0x1d602685af009f 0xea411281c30079 0x24e42b4813d038e 0x14a43b982790112) (w 0x8240f984ef0996 0xd3431585a10b1e 0x13c21387c5001e 0x29201ec075009a)))) (q (q (q (w 0x106420d4075827a 0x1d42d740ad878e 0x24e405685690b42 0x111c25783630112) (w 0x3c01e8311088a 0xf6026804f0f8a 0x13e04b8309104d 0x118419a862b016d)) (q (w 0x1f140078233009e 0x16fa027c04d083e 0x15f42d285910396 0x196c171823b0b82) (w 0x1f1400783c70106 0x13e027803d009a 0x1d604c80e10bf9 0x13e026841f009e))) (q (q (w 0x17fc076812d0131 0x13e026841f009e 0x1adc05985ef0235 0x2ce2f7804c815b) (w 0x4b405980a91029 0x196a059c04d01da 0x177405b809902f6 0x2a400480831026)) (q (w 0x2b4059811b04aa 0x1f14140803d009e 0xf60258573009a 0x16842cd82cf0af5) (w 0x18401e800f01a6 0x22ac151404f8106 0x163c2bd89110436 0x48409385a10b36))))) (q (q (q (q (w 0xf40078083009e 0x184025804d0f8a 0x163c219857a809f 0x18648885a10b36) (w 0x2a619185f104e9 0x6d2030c0610b35 0x1b1416c86f50a5e 0x6d2056c85d06de)) (q (w 0x1b140ee86f5021e 0x2ce3a684a106de 0xea41b181c110e1 0x7cc294813d10ae) (w 0x39e40d87c4816f 0x75c1c640f18162 0x19842b985690b66 0x15a40188250821f))) (q (q (w 0x4b60888565001a 0x208409680b3021d 0x5542c340b38cc2 0x2ce007804f0166) (w 0x16ba087c7f70b31 0x15a407580ad016e 0x3c027810f0b42 0x7241c640ad8166)) (q (w 0x16842b9858f0ad2 0x2cc056813b8b0e 0x3aa056c00f009e 0xc44007858f049e) (w 0x2a2059c04f015a 0x2a632b86c50dea 0x5542c388230259 0xc9c05986610152)))) (q (q (q (w 0x2a6007804f015a 0x3ac01882510019 0x1682056c5a10ad2 0x15a425081c1071a) (w 0x584056831110ba 0x49c007804f0222 0x68c04c40ad8152 0x5240a184a10dda)) (q (w 0x15a405b85a08167 0xc4442e80b30b5e 0x161c054804f001e 0x10a43e240b7815a) (w 0x49c02780eb0cc2 0x2a40568587016e 0x6641f18098815b 0x2c40de80cb0c3a))) (q (q (w 0x2b441180a907fa 0x2b4127858f001e 0x21f404740a9801e 0x214111814d11b2) (w 0x16641e3810f036e 0x2a420e804f001e 0x2b618d8008811f 0x46c43e86b70011)) (q (w 0xa041198869015a 0x2b6054814d0446 0x3c056808500c1 0x21405440ad8152) (w 0x16d42e6857a816f 0x49c05680b70b42 0x22056c08f001e 0x2641cb823310d2)))))))) (q (q (q (q (q (q (q (w 0x18432688d30846 0x1b5a030c12101a6 0x2de278859b002a 0x23f41e985050201) (w 0xdbc0518293077a 0x10e436288430232 0x163a051c9150242 0x2b4091809b016e)) (q (w 0x2de007804f011e 0x46c374836300ad 0x245405180b70846 0x48c04d808500c2) (w 0x3c04780ad1066 0x15e054841d009e 0x76427187f30605 0x134438185ae80c3))) (q (q (w 0x15cc2d0858f001a 0x15c2c08587009e 0x31c14b408f801e 0x13cc16c8871061e) (w 0x16c171892b0816 0x28e1b785810b0e 0xb8c0b7840107d9 0x12c01e856f0b6e)) (q (w 0x15c2c0804f0146 0x12e2c7808f001e 0x163c02d885d0815 0x15dc0a78076811f) (w 0xf42b8856d0ade 0x12c06484f110ba 0x13c00780570b02 0x15c2c0804b011e)))) (q (q (q (w 0x26201ec04f001e 0x3ec1a1811b0d9a 0x85409382e70a4a 0x1c3a025c3f10752) (w 0xcd419685b30362 0x1dcc02c80550096 0x8242a382e30816 0x15e3f985ae8097)) (q (w 0x24ac26c84f30096 0x12c0eb85b28097 0x9242da404b90ba 0x16cc104854703ae) (w 0x236405c404b8096 0x34c0bf82110012 0x24c2d782d71002 0x26c05a800d0956))) (q (q (w 0x198402580e3037a 0x3c02780a9007a 0x23e0a9811880ef 0x10043de8679081d) (w 0x7fc13040a387da 0x16bc2cd82d70146 0x23c00684d10956 0xb8c03b81bd0136)) (q (w 0x198402780a90096 0x15a03bc00f007a 0x26c16b40a3925e 0x89c15680db0b5e) (w 0x166c051811b0b5a 0x12ac01e866104ba 0x38c02b40a3801a 0x12c01e86610146))))) (q (q (q (q (w 0xf4330804f0152 0xfdc03b81c1001e 0xf433080770382 0x574172872080af) (w 0x5640c6809880ef 0x12c088807706de 0x13c054803d0cc2 0x46203bc057001e)) (q (w 0xdcc48340a38d12 0x111446f832504e6 0x23e41b183750612 0xeb404c818d0376) (w 0x1dc05182310cb2 0x198402580570d12 0xf4007804f0152 0x28e3a9818c80ef))) (q (q (w 0x1dc05187210131 0x13c02580570d12 0x3c01e86610152 0xf0c07380988097) (w 0xf405480b1083a 0x161c0258572807b 0xf4411803d009e 0x1904116400f801e)) (q (w 0x342688130807b 0x13e0e083f08097 0x45a02bc39f02f9 0x36c00684ab0062) (w 0x52c0ad85870ad2 0x166c00c85ad024e 0xd0413b82aa8063 0x94c057805b03a2)))) (q (q (q (w 0x16cc026857310ba 0x161410f85b5050e 0x161c06d80170b1e 0x10c0d940778032) (w 0x16d410a828711aa 0x64488849b040e 0x1ec06d80170b1e 0x161c2d680770b5a)) (q (w 0x120c11684d909e6 0x12240f9854d0412 0x64105868f001a 0x122410f40438e92) (w 0x7cc00684d90a9a 0x1de2da8019045a 0x48c03dc05b0b11 0x22c2b982090906))) (q (q (w 0x5c2c780190382 0x28e018859b0086 0x166c01881210085 0x218c17780ba8153) (w 0xce2056c017050e 0x16c04d80ad0cea 0x2a407b80030246 0x15cc00b858f0032)) (q (w 0xc42cd80430116 0xc11e80768007 0x21c2bd80a304d6 0xe2cd85ad0062) (w 0x163c2cd801900f5 0x48c0458573002e 0x166c00c82090906 0xee01d80028063)))))) (q (q (q (q (q (w 0x10e09080d3087d 0x16d409383e50aa1 0x24e42d785ad0086 0xee04685b50076) (w 0x9423e802b0071 0x14c1d180bf0122 0x4c40181710dae 0x120c294818f008a)) (q (w 0x7cc0528099091a 0x51409f822d0412 0x642d78939024e 0x3d42cd80030062) (w 0x15ec2b985690076 0x16b4043808b011a 0x77a009c0170b1e 0x19d40e08867028a))) (q (q (w 0xc00980170b1e 0x9fc23e402581ea 0x35c30780910b56 0x80c04c802100de) (w 0x9ac10a823906f2 0x15a40e681c5004a 0x23433a87df0ae6 0x21c2bd88670116)) (q (w 0x8b427380130382 0xc2d7800d0912 0x5bc08d80190b5a 0x3d42cd80170b1e) (w 0x2c0c381fa804b 0x9400b80450132 0x3d443380030cea 0x4c0e080170b1e)))) (q (q (q (w 0x24741c540038076 0xc02009c3410017 0x85446c8377009e 0x1a2012c62b0b42) (w 0x13cc0b3830b05ba 0xae02d822d03b2 0x1cec1fc85730382 0x941a482ed057a)) (q (w 0xc442c780f50c56 0x4cc268812e804b 0xed442985af0a46 0x171c34485a10b0e) (w 0xa44015858f002e 0xeac13a85730682 0x70418882fd0e76 0x16b40ab83010882))) (q (q (w 0xbb415e839f0032 0x244403340318692 0x6401883750676 0xc61a483350b36) (w 0xc44015806d0ae5 0x7042c781570882 0x90c1a2402b8032 0xac1bb8099047a)) (q (w 0x7f400c81c1033e 0xdb200cc1fd0062 0x7f400c802b868e 0x10b436e401982ae) (w 0xee136825e8073 0x1f8c0c180470101 0xfa41ca8009056e 0xf9c36887ab054a))))) (q (q (q (q (w 0x17bc1c180ba8087 0x168410e85b4808b 0x114023c59b044a 0xf1c19082830022) (w 0x33406782c1088e 0x7d409380c5028a 0x22008c04d06b6 0x17a42b440298052)) (q (w 0x232c022c0470b42 0x24c1e384230112 0x134008808b03ea 0x11e43083008023) (w 0x7d402688830022 0x11e0fa80468023 0x218c21f80d30d15 0x13e0268011008e))) (q (q (w 0x10fc11280d31241 0x5140a383c7008a 0x11c02781270292 0x1340fa88830022) (w 0x5c04681348023 0x44443783fb008f 0x11a027c0110272 0x4e402788910222)) (q (w 0x11741c9811e808f 0xdfc09587bd0b0e 0x5c0ab837d06a2 0x10c2027c13903e2) (w 0x44027858711d6 0x11c2c38383008e 0x6e448e8170808f 0x24e40f985290b5e)))) (q (q (q (w 0x5e40238139011a 0x11c00180170b0e 0x21bc3de85608007 0x11c00183f302ae) (w 0xe00881f10272 0x11e1be84690601 0x1abc00280250c01 0x10dc19282f700d2)) (q (w 0x3440f383f306be 0xd1c0088047018e 0x1632002c3f308ea 0x1604023c3f100c2) (w 0x7040f388090b0e 0x4443785170006 0x11d400286ad0726 0x59c17e8349042a))) (q (q (w 0x13e1f982f700d2 0x14e2d184910b19 0x17ec2ba81c9098d 0x11c104850d00a6) (w 0x20841b18093012a 0xdfc08f8587037a 0x8540b3804f0602 0x1ab41a480690726)) (q (w 0xd0400182fd05ee 0x145c1fd839d08ea 0xfcc008886f000a 0x164c18181b2808f) (w 0x8243f984830b72 0x1172027c8210b42 0x20c41c9845f00fe 0x79c02785871012))))))) (q (q (q (q (q (q (w 0xc9414c83010382 0x1428b83fb008e 0xfcc0ab886f08ea 0xc0088093012a) (w 0x15cc02d81d8800b 0x1f840b3858f008f 0xd1c21b832505ee 0x70400183c70022)) (q (w 0x1421e803b018e 0x16ac02d83ce809f 0x141e380110ae6 0x13c1fd858f0006) (w 0x13e008886f0622 0x16c1e383cf0b55 0x1fcc2c340538ae6 0x9c14885af080e))) (q (q (w 0xef40c58325052a 0x14c1bb83fb0886 0x24c2b985a10392 0x13c2c7886f0622) (w 0x440028003078e 0x13e00285b4804f 0x161c05381470089 0x13c1f3802f081e)) (q (w 0xbe0018005004e 0x79c01782c10ec1 0x239c0498005004e 0x161a013c02703ce) (w 0x69417585a7081e 0xc04981e71216 0xae2017c027000a 0x1032029c4870576)))) (q (q (q (w 0x163c2d0859b0392 0x4ea030c5b50ae6 0xae416a83bd1062 0xdec2438053088e) (w 0x247c22340538126 0x24c41880ed034a 0x59c10a820e80d3 0x16b4023854f00db)) (q (w 0x16bc3f9858700d2 0x163c2d081c900a6 0xf1c030804f0ae6 0x1acc200818b005e) (w 0x440018005004e 0xc7c1c180988007 0xcc23b4005879a 0x65c0554011806a))) (q (q (w 0x3d448040278326 0x6441d8402f87ca 0x180c1fc83470532 0x43409b83010696) (w 0x190c38b403382ae 0x6fc0318900806b 0x11c017862a808f 0x3940288098805f)) (q (w 0xc1a8811501aa 0xb0c2738922808f 0xbb43ef829b0b6a 0x42408581411172) (w 0x9ec001809908e6 0x13e01780470b56 0x6641a789370a35 0xd04222836300b6))))) (q (q (q (q (w 0x91444d81010ae6 0x14e001858f0782 0x26402785ff0b5d 0x11c2d5827b00a6) (w 0x23f41ee404f8006 0xe5a029c1430bfa 0x48405080d302ae 0x14c49c822311a6)) (q (w 0xb2c1a380030132 0xf340504053805e 0x16ac1f080531136 0x14e01785ad068e) (w 0x67c011887d0025 0x226c1c884450332 0xd5c09240138b5a 0x2cc42140618882))) (q (q (w 0x34c0308157123a 0xd041c58253073e 0x482030c5ad053e 0x34c16885690446) (w 0x89c21f85af123a 0x4c04c806100e2 0xa7c347865900a6 0x13c2d6820b0462)) (q (w 0x4e01785a10006 0xc1c1d080891271 0x217412a809b0366 0x1004011404f805e) (w 0xd8c0d7815f02ce 0x245448986e90136 0x8e01784830a8e 0xe841648037025d)))) (q (q (q (w 0x134411884e5053e 0xd82029c02f001a 0x15a40298277060e 0x16b42d9804f0046) (w 0x8e01782090906 0x104010820101bd 0xc1c18281d90666 0xbc10584fb04fa)) (q (w 0x63c1e283548043 0x14fc11185af121a 0x15a425681210b96 0x841d08053054e) (w 0xe2c12980d301fa 0x16b414f85b30222 0x8242a3820b0d1e 0x20fc2d74021805e))) (q (q (w 0xe1c09085cb024e 0x65c025404181a6 0xe8c1e485450902 0x125c27482d3039e) (w 0x1041eb82af09b6 0x9ec1f080530ad2 0x841a080230b56 0x8c42a3850d0cb2)) (q (w 0xc4c18b85ad0412 0x16ca010c02f0b66 0x8e01785ab0072 0x19ca01cc08910b9) (w 0x166c42e8041859e 0x183424c85b4809f 0xad409085af024e 0x196426880d305a2)))))) (q (q (q (q (q (w 0x15a4118800d009e 0x84002859b0072 0x1861cf802f0b1e 0x1841cc80d3009d) (w 0x13e2c78021000a 0x34c07680410b35 0x16ba020c85d0b42 0xa9413780230702)) (q (w 0x1041cd402390fe 0x8e2d5827b0046 0xbfc0c282a91205 0x13941a783670856) (w 0x824118861f0a1a 0x1422020c02f0416 0x16d41d385af027a 0x9ec011839f0082))) (q (q (w 0xd0408a80ef0b56 0x8401c8569009e 0x16cc31183170626 0x163c2d083110026) (w 0x8e15484d48043 0xcc419683330036 0xb8c18b8313053a 0x145427b401b805e)) (q (w 0xa7418e82c90666 0x166c01382188073 0xa842f7804b08ee 0x26c0d6809f0226) (w 0xd4c16182c70c96 0x14341458289069e 0x17411884e50412 0x16ac13d803d00be)))) (q (q (q (w 0x166a020c02f05c6 0x3642d681670f2a 0xbc4179823b0156 0x17c00d80410072) (w 0x139401e805b00ba 0x8c413d84fb0ce2 0xb8c00785ab0416 0xbc2c785a10042)) (q (w 0x40429980028037 0x58c25c836309e6 0x16ac2c2827b0366 0x15cc02d85a10392) (w 0x52010c02f0b1e 0x7241b54015805e 0x88417685b48073 0xb341cf804b042a))) (q (q (w 0x6cc0cd817d013a 0x16bc09980150072 0xc080836306de 0x16c18a8021001e) (w 0x163c2d085730392 0x13442e85870622 0xfc200ac02f0036 0x604400401b805e)) (q (w 0xe6017822c8043 0x7ca006c02f0019 0x49c31f4041805e 0x132c06981ab0262) (w 0xbc0f9835d0652 0x13e140882e8097 0x1760f388e70e95 0x5ca01ac03507b1))))) (q (q (q (q (w 0x12240ce81950182 0x762030c02f09a2 0xbc20a4063805e 0x1be017820480d3) (w 0x82a03bc02f0411 0xbc118407b805e 0x206017823a80ff 0xb12046c02f04cd)) (q (w 0xbc2e94093805e 0x27e0178388813b 0xea2050c02f04c1 0xbc2ae40a3805e) (w 0x29e01783ce814b 0x19a054c02f07bd 0xbc2084067805e 0xf6017803c8157))) (q (q (w 0xd12056c02f0709 0xbc21a40af805e 0x11601780448167 0x132a013c02f004d) (w 0x1084031402f8082 0x3c02340b580de 0x77447687a4808f 0x41a05bc26303d6)) (q (w 0x212c01c40b98802 0x42410840bb84f6 0x204402840bf8206 0x30640d81bc80a3) (w 0x48c09280cb111d 0x77447e82e8818b 0x31c298807c818f 0x8a064c8d908be)))) (q (q (q (w 0xa7412d832d00f2 0x9ec299805500b2 0xc5418c800f0b56 0x13cc27382e30ae6) (w 0x2011c03909b2 0x6c05d801d0326 0x16414f89050bea 0x14cc2d6806500aa)) (q (w 0x16ac0d3811d04f6 0x6a42b9800f046e 0xe427980170b42 0x166c03d86710d1e) (w 0xc443bc80990046 0x443ce400190ba 0xa742c380270176 0x16405480a30036))) (q (q (w 0x14cc2d6806500aa 0x3c2d5801f04f6 0xb8c2b983150632 0x104265803909e6) (w 0x42da80230b36 0x16aa000c0170b42 0x4601e827b001e 0x42c7805b05c6)) (q (w 0x16c00840018ae6 0x15cc171805d0b1e 0x6188885d0002 0x2941c78031068d) (w 0x10400d84cb042a 0xd2c0ab81c1026e 0xc441318099021a 0x400b85a10006))))))))) (q (q (q (q (q (q (w 0xcdc26d401190ba 0x7540e980070902 0x10400d84cb0a9a 0x3e400885b5043a) (w 0x5c13185a10132 0x15cc18a83190622 0x166c42e80010006 0x55c3b28018800f)) (q (w 0x9643a440118696 0xee404c80110b6a 0xc442cd8007002a 0x1e42e80010006) (w 0xc4413181810ead 0x1c42e80010006 0xc441dc80148023 0x18c0b388cc8033))) (q (q (w 0x26400a824b0382 0x442c7805b0032 0x15cc42e8003000e 0x87403440018002) (w 0x4604685aa800f 0x216200cc001001e 0xbd4185832f00b2 0x65c10e840905be)) (q (w 0x741f3859a803b 0x65c24080910a82 0x13cc26c80c301fe 0x27c03780a30036) (w 0x75c00c80010072 0x7600b85a10b66 0x45416d827104bd 0x161c1a0875c803f)))) (q (q (q (w 0x2d2011c5c706b2 0x16c013c039005a 0x42d9858f03a2 0x762b9801d0032) (w 0x1914436402d816e 0x74496808f0942 0xd040798586807b 0x78c031405d8d1a)) (q (w 0x163c02d81c90616 0x401c84f30b42 0x7400c802d1136 0x246430b8586805b) (w 0x166c01882430212 0xcd43de80c9022a 0x55c08680710c06 0x622032c01d0006))) (q (q (w 0x1402034c32d0172 0x7c139836300ae 0x1d6200fc11504be 0x3a4101804302ce) (w 0x6141cf80bd01a6 0x1a432d801f0802 0x12f427c861f0cb2 0x28426584cd099e)) (q (w 0x161c2d7821d0266 0x3cc113829b0b36 0x16d408a837107ce 0xb0c13b8022803f) (w 0x8d426586370cbe 0x40c4214023853e 0x166c0c080c7041a 0xfd416581c10046))))) (q (q (q (q (w 0x741b7892d007a 0x197c02e86c28047 0x166c10e80a10996 0x740ab81ec807b) (w 0x16bc1f3803c8087 0x16d400f85ad0046 0xc04c866100ca 0x1b42cd401f803a)) (q (w 0x724003801b00c6 0x16842c785b500b6 0xb400f81f70086 0x1e00e80190006) (w 0x7041a3838f015d 0x43401981370192 0x6e00e800302ae 0x93410b812900c1))) (q (q (w 0x7e00684d1043a 0x161c00f80210b35 0x16d407c81a90bfe 0x93401b8568803f) (w 0x20742cd87370176 0x16b41f383ef053e 0x2dc04c801f068e 0x1fc272827b0006)) (q (w 0x11200fc5ab0b6a 0x26400d83eb010a 0xf9c00e8003016e 0x16439182dd003e) (w 0x1dc05384ef00aa 0x2642d085ab0036 0x740008003016e 0x29a00cc0070032)))) (q (q (q (w 0x42d5858f00b6 0x1e00c80070037 0x3d41a887670061 0xc3411f4019802e) (w 0xbbc21f401f810e 0x1aac05f872701a6 0x21c2bd82590b36 0x642da801f0132)) (q (w 0x163c02d830b05ba 0x3c001807709de 0x1c00b801d0002 0x1c00b801a8003) (w 0x902000c5730002 0x7a43e240078676 0x49c33b85a0802f 0x2640bb800909ba))) (q (q (w 0x69c41c8035110e 0x402683ff001e 0x4600a80108033 0x6600c801b801e) (w 0x4026816d009d 0x13441c8019003b 0x6600781a70002 0x4443816509b9)) (q (w 0x221c04c81770012 0x69c02883ff0002 0x44000804d001e 0x72004c00f0032) (w 0x40268009063e 0x2004c00f034e 0x30404c4011910e 0x50c41d83da8033)))))) (q (q (q (q (q (w 0x24c1b1809b0032 0x16ac325827b069e 0x3c03b850d0b5a 0x402680110012) (w 0x6400a808c8033 0x6f200cc00f0b56 0x24c2d9809b03d2 0x1434000827b0a56)) (q (w 0x16b42d585af00ee 0x6c004800f0032 0x2404580008013 0x7bc44d85b68013) (w 0xeda007c0090002 0x43419e833b0e76 0xaa00cc0090002 0x240198157071e))) (q (q (w 0x443ff80988037 0x2ca00ec0b101e2 0x13400e801f805e 0x20c000401d8002) (w 0x4041801c8043 0x225c09b8460803b 0xa12011c009093e 0x8c035837304de)) (q (w 0x25c00481150092 0x3740b4402381e2 0xca402f836901ae 0x9c04f821b059e) (w 0x16cc2d789110b5a 0x1684311859b0af6 0x20c00a858f0012 0x402680f10046)))) (q (q (q (w 0x3143e2401d803a 0x13400e801f0162 0x200ec0210002 0x13440598009045e) (w 0x2ca00fc021001a 0x16d43dc80990022 0x15ec006825909a2 0x402680090b36)) (q (w 0x4041801f003a 0x16cc2a185ae801b 0x4603b850d0b56 0x86c19486a10155) (w 0x16bc2bd891106ca 0x16842d5859b0b66 0x16ba011c01d001a 0x10042d585b3013a))) (q (q (w 0x540088341007e 0x3400e80090046 0x224000400d803e 0x4041800c8023) (w 0x48a006c0010116 0x110c01d835702ea 0xf0444d81ef001e 0x34000804d0012)) (q (w 0xcd44888066803b 0x11c004810d0032 0x13400680170b36 0x8411f40198002) (w 0xc00e80990032 0x1e4200cc009001a 0x1f7449b8347117e 0xca42da816702ae))))) (q (q (q (q (w 0x15ec488821b04b2 0x13642cd85a10012 0x7600680190072 0x7a405b80330131) (w 0x7e00480030002 0x7600080830039 0x400f8083047d 0x12a00fc019001a)) (q (w 0x42bd89110436 0x29c2c7859b0b42 0x642d5801f002a 0x6c00380988043) (w 0xb0a003c0090006 0x12c19580891272 0x8400385b5043a 0x4c05387230642))) (q (q (w 0x7400f80150b1e 0x9ec01c84e709e6 0x642d085ab0b36 0x34000804d0012) (w 0xf42003c0010116 0x1a006c0090466 0x107c000804d00ea 0x38403980288033)) (q (w 0x6e39580090132 0x13200ec5d10001 0x1f200cc0010032 0x7e004800302ae) (w 0xd1a010c00907cd 0x241e681050f2a 0xe0c1a34023902a 0x2b416e8080804f)))) (q (q (q (w 0x54311865b0b5a 0x414078800d022a 0x40268009079a 0x13400d85b3000e) (w 0x2a006c0070002 0xf340078341004a 0x1ec34785ad0012 0x4003804d002e)) (q (w 0x16bc3f886988017 0x7c3bf865b0b6a 0x1042a6800b0132 0x11c00985ad053e) (w 0x134004800d002e 0x16ba005c0070002 0x16cc2b4858f085e 0xc20e801d0032))) (q (q (w 0x134004800b012a 0x404185a10002 0x13400380230017 0x14c2d6400d8002) (w 0x9c3118569000a 0x2400180210022 0x2c2d5827b0b42 0x34000804d000e)) (w 0x10116 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h48 h55 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u77 := (R u111 (R u80 (R u79 Z754 79) 80) 111)
  have u75 := (R u111 (R u80 (R u79 Z757 79) 80) 111)
  have u71 := (R u111 (R u80 (R u79 Z759 79) 80) 111)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1464,Z2965,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z722 u77 77),(R u43 Z1766 43),Z3328,(R Z722 u77 77)⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3739,(R u18 Z1094 18)⟩,⟨Z1274,(R Z2697 u114 114),Z4017,Z1274⟩⟩,⟨⟨(R u1 Z211 1),Z1513,(R Z3015 u114 114),(R u1 Z211 1)⟩,⟨Z934,(R u45 (R u39 Z1867 39) 45),Z3536,Z934⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2269,Z3808,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1328 82),Z2755,(R (R Z4070 u48 48) u112 112),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1545,(R (R Z3118 u123 123) u128 128),(R u1 Z423 1)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3593,(R u18 Z981 18)⟩,⟨Z1211,Z2488,Z3849,Z1211⟩,⟨Z1394,Z2859,Z4161,Z1394⟩⟩,⟨⟨Z565,(R Z1630 u16 16),(R (R Z3226 u125 125) u128 128),Z565⟩,⟨Z1051,(R u43 Z2067 43),Z3682,Z1051⟩,⟨Z1232,(R (R Z2646 u119 119) u123 123),Z3886,Z1232⟩,⟨Z1426,(R Z2911 u128 128),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1473 u61 61),(R Z2990 u50 50),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1810 34),Z3339,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1113 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3784,(R u82 Z1113 82)⟩,⟨(R Z1283 u81 81),Z2710,Z4030,(R Z1283 u81 81)⟩⟩,⟨⟨Z303,Z1520,Z3084,Z303⟩,⟨Z950,(R u34 Z1910 34),Z3542,Z950⟩,⟨Z1184,(R (R Z2274 u107 107) u112 112),Z3826,Z1184⟩,⟨Z1341,Z2782,Z4078,Z1341⟩⟩,⟨⟨(R u65 Z452 65),Z1551,(R Z3123 u128 128),(R u65 Z452 65)⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3613,(R u82 Z1000 82)⟩,⟨Z1215,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3861,Z1215⟩,⟨Z1400,Z2875,Z1400,Z1400⟩⟩,⟨⟨(R Z588 u16 16),(R u80 Z1649 80),(R u63 Z3265 63),(R Z588 u16 16)⟩,⟨Z1059,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3691,Z1059⟩,⟨Z1236,Z2665,(R (R Z3909 u48 48) u112 112),Z1236⟩,⟨Z1430,(R (R Z2933 u59 59) u61 61),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R (R (R Z1497 u77 77) u95 95) u125 125),Z2995,(R (R Z139 u71 71) u75 75)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),Z3408,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,Z2223,Z3791,Z1129⟩,⟨(R u18 Z1290 18),(R (R Z2726 u55 55) u61 61),Z4045,(R u18 Z1290 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1530,(R Z3092 u59 59),(R u39 Z310 39)⟩,⟨Z961,(R u98 Z1932 98),Z3572,Z961⟩,⟨Z1190,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3833,Z1190⟩,⟨(R Z1364 u59 59),Z2789,(R (R Z4138 u48 48) u112 112),(R Z1364 u59 59)⟩⟩,⟨⟨(R Z507 u66 66),(R u63 Z1562 63),(R Z3199 u61 61),(R Z507 u66 66)⟩,⟨(R u82 Z1011 82),(R u39 Z2021 39),Z3619,(R u82 Z1011 82)⟩,⟨Z1223,(R (R Z2616 u55 55) u59 59),Z3875,Z1223⟩,⟨Z1404,(R Z2884 u55 55),Z1404,Z1404⟩⟩,⟨⟨Z626,(R u98 Z1736 98),(R u63 Z3271 63),Z626⟩,⟨Z1069,(R u34 Z2128 34),Z3721,Z1069⟩,⟨(R Z1256 u17 17),Z2679,Z3925,(R Z1256 u17 17)⟩,⟨Z1438,Z2946,Z1438,Z1438⟩⟩⟩,⟨⟨⟨Z194,Z1502,Z3004,Z194⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),Z3493,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1154 u55 55),(R u43 Z2232 43),Z3801,(R Z1154 u55 55)⟩,⟨(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),Z4050,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z377 u16 16),Z1539,Z3111,(R Z377 u16 16)⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),Z3578,(R Z966 u81 81)⟩,⟨Z1199,(R u45 Z2339 45),Z3840,Z1199⟩,⟨(R (R Z1389 u95 95) u123 123),Z2799,Z4154,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u43 Z521 43),Z1606,Z3221,(R u43 Z521 43)⟩,⟨Z1037,(R (R Z2058 u103 103) u112 112),Z3639,Z1037⟩,⟨Z1227,(R (R Z2641 u119 119) u123 123),Z3882,Z1227⟩,⟨Z1421,(R (R Z2906 u119 119) u128 128),Z1421,Z1421⟩⟩,⟨⟨(R u45 Z638 45),(R u43 (R u39 Z1751 39) 43),Z3318,(R u45 Z638 45)⟩,⟨Z1076,(R u98 Z2148 98),Z3733,Z1076⟩,⟨Z1265,Z2690,Z3939,Z1265⟩,⟨Z1442,(R (R Z2960 u123 123) u125 125),Z1442,Z1442⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u61 61),Z2966,(R u65 Z24 65)⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R (R Z1793 u97 97) u103 103) u107 107),Z3333,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3741,(R u82 Z1103 82)⟩,⟨Z1277,(R Z2699 u114 114),Z4018,Z1277⟩⟩,⟨⟨(R u65 Z239 65),Z1515,(R Z3016 u114 114),(R u65 Z239 65)⟩,⟨Z935,(R u39 Z1868 39),Z3538,Z935⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3809,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1329 82),Z2757,Z4073,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1546,(R (R Z3119 u123 123) u128 128),(R u1 Z424 1)⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3594,(R u18 Z983 18)⟩,⟨Z1212,Z2499,Z3854,Z1212⟩,⟨Z1395,Z2870,Z1395,Z1395⟩⟩,⟨⟨Z573,(R Z1631 u16 16),(R (R Z3227 u125 125) u128 128),Z573⟩,⟨Z1053,(R u45 (R u43 Z2076 43) 45),Z3683,Z1053⟩,⟨Z1233,Z2647,Z3890,Z1233⟩,⟨Z1427,Z2912,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1478,(R Z2991 u50 50),(R u1 Z99 1)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1813 34),Z3341,(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1115 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3786,(R u82 Z1115 82)⟩,⟨(R Z1285 u81 81),(R (R Z2721 u55 55) u61 61),Z4034,(R Z1285 u81 81)⟩⟩,⟨⟨(R u39 Z304 39),Z1527,Z3085,(R u39 Z304 39)⟩,⟨Z951,(R u34 Z1911 34),Z3543,Z951⟩,⟨Z1185,(R u45 Z2294 45),Z3827,Z1185⟩,⟨Z1344,Z2783,(R (R Z4135 u48 48) u112 112),Z1344⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1552,Z3177,(R (R Z455 u75 75) u77 77)⟩,⟨(R u82 Z1007 82),Z2011,Z3614,(R u82 Z1007 82)⟩,⟨Z1217,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866,Z1217⟩,⟨Z1401,(R Z2880 u55 55),Z1401,Z1401⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z1654 u95 95) u128 128),(R u63 Z3266 63),(R Z590 u16 16)⟩,⟨Z1063,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3716,Z1063⟩,⟨Z1239,(R Z2671 u50 50),Z3914,Z1239⟩,⟨Z1432,(R (R Z2934 u59 59) u61 61),Z1432,Z1432⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2997,Z146⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z3436,(R u82 Z906 82)⟩,⟨Z1135,(R u43 Z2226 43),Z3792,Z1135⟩,⟨(R u18 Z1293 18),Z2733,Z4046,(R u18 Z1293 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1533,(R Z3093 u59 59),(R u39 Z316 39)⟩,⟨Z962,(R u98 Z1936 98),Z3574,Z962⟩,⟨Z1191,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3835,Z1191⟩,⟨(R Z1366 u59 59),Z2793,(R (R Z4139 u48 48) u112 112),(R Z1366 u59 59)⟩⟩,⟨⟨Z515,(R u63 Z1566 63),(R Z3200 u61 61),Z515⟩,⟨Z1023,(R Z2037 u48 48),Z3620,Z1023⟩,⟨Z1224,(R (R Z2619 u55 55) u59 59),Z3877,Z1224⟩,⟨Z1406,Z2897,Z1406,Z1406⟩⟩,⟨⟨(R u45 Z627 45),(R u98 Z1739 98),(R u63 Z3273 63),(R u45 Z627 45)⟩,⟨(R Z1070 u81 81),(R u34 Z2131 34),Z3722,(R Z1070 u81 81)⟩,⟨(R Z1259 u17 17),Z2680,(R (R Z3931 u48 48) u112 112),(R Z1259 u17 17)⟩,⟨Z1439,Z2948,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1503,Z3007,(R u1 Z205 1)⟩,⟨Z917,Z1852,Z3495,Z917⟩,⟨(R Z1155 u55 55),(R u43 Z2233 43),Z3803,(R Z1155 u55 55)⟩,⟨(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R (R Z4056 u48 48) u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z378 u16 16),Z1540,Z3112,(R Z378 u16 16)⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),Z3579,(R Z967 u81 81)⟩,⟨Z1201,Z2374,Z3841,Z1201⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2802 u114 114),Z4155,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u43 Z522 43),(R Z1627 u16 16),Z3222,(R u43 Z522 43)⟩,⟨Z1038,(R (R Z2059 u103 103) u112 112),Z3641,Z1038⟩,⟨Z1228,(R (R Z2642 u119 119) u123 123),Z3883,Z1228⟩,⟨Z1423,(R (R Z2907 u119 119) u128 128),Z1423,Z1423⟩⟩,⟨⟨Z671,(R u43 (R u39 Z1763 39) 43),Z3323,Z671⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3735,(R u18 Z1081 18)⟩,⟨Z1267,Z2691,(R (R Z3952 u48 48) u112 112),Z1267⟩,⟨Z1444,(R (R Z2961 u123 123) u125 125),Z1444,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u61 61),Z2968,(R u65 Z25 65)⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3335,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1107 82),(R u43 Z2172 43),Z3756,(R u82 Z1107 82)⟩,⟨Z1280,Z2700,Z4019,Z1280⟩⟩,⟨⟨Z249,Z1516,(R Z3017 u114 114),Z249⟩,⟨Z937,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3539,Z937⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2271 u107 107) u112 112),Z3817,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u82 Z1332 82),(R Z2779 u50 50),Z4074,(R u82 Z1332 82)⟩⟩,⟨⟨Z429,Z1547,(R (R Z3120 u123 123) u128 128),Z429⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3595,(R u82 Z997 82)⟩,⟨Z1213,Z2525,Z3858,Z1213⟩,⟨Z1397,Z2871,Z1397,Z1397⟩⟩,⟨⟨Z575,(R u80 Z1644 80),(R u63 Z3236 63),Z575⟩,⟨Z1057,(R u45 (R u43 Z2077 43) 45),Z3684,Z1057⟩,⟨Z1234,Z2652,Z3900,Z1234⟩,⟨Z1428,Z2920,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1495 u95 95) u125 125),Z2992,(R u1 Z103 1)⟩,⟨(R u80 (R u79 Z811 79) 80),Z1824,Z3397,(R u80 (R u79 Z811 79) 80)⟩,⟨(R u82 Z1120 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3787,(R u82 Z1120 82)⟩,⟨(R Z1286 u81 81),(R (R Z2722 u55 55) u61 61),Z4035,(R Z1286 u81 81)⟩⟩,⟨⟨Z306,Z1528,Z3089,Z306⟩,⟨Z952,(R u34 Z1916 34),Z3553,Z952⟩,⟨Z1187,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3829,Z1187⟩,⟨Z1349,Z2787,(R (R Z4136 u48 48) u112 112),Z1349⟩⟩,⟨⟨Z460,(R u63 Z1557 63),Z3194,Z460⟩,⟨(R u82 Z1008 82),(R u39 Z2014 39),Z3615,(R u82 Z1008 82)⟩,⟨Z1218,Z2594,Z3873,Z1218⟩,⟨Z1402,(R Z2881 u55 55),Z1402,Z1402⟩⟩,⟨⟨(R u80 Z610 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3268 63),(R u80 Z610 80)⟩,⟨Z1064,(R u34 Z2125 34),Z3718,Z1064⟩,⟨Z1247,(R Z2673 u50 50),Z3923,Z1247⟩,⟨Z1433,(R (R Z2935 u59 59) u61 61),Z1433,Z1433⟩⟩⟩,⟨⟨⟨Z158,Z1500,Z2998,Z158⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z3437,(R u82 Z907 82)⟩,⟨(R Z1151 u55 55),(R u43 Z2227 43),Z3799,(R Z1151 u55 55)⟩,⟨(R u18 Z1303 18),Z2736,Z4048,(R u18 Z1303 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1534,(R Z3094 u59 59),(R u39 Z319 39)⟩,⟨Z963,(R u98 Z1937 98),Z3575,Z963⟩,⟨Z1192,Z2329,Z3837,Z1192⟩,⟨(R Z1367 u59 59),Z2794,(R (R Z4140 u48 48) u112 112),(R Z1367 u59 59)⟩⟩,⟨⟨(R u43 Z516 43),(R u63 Z1568 63),(R Z3201 u61 61),(R u43 Z516 43)⟩,⟨Z1025,Z2053,Z3632,Z1025⟩,⟨Z1225,(R (R Z2620 u55 55) u59 59),Z3880,Z1225⟩,⟨Z1411,Z2898,Z1411,Z1411⟩⟩,⟨⟨(R u45 Z628 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3290 u48 48),(R u45 Z628 45)⟩,⟨(R Z1072 u81 81),(R u34 Z2134 34),Z3724,(R Z1072 u81 81)⟩,⟨Z1262,Z2681,Z3936,Z1262⟩,⟨Z1440,Z2958,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1504,Z3010,(R u1 Z206 1)⟩,⟨Z922,(R u45 (R u39 Z1854 39) 45),Z3496,Z922⟩,⟨Z1156,(R Z2249 u48 48),Z3805,Z1156⟩,⟨(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),Z4060,(R u82 Z1323 82)⟩⟩,⟨⟨Z406,Z1541,Z3113,Z406⟩,⟨Z970,(R u98 Z1948 98),Z3589,Z970⟩,⟨Z1202,Z2375,Z3842,Z1202⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2804 u114 114),Z4158,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u43 Z528 43),Z1628,(R (R Z3224 u125 125) u128 128),(R u43 Z528 43)⟩,⟨Z1043,Z2064,Z3658,Z1043⟩,⟨Z1230,(R Z2643 u119 119),Z3884,Z1230⟩,⟨Z1424,(R (R Z2909 u119 119) u128 128),Z1424,Z1424⟩⟩,⟨⟨Z677,(R u43 (R u39 Z1764 39) 43),Z3325,Z677⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3737,(R u18 Z1083 18)⟩,⟨Z1268,Z2693,Z3956,Z1268⟩,⟨Z1447,(R Z2962 u123 123),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),(R Z2989 u50 50),(R u65 Z28 65)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z1802 34),Z3337,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1109 82),(R u43 Z2179 43),Z3763,(R u82 Z1109 82)⟩,⟨(R Z1282 u81 81),Z2707,(R (R Z4025 u48 48) u112 112),(R Z1282 u81 81)⟩⟩,⟨⟨Z261,Z1519,Z3071,Z261⟩,⟨Z948,(R u34 Z1906 34),Z3540,Z948⟩,⟨Z1182,(R (R Z2272 u107 107) u112 112),Z3823,Z1182⟩,⟨Z1337,Z2781,Z4077,Z1337⟩⟩,⟨⟨(R u65 Z441 65),Z1548,(R (R Z3122 u123 123) u128 128),(R u65 Z441 65)⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3596,(R u82 Z998 82)⟩,⟨Z1214,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3860,Z1214⟩,⟨Z1399,Z2874,Z1399,Z1399⟩⟩,⟨⟨(R Z586 u16 16),(R u80 Z1646 80),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z586 u16 16)⟩,⟨Z1058,(R u43 Z2080 43),Z3686,Z1058⟩,⟨Z1235,Z2656,Z3903,Z1235⟩,⟨Z1429,Z2922,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1496 u77 77) u95 95) u125 125),Z2994,(R u65 Z130 65)⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1826 98),Z3403,(R (R u80 Z829 80) u112 112)⟩,⟨Z1126,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3789,Z1126⟩,⟨Z1288,(R (R Z2724 u55 55) u61 61),(R (R Z4041 u48 48) u112 112),Z1288⟩⟩,⟨⟨(R u39 Z307 39),Z1529,Z3090,(R u39 Z307 39)⟩,⟨Z960,(R u34 Z1917 34),Z3559,Z960⟩,⟨Z1188,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3830,Z1188⟩,⟨(R Z1363 u59 59),Z2788,(R (R Z4137 u48 48) u112 112),(R Z1363 u59 59)⟩⟩,⟨⟨Z471,(R u63 Z1560 63),(R Z3198 u61 61),Z471⟩,⟨(R u82 Z1009 82),(R u39 Z2017 39),Z3617,(R u82 Z1009 82)⟩,⟨Z1222,(R (R Z2615 u55 55) u59 59),Z3874,Z1222⟩,⟨Z1403,(R Z2883 u55 55),Z1403,Z1403⟩⟩,⟨⟨Z624,(R u98 Z1735 98),(R u63 Z3269 63),Z624⟩,⟨Z1065,(R u34 Z2126 34),Z3719,Z1065⟩,⟨Z1248,Z2678,Z3924,Z1248⟩,⟨Z1436,(R (R Z2938 u59 59) u61 61),Z1436,Z1436⟩⟩⟩,⟨⟨⟨Z159,Z1501,Z3003,Z159⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z3488,(R u82 Z910 82)⟩,⟨(R Z1153 u55 55),(R u43 Z2231 43),Z3800,(R Z1153 u55 55)⟩,⟨(R u18 Z1306 18),(R (R Z2747 u119 119) u125 125),Z4049,(R u18 Z1306 18)⟩⟩,⟨⟨Z363,Z1535,(R Z3096 u59 59),Z363⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),Z3577,(R Z964 u81 81)⟩,⟨Z1196,(R u45 Z2337 45),Z3839,Z1196⟩,⟨Z1369,Z2795,Z4153,Z1369⟩⟩,⟨⟨Z520,(R u63 Z1571 63),Z3220,Z520⟩,⟨Z1032,Z2056,Z3635,Z1032⟩,⟨Z1226,Z2624,Z3881,Z1226⟩,⟨Z1413,Z2904,Z1413,Z1413⟩⟩,⟨⟨(R u45 Z637 45),Z1746,Z3317,(R u45 Z637 45)⟩,⟨(R Z1074 u81 81),(R u98 Z2145 98),Z3725,(R Z1074 u81 81)⟩,⟨Z1264,Z2682,Z3938,Z1264⟩,⟨Z1441,(R (R Z2959 u123 123) u125 125),Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1510,(R Z3013 u114 114),(R u1 Z207 1)⟩,⟨Z926,(R u45 (R u39 Z1866 39) 45),Z3524,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),Z2265,Z3806,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u82 Z1325 82),Z2753,Z4061,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1542,Z3117,(R u1 Z421 1)⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),Z3591,(R u18 Z974 18)⟩,⟨Z1210,(R (R Z2377 u109 109) u112 112),Z3848,Z1210⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2805 u114 114),Z4160,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u43 Z532 43),(R Z1629 u16 16),(R (R Z3225 u125 125) u128 128),(R u43 Z532 43)⟩,⟨(R Z1044 u17 17),(R u45 (R u43 Z2065 43) 45),Z3680,(R Z1044 u17 17)⟩,⟨Z1231,(R (R Z2645 u119 119) u123 123),Z3885,Z1231⟩,⟨Z1425,(R (R Z2910 u119 119) u128 128),Z1425,Z1425⟩⟩,⟨⟨(R u80 Z713 80),(R u39 Z1765 39),Z3327,(R u80 Z713 80)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3738,(R u18 Z1087 18)⟩,⟨Z1273,(R Z2696 u114 114),Z3959,Z1273⟩,⟨Z1452,(R (R Z2964 u123 123) u125 125),Z1452,Z1452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

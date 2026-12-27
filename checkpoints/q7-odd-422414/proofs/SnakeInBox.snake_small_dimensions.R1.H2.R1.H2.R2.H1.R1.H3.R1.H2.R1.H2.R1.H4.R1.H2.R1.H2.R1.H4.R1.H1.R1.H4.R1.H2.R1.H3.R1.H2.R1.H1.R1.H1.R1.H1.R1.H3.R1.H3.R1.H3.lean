import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2394477 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4228309039) (lf 3440961) (lf 141838208024582)) (node (lf 7674638256168252850316) (lf 62127843434513) (lf 95667175669776) (lf 7674638256168252850316)) (node (lf 88521357615255) (lf 778271) (lf 88521357615255) (lf 88521357615255)) (node (lf 96218744414351) (lf 132506990543024) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13355901063) (lf 12027736546106405347334) (lf 3539287) (lf 13355901063)) (node (lf 3557007381) (lf 118211795902611) (lf 117658348077086) (lf 3557007381)) (node (lf 10805829777) (lf 1892455) (lf 10805829777) (lf 10805829777)) (node (lf 132503030849681) (lf 136905574121688) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 15944059559947) (lf 15638077641) (lf 3285391) (lf 15944059559947)) (node (lf 118209782210711) (lf 119311441649815) (lf 2031736) (lf 118209782210711)) (node (lf 1035923583082487942) (lf 13282196222757367775272) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191))) (node (node (lf 96217938927759) (lf 15906513101) (lf 3219847) (lf 96217938927759)) (node (lf 87421711769747) (lf 136903762043081) (lf 87421711769747) (lf 87421711769747)) (node (lf 11745452171) (lf 129757540335786) (lf 11745452171) (lf 11745452171)) (node (lf 466997) (lf 3522847) (lf 466997) (lf 466997)))) (node (node (node (lf 9799024774) (lf 1441185969646010400) (lf 3547567) (lf 9799024774)) (node (lf 1812127763) (lf 132505178595529) (lf 131951059927056) (lf 1812127763)) (node (lf 87971601793166) (lf 14832836817) (lf 87971601793166) (lf 87971601793166)) (node (lf 96218677297294) (lf 203417436569650) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 109962438189190) (lf 127008023060679) (lf 3490139) (lf 109962438189190)) (node (lf 3691241495) (lf 14832804051) (lf 1425454) (lf 3691241495)) (node (lf 1417385) (lf 127008828350631) (lf 1417385) (lf 1417385)) (node (lf 1378131176279400466) (lf 7852630077) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 1171471) (lf 1663051) (lf 3506545) (lf 1171471)) (node (lf 963870386419851410) (lf 118761685827734) (lf 136353267253326) (lf 963870386419851410)) (node (lf 3288670217) (lf 136905372803273) (lf 3288670217) (lf 3288670217)) (node (lf 11437260579666835849238) (lf 3547567) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 113810124955787) (lf 15906480269) (lf 3441021) (lf 113810124955787)) (node (lf 1286173) (lf 5570650139) (lf 1286173) (lf 1286173)) (node (lf 7315267629) (lf 1639371844329504812) (lf 7315267629) (lf 7315267629)) (node (lf 991289) (lf 3326245) (lf 991289) (lf 991289)))) (node (node (node (lf 1543626759) (lf 178126521466952) (lf 3359055) (lf 1543626759)) (node (lf 10403094675) (lf 16174948557) (lf 1277980) (lf 10403094675)) (node (lf 2214846481) (lf 14765719760) (lf 2214846481) (lf 2214846481)) (node (lf 62125695688721) (lf 958549) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 9597722763) (lf 1035941177416278150) (lf 3162467) (lf 9597722763)) (node (lf 30238650327059) (lf 14564368533) (lf 113261912113206) (lf 30238650327059)) (node (lf 1368103) (lf 127008761233574) (lf 1368103) (lf 1368103)) (node (lf 4094107701) (lf 778303) (lf 4094107701) (lf 4094107701))) (node (node (lf 43432789811215) (lf 13893197963) (lf 3424627) (lf 43432789811215)) (node (lf 10330573028833030750228) (lf 5973401673) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12416524455) (lf 1117024664621220008) (lf 12416524455) (lf 12416524455)) (node (lf 101167352037526) (lf 3522841) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113811198697607) (lf 114912858300615) (lf 3383707) (lf 113811198697607)) (node (lf 8117288054694580748428) (lf 1558297153620230170) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 131957301805228) (lf 15906218125) (lf 15906218125)) (node (lf 136351858458792) (lf 3457327) (lf 136351858458792) (lf 136351858458792)))) (node (node (node (lf 10134610055) (lf 14228750536) (lf 3359063) (lf 10134610055)) (node (lf 12013756563) (lf 16174948497) (lf 136349911810076) (lf 12013756563)) (node (lf 270365) (lf 120960776274080) (lf 270365) (lf 270365)) (node (lf 97318524526737) (lf 2039929) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 11476885643) (lf 14027399367) (lf 3457383) (lf 11476885643)) (node (lf 118208171532435) (lf 12617996333166656897046) (lf 1687630) (lf 118208171532435)) (node (lf 127005875314855) (lf 62129454243881) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443154611) (lf 3195139) (lf 16443154611) (lf 16443154611))) (node (node (lf 43433863667727) (lf 14027432139) (lf 3424633) (lf 43433863667727)) (node (lf 1946378259) (lf 14564384981) (lf 1946378259) (lf 1946378259)) (node (lf 15637881001) (lf 1859787) (lf 15637881001) (lf 15637881001)) (node (lf 3825655849) (lf 3359007) (lf 3825655849) (lf 3825655849))) (node (node (lf 82209907429036952849072140) (lf 114363102478478) (lf 3506559) (lf 82209907429036952849072140)) (node (lf 17044242358287) (lf 14832738461) (lf 17044242358287) (lf 17044242358287)) (node (lf 11142112670088899641358) (lf 1657386792259289136) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 499741) (lf 3522871) (lf 499741) (lf 499741))))) (node (node (node (node (lf 1138823) (lf 4228309023) (lf 3473729) (lf 1138823)) (node (lf 7674638256168252833928) (lf 14027448525) (lf 1179664) (lf 7674638256168252833928)) (node (lf 88521357615247) (lf 6376054863) (lf 88521357615247) (lf 88521357615247)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13356032135) (lf 118211393167559) (lf 3359067) (lf 13356032135)) (node (lf 116560313360530) (lf 14228807826) (lf 126454441230366) (lf 116560313360530)) (node (lf 10805813393) (lf 57731273252903) (lf 10805813393) (lf 10805813393)) (node (lf 797232803100295312) (lf 136905574121656) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 24740957921293) (lf 15638143177) (lf 3375473) (lf 24740957921293)) (node (lf 118209782145159) (lf 118211661586583) (lf 117661569302606) (lf 118209782145159)) (node (lf 1035927981128999046) (lf 136905372803303) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 31339772796967) (lf 3449251) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 113810124972175) (lf 14027432077) (lf 3375485) (lf 113810124972175)) (node (lf 87421711769739) (lf 16711885013) (lf 87421711769739) (lf 87421711769739)) (node (lf 95669055742090) (lf 1941613) (lf 95669055742090) (lf 95669055742090)) (node (lf 8120639541) (lf 3178789) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 1105927) (lf 1441185969645944864) (lf 3178821) (lf 1105927)) (node (lf 3422740499) (lf 16174948559) (lf 136349106503696) (lf 3422740499)) (node (lf 87971601760398) (lf 14832836769) (lf 87971601760398) (lf 87971601760398)) (node (lf 1450033) (lf 203416228479026) (lf 1450033) (lf 1450033))) (node (node (lf 2885804043) (lf 127008023109831) (lf 3539291) (lf 2885804043)) (node (lf 5838725143) (lf 16443416787) (lf 131953073193006) (lf 5838725143)) (node (lf 1482921) (lf 127558852821190) (lf 1482921) (lf 1482921)) (node (lf 100617462112403) (lf 208914994790492) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 17043571204107) (lf 5302231115) (lf 3539313) (lf 17043571204107)) (node (lf 963870385950048390) (lf 118211594469526) (lf 126458199326806) (lf 963870385950048390)) (node (lf 7046832169) (lf 136905372803241) (lf 7046832169) (lf 7046832169)) (node (lf 101717107859607) (lf 3383707) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113811198697611) (lf 1695823) (lf 3473789) (lf 113811198697611)) (node (lf 85837127663781805736280084) (lf 1558297154291384394) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7315234829) (lf 16175177933) (lf 7315234829) (lf 7315234829)) (node (lf 136901614297269) (lf 3162411) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 2617368583) (lf 1679561) (lf 3440975) (lf 2617368583)) (node (lf 10403111059) (lf 14027432081) (lf 113260167282716) (lf 10403111059)) (node (lf 270367) (lf 14765719712) (lf 270367) (lf 270367)) (node (lf 3288670225) (lf 7852433461) (lf 3288670225) (lf 3288670225))) (node (node (lf 10403045515) (lf 1035945575462789254) (lf 3309923) (lf 10403045515)) (node (lf 30238650327047) (lf 16443482325) (lf 126456051843126) (lf 30238650327047)) (node (lf 56628540203047) (lf 1908841) (lf 56628540203047) (lf 56628540203047)) (node (lf 7852204085) (lf 25636356158) (lf 7852204085) (lf 7852204085))) (node (node (lf 43433863553039) (lf 113263389532298) (lf 3473779) (lf 43433863553039)) (node (lf 10330573028833030750216) (lf 8120901719) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 15637749927) (lf 1941731) (lf 15637749927) (lf 15637749927)) (node (lf 100617260679318) (lf 3391773) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 113811198828687) (lf 114912858300559) (lf 3408255) (lf 113811198828687)) (node (lf 8117414157133615939724) (lf 1810525) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1433647) (lf 1974385) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 3522863) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 1630279) (lf 3408215) (lf 11208351879)) (node (lf 14161240211) (lf 8855378520966094717072) (lf 95668115193886) (lf 14161240211)) (node (lf 270353) (lf 1859683) (lf 270353) (lf 270353)) (node (lf 132503030849709) (lf 1693419988130267192) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13624369291) (lf 14564270279) (lf 3211625) (lf 13624369291)) (node (lf 118209782145171) (lf 12617996333166656798742) (lf 1753174) (lf 118209782145171)) (node (lf 100617059360903) (lf 66527500755017) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443187381) (lf 3260675) (lf 16443187381) (lf 16443187381))) (node (node (lf 87420906365067) (lf 14832738507) (lf 3449251) (lf 87420906365067)) (node (lf 1946378251) (lf 136903762043093) (lf 1946378251) (lf 1946378251)) (node (lf 1400875) (lf 1859755) (lf 1400875) (lf 1400875)) (node (lf 466999) (lf 3440927) (lf 466999) (lf 466999))) (node (node (lf 82209907429036952849072136) (lf 114363102445710) (lf 3539327) (lf 82209907429036952849072136)) (node (lf 86441664369572614550798358) (lf 121510263619740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97318524510375) (lf 132506789224625) (lf 97318524510375) (lf 97318524510375)) (node (lf 516151) (lf 3350935) (lf 516151) (lf 516151))))) (node (node (node (node (lf 1204359) (lf 4228243487) (lf 3506497) (lf 1204359)) (node (lf 1204243) (lf 132505178595533) (lf 113259361976336) (lf 1204243)) (node (lf 88521357582479) (lf 6376054815) (lf 88521357582479) (lf 88521357582479)) (node (lf 96768768688270) (lf 7852417075) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 2751602697) (lf 127007486189767) (lf 3391835) (lf 2751602697)) (node (lf 1237015) (lf 14363025554) (lf 131951999451166) (lf 1237015)) (node (lf 88521290514576) (lf 1612345848116068390) (lf 88521290514576) (lf 88521290514576)) (node (lf 1080961228892078224) (lf 136905573990584) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 112710479093899) (lf 14564270217) (lf 3457393) (lf 112710479093899)) (node (lf 819742003734659206) (lf 118761685926086) (lf 126457662455886) (lf 819742003734659206)) (node (lf 3825541159) (lf 136904835915977) (lf 3825541159) (lf 3825541159)) (node (lf 11437260579666835947558) (lf 3482023) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 113811198713999) (lf 15906611405) (lf 3391869) (lf 113811198713999)) (node (lf 85772310036618) (lf 16711885001) (lf 85772310036618) (lf 85772310036618)) (node (lf 4094009387) (lf 7584194637) (lf 4094009387) (lf 4094009387)) (node (lf 466985) (lf 3195173) (lf 466985) (lf 466985)))) (node (node (node (lf 1006706695) (lf 1441185969377509408) (lf 3342661) (lf 1006706695)) (node (lf 5570224147) (lf 14027448465) (lf 86871887822876) (lf 5570224147)) (node (lf 87421510402190) (lf 14832771233) (lf 87421510402190) (lf 87421510402190)) (node (lf 3288719377) (lf 2007157) (lf 3288719377) (lf 3288719377))) (node (node (lf 5033287691) (lf 118211393151111) (lf 3318163) (lf 5033287691)) (node (lf 5838659591) (lf 14832836821) (lf 136351119769646) (lf 5838659591)) (node (lf 1482925) (lf 127558852821158) (lf 1482925) (lf 1482925)) (node (lf 12081062034) (lf 208914994659388) (lf 12081062034) (lf 12081062034))) (node (node (lf 43431850270727) (lf 5302214667) (lf 3359091) (lf 43431850270727)) (node (lf 963870386419851398) (lf 1777753) (lf 136354877866086) (lf 963870386419851398)) (node (lf 7046897705) (lf 1080992019110232232) (lf 7046897705) (lf 7046897705)) (node (lf 101167352135846) (lf 3375377) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 96217938911367) (lf 12322848423588720623630) (lf 3539325) (lf 96217938911367)) (node (lf 85837127663781805736280076) (lf 1558297154291384346) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11879686315) (lf 16175177901) (lf 11879686315) (lf 11879686315)) (node (lf 136901614297257) (lf 3309867) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 2617434119) (lf 1745097) (lf 3457359) (lf 2617434119)) (node (lf 12013723795) (lf 16174948553) (lf 126454307012636) (lf 12013723795)) (node (lf 2214846481) (lf 14765654176) (lf 2214846481) (lf 2214846481)) (node (lf 7583703081) (lf 136905641074869) (lf 7583703081) (lf 7583703081))) (node (node (lf 11476787339) (lf 7047094345) (lf 3342691) (lf 11476787339)) (node (lf 47832447049751) (lf 9003002018649834406036) (lf 131953610063926) (lf 47832447049751)) (node (lf 100617059377319) (lf 66528037642343) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074901) (lf 3162371) (lf 4094074901) (lf 4094074901))) (node (node (lf 43432789794827) (lf 6241755211) (lf 3539315) (lf 43432789794827)) (node (lf 1269787) (lf 8120901717) (lf 1269787) (lf 1269787)) (node (lf 12416589993) (lf 1941707) (lf 12416589993) (lf 12416589993)) (node (lf 1515577) (lf 3490077) (lf 1515577) (lf 1515577))) (node (node (lf 7600842263877932630150) (lf 114912858267791) (lf 3441023) (lf 7600842263877932630150)) (node (lf 8117414157133615890572) (lf 761885) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11142112670088899674150) (lf 1657386792527921200) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 499765) (lf 3277107) (lf 499765) (lf 499765)))) (node (node (node (lf 13355835527) (lf 56630687948871) (lf 3424599) (lf 13355835527)) (node (lf 14161436819) (lf 1728595) (lf 1294366) (lf 14161436819)) (node (lf 88521357631633) (lf 23757373539) (lf 88521357631633) (lf 88521357631633)) (node (lf 97318524493969) (lf 1693419988130136120) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13624500363) (lf 15638012103) (lf 3342697) (lf 13624500363)) (node (lf 100615985488007) (lf 12617996332616565440534) (lf 1884262) (lf 100615985488007)) (node (lf 127005875364007) (lf 66527500754985) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058197) (lf 3293443) (lf 12685058197) (lf 12685058197))) (node (node (lf 113809185431691) (lf 15906480331) (lf 3539321) (lf 113809185431691)) (node (lf 2080595987) (lf 14564384969) (lf 2080595987) (lf 2080595987)) (node (lf 163830185680906) (lf 15235375275) (lf 163830185680906) (lf 163830185680906)) (node (lf 8120639543) (lf 3473695) (lf 8120639543) (lf 8120639543))) (node (node (lf 88520417992841) (lf 113813011087502) (lf 85771570872336) (lf 88520417992841)) (node (lf 86441664369572614550798350) (lf 778327) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97318524510351) (lf 132506990739664) (lf 97318524510351) (lf 97318524510351)) (node (lf 516143) (lf 3375425) (lf 516143) (lf 516143))))) (node (node (node (node (lf 1204363) (lf 1441185969646010416) (lf 3522881) (lf 1204363)) (node (lf 1812111379) (lf 14027448521) (lf 126453501706256) (lf 1812111379)) (node (lf 87971601793174) (lf 6375989279) (lf 87971601793174) (lf 87971601793174)) (node (lf 96768768655502) (lf 203417436569682) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 92368641532038) (lf 113812943986823) (lf 3440987) (lf 92368641532038)) (node (lf 2080563219) (lf 14564368595) (lf 136350046027806) (lf 2080563219)) (node (lf 160532187676712) (lf 128108608413863) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 136904768684216) (lf 1466419) (lf 1466419))) (node (node (lf 918828891648401546) (lf 8560262142083443769480) (lf 3482023) (lf 918828891648401546)) (node (lf 963857191810515078) (lf 118761685926038) (lf 131955220676686) (lf 963857191810515078)) (node (lf 3825606697) (lf 136904835915945) (lf 3825606697) (lf 3825606697)) (node (lf 11437260579666835947542) (lf 3514795) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 96217938911371) (lf 14832738445) (lf 3416479) (lf 96217938911371)) (node (lf 86871821664394) (lf 1117012018962530504) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094042157) (lf 7584194605) (lf 4094042157) (lf 4094042157)) (node (lf 8120639529) (lf 3309861) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 1543577607) (lf 1441184869865881632) (lf 3211591) (lf 1543577607)) (node (lf 10134659219) (lf 132505178595473) (lf 95667980976156) (lf 10134659219)) (node (lf 1318945) (lf 14564335777) (lf 1318945) (lf 1318945)) (node (lf 7583703087) (lf 991349) (lf 7583703087) (lf 7583703087))) (node (node (lf 2885902347) (lf 963883583378350214) (lf 3514795) (lf 2885902347)) (node (lf 5838921751) (lf 16443449557) (lf 1490998) (lf 5838921751)) (node (lf 12081004712) (lf 127558852591782) (lf 12081004712) (lf 12081004712)) (node (lf 1482805) (lf 208914457788476) (lf 1482805) (lf 1482805))) (node (node (lf 25840603766799) (lf 13893214411) (lf 3391859) (lf 25840603766799)) (node (lf 5972877333) (lf 5973401685) (lf 136355548954736) (lf 5972877333)) (node (lf 11879653543) (lf 1117020816129196200) (lf 11879653543) (lf 11879653543)) (node (lf 101167352135830) (lf 3522833) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 113810124955783) (lf 12322848423588720590862) (lf 3359103) (lf 113810124955783)) (node (lf 121506840682651) (lf 1558297154291318810) (lf 121506840682651) (lf 121506840682651)) (node (lf 15906250925) (lf 132507057627309) (lf 15906250925) (lf 15906250925)) (node (lf 101717040857256) (lf 3359023) (lf 101717040857256) (lf 101717040857256)))) (node (node (node (lf 9597689991) (lf 1745101) (lf 3490127) (lf 9597689991)) (node (lf 14161207443) (lf 14027399313) (lf 131951865233436) (lf 14161207443)) (node (lf 2214830097) (lf 14497218720) (lf 2214830097) (lf 2214830097)) (node (lf 7583703057) (lf 16443408564) (lf 7583703057) (lf 7583703057))) (node (node (lf 13624270987) (lf 7047028745) (lf 3359079) (lf 13624270987)) (node (lf 100615985488019) (lf 12617996333166656897094) (lf 136351656640566) (lf 100615985488019)) (node (lf 127005338443943) (lf 62129454243913) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416622771) (lf 3187075) (lf 12416622771) (lf 12416622771))) (node (node (lf 43432789794823) (lf 7315497035) (lf 3375481) (lf 43432789794823)) (node (lf 2080612379) (lf 8120901705) (lf 2080612379) (lf 2080612379)) (node (lf 15637815465) (lf 15906463915) (lf 15637815465) (lf 15637815465)) (node (lf 3825655861) (lf 3522845) (lf 3825655861) (lf 3825655861))) (node (node (lf 1187857) (lf 114363102478534) (lf 3473791) (lf 1187857)) (node (lf 1302559) (lf 14832803997) (lf 1302559) (lf 1302559)) (node (lf 11142112670088899674126) (lf 1657386792527724592) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 499757) (lf 3359031) (lf 499757) (lf 499757)))) (node (node (node (lf 11208417415) (lf 56630151012359) (lf 3490135) (lf 11208417415)) (node (lf 1946329107) (lf 712787) (lf 113260301500446) (lf 1946329107)) (node (lf 10805829789) (lf 1884387) (lf 10805829789) (lf 10805829789)) (node (lf 132503030849705) (lf 1693419987324829752) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7453250302387237781643) (lf 14564335817) (lf 3309933) (lf 7453250302387237781643)) (node (lf 118208171532423) (lf 119311441748119) (lf 1966192) (lf 118208171532423)) (node (lf 127005875298439) (lf 13282160193960348811304) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443154581) (lf 3326211) (lf 16443154581) (lf 16443154581))) (node (node (lf 87420906365063) (lf 14832771277) (lf 3187075) (lf 87420906365063)) (node (lf 2080595979) (lf 16711885015) (lf 2080595979) (lf 2080595979)) (node (lf 11745468587) (lf 1663147) (lf 11745468587) (lf 11745468587)) (node (lf 8120639543) (lf 3490079) (lf 8120639543) (lf 8120639543))) (node (node (lf 114910844690577) (lf 1712209) (lf 86871082516496) (lf 114910844690577)) (node (lf 86441664369572614550765582) (lf 778319) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 97318524477583) (lf 132506990739632) (lf 97318524477583) (lf 97318524477583)) (node (lf 516127) (lf 3408193) (lf 516127) (lf 516127))))))
set_option maxRecDepth 65536 in
private def p2394477 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12060cb818f0901 0x9e2268c23f0431 0x10da269c27d0472 0x11c41ec443788e2) (w 0xff226ac3fd07b3 0xf2420344d788e2 0x8341e38404880f 0x116c22c44d987be)) (q (w 0x83226ec40109b7 0x11c41f744df832e 0xf2c23783b287df 0x1386238846e8797) (w 0x10e2271c43708ad 0x138422b4439878a 0x54e0a9835089c3 0x1342272c01904f5))) (q (q (w 0x13a613d84e784b2 0xde423784710885 0xf241f044eb8766 0x13b6099817487c3) (w 0xf1c277c4790765 0x7ec25744f187be 0x13a6274827c89e7 0x42a27ac1fd0951)) (q (w 0x30408644f78242 0xe0c130837e89f3 0x8c4142821889f7 0xd0c1bf44fd8472) (w 0x139e15384e689ff 0x422280c28b062d 0x111c20a450380e6 0x141614a8316882b)))) (q (q (q (w 0xffa20bc42f082d 0x108a283c46508ce 0x1426231842388e2 0x142e07080e30011) (w 0xfa410883c10819 0x143e11582768a1b 0xfc223ac4750765 0x100c0bc8511878a)) (q (w 0x145614182188a27 0xe721fbc47107ed 0xfdc1fe451789ba 0x116c20e43f78392) (w 0x10621edc3db083b 0x146622b841988e2 0xecc1f8844708ed 0xf241f943f182f2))) (q (q (w 0xfce09e81d28793 0xf7a223c46708c9 0x1a408443c7878e 0x49c1e083e88a37) (w 0xfa603381088783 0x82a28ec0730219 0x11c4208451f8a26 0x109623384248823)) (q (w 0x148e17685218836 0xc521eec41507b9 0x1cc141827904b6 0xc0417e84a08a4b) (w 0x14a609e832e8a4f 0x11ba295c13d0311 0x11be1d9820b09ae 0x129a247c1f9091d))))) (q (q (q (q (w 0x136407f44d78602 0xa8416344d983fe 0xdfc120834e8a5b 0x10bc23c452f8702) (w 0x3fa1efc3df08f3 0x90c1c1453189e2 0xf142224533847e 0x14de13083708a6b)) (q (w 0x83229cc18d0419 0x144e1d8818d0a26 0x1132228c45b08a1 0x141c104444d88e2) (w 0x4cc289445b875a 0x141e28383ac88e3 0x11a2289c457073d 0xf0e22c83ad0786))) (q (q (w 0xf8c22cc45f0769 0x120a29dc1270002 0x14f625c849d00c6 0x113a29fc38f094d) (w 0xed4000444f88ce 0x8e411943b5876e 0x1506010827a876f 0xede13e83b704f1)) (q (w 0xeb22a1c2890431 0x7741064545871e 0x144e19a85128a8f 0x100a2a4c335073d) (w 0x4221e2c445078a 0x612222c039006a 0xa2413d454b829e 0x153e14583108a9b)))) (q (q (q (w 0x137a122c2450105 0x63424444df8762 0x5cc0c784898956 0x122624084888957) (w 0xb1c11182d90431 0x8ec11845518596 0x155616582c70aa7 0x155e16e82230591)) (q (w 0xaa418882710591 0x155c2a88219054e 0x5040a881ce84e3 0x156e115827c8ab3) (w 0x9e22aec2ad0431 0x4b40d2455f80e6 0x139e27382c88ac3 0xdf41c08157069d))) (q (q (w 0xb6416e821882af 0x159611682ca8ac7 0x8622b3c11f0629 0x4a40f8456985ca) (w 0x15b62b182c88ad7 0xe5a2b7c2a90431 0x15c61d083a70376 0xe3c2b9c2d30739)) (q (w 0x75419983a68aeb 0xe940ac834c8aef 0x5840c445798742 0x145614385148af7) (w 0x74a2bec07304f9 0x41c04c85598ab2 0x1164205457f816e 0x1322205c2110002)))))) (q (q (q (q (q (w 0xa5410c445985fe 0x160602d8108852b 0x130a258c2ff0961 0xe8a261c2ff05fa) (w 0x143409345838666 0xc5411f83128a1b 0x161e17e84ba8b0b 0x162602d81210211)) (q (w 0x8ba065c0970195 0xca418f458b8476 0x16360d581ce8653 0x13861d984e10739) (w 0x1094239458f871e 0x92c126840a8b23 0x102e16f82c68497 0x8222c9c1f90411))) (q (q (w 0x48c14d45178a2e 0x85c10a83110626 0x15a617185688b2b 0xa214ac2910529) (w 0xa60418081002e 0x622040c22b0595 0xcc13c40838a96 0xf7c07e454b8076)) (q (w 0xf6c07f43df8766 0x13c407d45978572 0xecc23c841e89e3 0x166623983b288f3) (w 0xecc232846708e5 0x842239c3ab08cb 0x10bc20f4211881a 0xfe620483f8881b)))) (q (q (q (w 0x71e1d981c708f6 0x107e1628021058d 0x166e13c801d04ed 0xeca2cec02104f9) (w 0x43c18a447788ee 0x107c11882c48b3f 0x9dc2cd8232883f 0x16860f683a68b37)) (q (w 0xc422d1c2df0af1 0x7c0a045a585be 0x15e22d3c1cd039e 0x2d407d45a98556) (w 0x99413083108b57 0x16b60aa81d084c3 0xcb22d7c097039d 0x8c11745b18272))) (q (q (w 0xcc22d9c32b065a 0xe820a9c32b02a6 0x93c2cd45b58686 0x16de16f841e8b37) (w 0x107a214c42f0851 0x164417645b985b2 0xab418b45918766 0x8ac16245bb862a)) (q (w 0x16fe1a1837c8b7b 0x16aa2bdc0670af5 0xbdc2ca42038406 0xef61de80008b2b) (w 0x21dfc3bf0001 0xeec00043b98772 0xeee1f181268003 0x49a1f1c3e5024d))))) (q (q (q (q (w 0x11ec1d9412787ce 0xf4e23383d28767 0xf3a1eac42f07a9 0x10241e843cf8812) (w 0xf5e20483d687a3 0xfaa1f2c45f0861 0x11841dc43e788be 0xf8e23083e28773)) (q (w 0xef2000c4410001 0xfec1df43bd885a 0x80e1828202877f 0xc1619d833d0a19) (w 0xcee00280970ab1 0xae219ec3cb07f9 0xdda1f5c39d0a32 0x7dc1e043fb832e))) (q (q (w 0x2f405b80088813 0x10be19e820c885b 0x3cc04781bd0145 0xc52047c10701e2) (w 0x3c617c82930246 0x6f610684dd073d 0xe041be818b0666 0xccc098832e8863)) (q (w 0x117e00280e48883 0x136026821f04dd 0x9e210fc0af07d5 0x29416443eb84a2) (w 0x119e00d800888c3 0xe7210fc1df043d 0x1441ef43c38786 0xf8c21d833e87bf)))) (q (q (q (w 0x164c17a8506867f 0x10ee02f810a87c7 0x16ca23dc0bd0215 0xf141bc44dd8686) (w 0xbd417643c5841a 0x27419d450781ae 0x3cc04880a28677 0x7416540a381ea)) (q (w 0xb1404b82a281e7 0xc6c1c4450d8592 0x86c1644519834e 0xf061e0843c8b57) (w 0x10f6198823d0659 0x73a2e0c3fd0419 0xa5418a45c38132 0x171e10e82b68b8b))) (q (q (w 0x17262e282d90625 0x172e10a82390a19 0x8a610a82290a19 0x6b22e6c0bf0591) (w 0x173e0e981d1036e 0x86209fc0bd027e 0xb6c10c45d18692 0x8ec2d942db85c2)) (q (w 0xacc2b845b38656 0x17561a185b50ba7 0x1346156825f09a1 0x175e10a83490ae1) (w 0x15c22ecc36b06f9 0xe1a2edc2150482 0x13622eec47508a2 0x5b40d145df80a2))))))) (q (q (q (q (q (q (w 0xd3409583968347 0x171e14f85c68bc3 0x171a2ecc2950bb1 0xc062447988f2) (w 0xe561ca83a48bc7 0x139611684e50591 0x14322f2c2ab0431 0x15722f3c2150446)) (q (w 0x12413c455d84b6 0x143c12e837c8bd3 0x9da2f5c2850686 0xa142a14277849e) (w 0x166e109859a8a87 0x6a22b7c25b0add 0xa9c15141a987ea 0xb2404b85bc87eb))) (q (q (w 0x24c04045ed8456 0x90c0a945ef8136 0xa7c15c432b8656 0xade14f82b68be3) (w 0x165a2f9c38f0a2d 0x41a2cbc0ab053e 0xf2c28945f5816e 0xbac29082bc8a27)) (q (w 0x17de15982188a43 0x17e610c826506f9 0xe5a2fdc2830ad1 0x25c00445fd855e) (w 0x8b416445ff803e 0x180e0f484b68c03 0x78e0f181f50411 0x7d410481b30759)))) (q (q (q (w 0x37406f83bc8367 0xbe417b82188c0b 0x612304c3110c0f 0x1ac13e460b8336) (w 0x20c0a181888c1b 0xadc14f85228287 0x183e01181888a47 0x184617185d90ad1)) (q (w 0x9ea309c11f0211 0xa3418a461580e6 0x63c19a81bc8c2f 0xe7c2718324837b) (w 0x55a1cfc1e9066a 0xc0407e44e384ca 0x174e2e983a081fb 0x17862b885e10af1))) (q (q (w 0x4a6094819b0a5d 0x8321bdc37b0309 0xfd416443f787ee 0x186611685650a5f) (w 0x9ea30dc0950011 0x8b42b2857d09ce 0x15960b2853a89cf 0x139a2bec13d03a1)) (q (w 0xfda273c073017e 0x97413c461d83b6 0x11ea12ec4fd02ae 0x2e408344fd80de) (w 0x188611583308c3f 0x4ac0a881ad039d 0xd82311c5cf0282 0x4cc25e4625863e))))) (q (q (q (q (w 0x90c11e82c88c4f 0xb1c00e85528c53 0x6c2e745538596 0xb342d5462b8c46) (w 0x18b6216810c8b57 0x7440e680bd0c35 0x89e113854c8c5f 0x153618b82f70a29)) (q (w 0xc52318c42d0a4d 0xeda319c3130bf6 0x8ca31ac00304a2 0x8ec1194637847a) (w 0x18ee07181088c73 0x10602080430a75 0x10e06c809f01d5 0x11fa06cc34906f9))) (q (q (w 0x121231ec05300b2 0x18f631e849f009e 0x14c231fc28106f1 0x4cc1f8464180b2) (w 0x190e096816287e3 0xc4418b80ef05f5 0x1916036810a81df 0x6140c1803308cd)) (q (w 0x191e15482a288cf 0x192600d80730281 0x60a117c43d045d 0x74a325c15502a2) (w 0x57c0c4464d8132 0x194616f81f08c9f 0x12fc2a882d904b9 0x4bc0f584c1073e)))) (q (q (q (w 0xb340a88131097a 0x74c09e82310436 0xb2c163823b0132 0x194212ec0c10136) (w 0x74c0a8825d025a 0x2404d82c70132 0x1d212ec4f50182 0x194e2a9839f827a)) (q (w 0x13d2324c0810c91 0x9743248553027a 0x26404d81d302a2 0xa8a12ec0c10012) (w 0x1c1648231042a 0x30427a813d0aaa 0x1c2aa83f504ba 0x13d409e80c104ba))) (q (q (w 0x7c42d485148c93 0xa2c16381a5025a 0x134c233807f061e 0x13d409e86490a96) (w 0x42c01d8039000e 0x544060825d0066 0x1fc0c484f480ff 0x1fe12e80330072)) (q (w 0xb2411886290ae1 0x54415081f10ca2 0x1cc2a9809d03a6 0x13e406080670012) (w 0x18a41a7425d80fe 0x134e14a8382869f 0x1ec02680250081 0x110c1e7841100f2)))))) (q (q (q (q (q (w 0x65c19a83790896 0xd3c26984bf0502 0x9740d781eb0982 0x41c08780490762) (w 0x18424184b9010a 0x54415084bd0922 0x154c04e81d302fe 0x304033800900e6)) (q (w 0xe72012c07f09f2 0x104c03cc4db071e 0x12e41d8828104de 0x21626082cd0906) (w 0x7c40aa815909a5 0x21425f417f85b2 0xb2c10d82df02fe 0x74c0db809d058e))) (q (q (w 0x30402481d5027a 0x21627c806100e6 0x41c042811f0049 0x1fc27c80670012) (w 0x74a012c4f50182 0x13d40f8813b036e 0x13d4036818680ff 0x1fc042c15502a2)) (q (w 0x4ba03fc0c1004a 0x13d409d806d0c9e 0x94042807f03d6 0x1fe070861e804b) (w 0xbe418a826301e9 0x9601284f2810b 0x5fe05f806d0219 0x220d7c2a10431)))) (q (q (q (w 0x43202fc05b00be 0x85417d425d80ea 0xe762c2834f8426 0xf3e17982cd0625) (w 0x104e14982970431 0x7e00c801f030d 0x8c2269c2950621 0x152e151850d000a)) (q (w 0xcb2121c24306a1 0xb4c10f4347868e 0xa340328278843f 0x161616984c08aa7) (w 0x17d22d4c24106a1 0xd3230fc0b70c9a 0xa6a1bdc24106f6 0xc44324c215042e))) (q (q (w 0x732326c5d30ae2 0x8f420f464f8372 0x274004423d858a 0x5fc16381cf00ce) (w 0x60a0bfc0c109f2 0x2540d64651806a 0x61a32ac1d1039a 0xa6431e46518ca2)) (q (w 0xdec13d463d8516 0x158c18b437b8c6e 0x195e04d86468c6f 0x17c206cc28901b1) (w 0x57c305428985fa 0x141e18085068be3 0x171a2e5c23f0b95 0x1409f45c785fe))))) (q (q (q (q (w 0x11e617f8478827f 0x165a290c2fd0a41 0x7ec30e45978602 0x6f60fe81bc8c17) (w 0x33230ec01b0ca5 0xada064c0c9000a 0xb842f340cd85fa 0x148e17e8522856f)) (q (w 0x3ca1bdc08306f5 0x4ec2e740f38032 0x19660fc845a8ca7 0xc9222fc00308bd) (w 0x2dc2c6465b843a 0x19761af81848b1b 0x6b60d680050281 0x74232fc2310591))) (q (q (w 0x3842fa46618032 0xcb421e83508cc7 0xd462c6812e865b 0x10f605b85c30be9) (w 0xc422c6c0670c75 0x85410b82a90536 0xd061e083408537 0x89a1e0c3430745)) (q (w 0x4ec004422780de 0x18427b46658c5e 0x199e0d581cc89ef 0x19a61d181b9039d) (w 0x170a117c22f0661 0x2dc08645c3816e 0x19b601281ce8cd7 0x31a337c2f90ac5)))) (q (q (q (w 0x4f419646718042 0x19ce1558396865b 0x178233ac38f096d 0xcd41cd46778566) (w 0x27c05080408cf3 0x31a020c0ed01d6 0xcc004409f85be 0x19ee16982888143)) (q (w 0xe9a00dc01b0cc1 0x11fa120c241047e 0x2ec0e741918322 0xd401e8278839f) (w 0xf62328544806b 0xe9a232c28b0705 0x15f22fec3a30bfa 0x7b409746618182))) (q (q (w 0xec41fb467d83d6 0x19fe31384ae87ef 0x127e17f8301093d 0x12ea06bc0d70921) (w 0x1332340c49d0156 0x82a341c4b70266 0x9a41b84685831e 0x63402784d884d3)) (q (w 0x1a1e0ff849c86e3 0x18ba217c1dd085d 0x4b42b546898ca2 0xda621f83688ad7) (w 0x5720fac1f50811 0x10260ba81790056 0x10fe1cd83a906e9 0x42233ec15f0cf9)))))))) (q (q (q (q (q (q (q (w 0x38c2c0468b80c2 0x4de09b83468d1b 0xc5c18982f70825 0x1a3e0cb863e868f) (w 0xc72059c0b30769 0xb8c18943b5886a 0xac407a44358b8a 0x14cc132821881eb)) (q (w 0x2c405942b18702 0x2ce2b483168163 0x1a4617b82f90a2a 0xc5418b82f90ad1) (w 0xf961f2831c8d27 0x1a5609082990629 0x1742158c2ad0561 0xdbe1c0838306de))) (q (q (w 0x734328801f0c35 0x16c20e6c13d0afa 0xcd4275415982b2 0xa34091869289d7) (w 0x174609a86548b63 0x1a4a30dc5690625 0x151a328c2f7052a 0x1c40c44547831a)) (q (w 0x6660cc81848d2f 0x49a301c1db0c05 0x16407f469983ca 0x4d40c340ab8156) (w 0x63c237419d833a 0x88620782208d37 0xe9a207c1f9092d 0x4e432a449783aa)))) (q (q (q (w 0x1a7e1a183a68d3b 0x39e001800501cd 0x147a350c18f085d 0x5b4097451f83fa) (w 0x6460c884a48d47 0x1a9625c80590939 0x1552353c04f0905 0x8e0e882cb0046)) (q (w 0x72e0e582c30661 0x54a0e8c6a701fd 0x54e115832b0452 0x1432114c12b0d39) (w 0xcae11585bd0556 0x162a198c22b0591 0x1952010c0210582 0x146a0d6c5a7035a))) (q (q (w 0x11140b142c181c6 0x146e05e843a888b 0x17e02f80c10215 0xcc03a85ef0011) (w 0x1d606081070216 0x19b20b8c17104d1 0x47434642698182 0x17be0f586688b17)) (q (w 0xa6a29cc1fd0a71 0xc0c055429b854e 0xc0e0fe85468157 0xdc21f8c20107e1) (w 0x8043504371822a 0x7ee0fd842e8a8f 0xf7a217c3070c81 0x45c0204307860e))))) (q (q (q (q (w 0x45e11f85da8083 0x10ba055c2050155 0x1a4004423f840a 0x3cc00e852e87bf) (w 0x10f400d8008803b 0x304083810b0066 0xc5c2dd82e68037 0xb9e2c284ba81e7)) (q (w 0xc4a217c2f50921 0xa207ac2f701ea 0x6a2014c317048a 0xb4c26540018002) (w 0x91603586348353 0x9e217bc21b08c1 0x17420bec62502fa 0x9400d443d8256))) (q (q (w 0x11860f481bc8037 0x14da08ec11d0be9 0x614312827902de 0x132e0b0825100d6) (w 0x14be0e9809d0b9d 0x8c202ec05d07d5 0x2dc28e42318472 0x14de2c580088473)) (q (w 0xcf60fe833d0a71 0xa8c10a82a70cbd 0xdb409445d18aaa 0x16be04e85ae8253) (w 0x172129c27304a5 0x47c072405d851e 0x42a147c10b04e7 0x39407385db823e)))) (q (q (q (w 0x17ca073c0050006 0x123c2f9464183f2 0x1bc073862c891f 0xc31885270986) (w 0x30c07384f88c63 0xbfc26240e78c62 0x18660028618898b 0x131a00ec0050039)) (q (w 0x39c24f44c785fe 0x18c40618619003a 0x39e18084a4803b 0x127224dc3010935) (w 0x7a41e246198602 0x18240924631866a 0x18c61d886308cbf 0x1542334c4df0905))) (q (q (w 0x179a0d7c557035e 0x61424445e785ba 0xc040c8466d8316 0x14bc0c086248603) (w 0x86405d833b04c2 0x15bc15482a304f2 0x18d603486348303 0x12f425f84610951)) (q (w 0x43c16382cd0982 0x30411c85f50676 0x9e211cc6190b0e 0x694187818506be) (w 0x13dc09a856b0216 0xb1c2ac81d300e6 0x8e404d80990b86 0x161c060801d0012)))))) (q (q (q (q (q (w 0xaac2f041358c32 0x4d416f82c70af2 0x161c2f386190182 0x6940b78624826b) (w 0x188c090808308ce 0x13e4085803b0072 0x30409a800700d2 0xee30c801d0b0e)) (q (w 0xcd419285ab0a91 0x100426d83fd086e 0x193431485e08107 0x20c334413585be) (w 0x4c4087813508b2 0x74c27b81d50bea 0x27419d85af0136 0x3042aa85d10542))) (q (q (w 0xec26184c5098e 0x55a01dc01d0c32 0xb74041c56306d6 0x149c01d828b05be) (w 0x2402e8124826b 0x18240c082c70176 0x4d4280854f0bce 0xec145801d0a4e)) (q (w 0xa2c16f8082824b 0x161c09280c10aae 0xcec1ef40838076 0xb1c2b7855f04f2) (w 0x3042ab80830a9e 0x7414581250b0e 0xbfc25c403b8076 0xfaa01dc03b0107)))) (q (q (q (w 0x17b4004412580d2 0x4d413b8562826b 0x143c115827b006e 0x5be2c3803b003a) (w 0x10020c0c2ff0909 0x7a40c084df00f2 0xc54166810f0242 0x116424f84c70622)) (q (w 0x1e60b785870b4a 0x13e40c0c39f03a5 0x1c04e8180830b 0x195c15482a309f2) (w 0x74090830b058e 0x5bc24f80c10076 0x11120c0c0790b0e 0x1874014836102da))) (q (q (w 0x187c09c813d0652 0x99413382cb0012 0x158c32b80330aba 0xc5c083810b05ba) (w 0x127c060801d0302 0x1e401d858702de 0x42c04d80a08053 0xbfc2494079820e)) (q (w 0x11640f486410143 0x43c2d2816f0762 0x172418882cd023e 0x116a09cc0290b0e) (w 0x7e422c838f03d2 0x47c18580a10baa 0x5b617983b1021e 0x242ec83270c3d))))) (q (q (q (q (w 0x158c32b80330596 0xc5c2dd81070216 0x3040b7801d02da 0xec2c380290272) (w 0xa40b7849e8053 0xa4145849e8053 0x54c0e583a48273 0x11041bc416d8b7a)) (q (w 0x114c1e4853502f2 0x9fc01d83b108aa 0x7541e2416f8052 0x135c1d083a50666) (w 0xc040b78387071e 0x156c30680490936 0x43c0b6831b06b2 0x4d418982c9053a))) (q (q (w 0x39c2b185bd0656 0x9fc00e83b10456 0xa0c146803b0272 0x39e2938029093e) (w 0xec2f686470b79 0x127c29380290612 0x7a41f140e781ce 0x7e42da8459071e)) (q (w 0x47c16380a10556 0xa542e48563021e 0x30401483b10522 0x2209cc03b01ce) (w 0x1d4019813d0c3e 0xc3c20981070216 0x304014801d05b2 0x612019c03b01ce)))) (q (q (q (w 0xa8c003809b013a 0x4e418981210c92 0xcc1638029003a 0x1d601d80e70182) (w 0x76073801d00f1 0xb1c00e830d00e9 0x39c06080290066 0xa0c115856c803b)) (q (w 0xa401d80c1003a 0x564114401d81ce 0x7600e85868053 0xce0ee813307ed) (w 0x7425a86310965 0x1d612785628077 0x19a203cc36b0ac5 0x4d2073c45d080e))) (q (q (w 0x4e6272850f04a2 0x12b40fc86830a3d 0x55a0acc01d0932 0x5b612d82650a1e) (w 0x58a0b7c6770af1 0x96c1328361006a 0xacc1cb8219025a 0xacc2de8578806b)) (q (w 0x74257412d8552 0x606320849482c7 0xec41c7840f0a2d 0x61630c811f021e) (w 0x43c0c280e70a91 0x1902073c6190242 0x4642f941858762 0x2fc21d41a5881e))))))) (q (q (q (q (q (q (w 0xec403c84308397 0x39c0c04079859a 0x77c166818481cf 0x61622c801d0962) (w 0xc54087811f0142 0x4640c242398c32 0xec403c80e6830b 0x186408f810f059a)) (q (w 0xbe40c280a080f3 0xc44073c2390ac6 0x8e61c7845a830b 0x77418b810f0762) (w 0xbcc22c801d0962 0x182405081f9030a 0x11f2050c4c301ce 0x164a073c1190236))) (q (q (w 0x741d8810f0c06 0x12b408d8470830b 0x22132c48b099a 0x49427282c70172) (w 0xd5c0a142678c32 0x1cc30a855f045a 0xeaa165c619003a 0xc0c1ff8447071e)) (q (w 0xe3c32c847c85ff 0x19d41d543018762 0x14e41ff844705fe 0x55c1b182cb0952) (w 0x180c05083010272 0x186408f8121003a 0xc441798317021e 0x157c1af81428597)))) (q (q (q (w 0xbfe30c801d00e6 0x1240ad81770951 0x96c130827906c2 0xbfc18f83110762) (w 0xaa417d813909ca 0x8341fe83ef04ce 0xec427282ff0912 0x48408f810f0622)) (q (w 0xb2c09c8619062e 0x96e050801d0c06 0xbfc2b785e902b1 0x65c08784e504ce) (w 0xebc1b18157099e 0xbcc0c283ff088e 0x47c24c81f90622 0x48424580a10272))) (q (q (w 0x55e12d8619062e 0x60424784610349 0x5b407383b10922 0x7430180a10c0e) (w 0x56403c831482b3 0x157c2878563059a 0x1d430c827900c6 0x1e600e86030142)) (q (w 0x180c03c8265096d 0x1242af850f003a 0x186403a827900c6 0x6ba03cc1570142) (w 0x161a050c6190172 0x47c1a7407980f2 0xb7430c8311062e 0x155a0abc0790986))))) (q (q (q (q (w 0x88c18b827b020a 0x1e430c815705ba 0xfda03cc2fd0976 0x7425b84ad0d06) (w 0x5660fc823882af 0x18640b6c22d0b99 0x6161a185b28303 0x9840f7864306c1)) (q (w 0xaa401a82fb074a 0x49413382ff0ade 0x47c2ea834b063e 0x20c15b85d30302) (w 0xc2c03c801d0c32 0xd409c816e806b 0x1e41858083056e 0x161a01ac2fd0976))) (q (q (w 0xd603c80350b4a 0xd418b82df0b0d 0xb7c096403580f2 0x39c313860a80f3) (w 0x4b401d8156825b 0x12a4255860301ce 0x9d408480e50996 0x16f42a882c5014a)) (q (w 0x145430380a10552 0xa2c141827f0c32 0xbf425d8287051a 0xc241868083003a) (w 0xddc25f412d806a 0xd8c10684030a6a 0x156c0a186250912 0x394081803904a2)))) (q (q (q (w 0xa34145827f0762 0x7417e84bb006a 0xe630c811f021e 0x4d41ac80690ab5) (w 0xd4145861902a6 0xcc25e41038302 0x122405281570076 0x1a4265810d0952)) (q (w 0x20c146828b04fe 0x1864301810f006a 0x20c01c8009003a 0x40c050801d0c06) (w 0x20c141830f0302 0xce17e84bb006a 0x4b401985630625 0x12ec01a80830506))) (q (q (w 0x1bc086403385fa 0x7433f81748073 0x43c10683fd07de 0x5c4312401d8762) (w 0x76c0b1403b807e 0x40401d815b003a 0x12a424482ab0aa2 0x9442ad84cb0b46)) (q (w 0x1e4319800900d2 0xb7c0c080a10a2a 0x186417e84bb0066 0xa1c146828b0506) (w 0x124200ec0350106 0x741e540338232 0x2a40ed85de806b 0x43c0918483032e)))))) (q (q (q (q (q (w 0x97c271403b803a 0x1a61a585a0807f 0x81a037c3350d1d 0x4642464079831e) (w 0xaa42dc40838226 0x4060fe86848143 0x7ea081c01d08e9 0x742c8410d803a)) (q (w 0x4d61a5837c825b 0x28620f80a10a95 0x3fa07dc01d01f5 0x7417740ff803a) (w 0x55e00e82ec82a7 0xaea0adc01d05d5 0x7415e4163803a 0x5d600e82b882e3))) (q (q (w 0x9b20c0c01d05e1 0x7413741a5803a 0x7ee00e853083df 0x163a111c01d09b1) (w 0x740e3422d803a 0x8e600e84e0838f 0x166212dc01d0765 0x74277425f803a)) (q (w 0x99600e847684c3 0x13c210fc01d043d 0x740264267803a 0x9b600e85dc809b) (w 0xf2137c01d08e5 0x74237403d803a 0xae600e83f084eb 0x151a15dc01d06e1)))) (q (q (q (w 0x7434d42bd803a 0xb7600e85128597 0xcf20e8c01d03a1 0x7427542eb803a) (w 0x58e2068162803b 0x3ea176c3db02e1 0x14407f42ef81ae 0xbde17b81ee85e3)) (q (w 0x16d434f81bb0ce5 0x62c0e684a885fb 0x82c080820903aa 0xbfe15883168203) (w 0x14b20d5c1ab039d 0x30c30041cf8176 0xe941a485e48603 0x1640f74303874e))) (q (q (w 0xc2e314834c8613 0xc960f5864f0781 0x31e0018007018d 0x1592193c1e10d31) (w 0x2240178015028a 0x3fc07e817902ee 0x560d883e10792 0xd02017c36d09fd)) (q (w 0x541054089829a 0x3ea00ac407041a 0x21e05380d1010e 0x54a053c3e104b5) (w 0x101c12d414581b6 0x5de0fe82ca829b 0x56a129c25904a5 0x4b212cc41b084a))))) (q (q (q (q (w 0xa7c0c0412d853e 0xd0c30885b48597 0xcae0bc84a88653 0x166a19dc5f1025d) (w 0x3642a182190b7e 0x2ae08980aa867b 0x1702056c0ad0495 0xa7c0b84341806a)) (q (w 0xd2e0a682088693 0xd5e00280bd0b9d 0xdc605481130c15 0xde61bc80350885) (w 0xd020ccc15f0331 0x1924047437d831e 0x52e0a5833e870f 0x3f211cc1df0471))) (q (q (w 0x79402040a7814e 0xcfe17a81f9041e 0x58e10e816304c1 0x340b381b50a75) (w 0x83404380d10292 0x9ba006c0ff01a6 0x8ec2ae4087871e 0x282068c27904f6)) (q (w 0x9a069c5a505be 0x9ec0a8807d002e 0xc5c1d38247065e 0x5e1728345044a) (w 0x97a006c00d0411 0xa7c12c40278d0e 0xdac19e407d819a 0x76c0548222819b)))) (q (q (q (w 0xde01b82528293 0x186a0a8c4d10561 0x59e30380f10246 0xe920dac21d0691) (w 0x7f4130409f813e 0x89615582a283fb 0xe9211dc2df0749 0x7ba112c3f5044a)) (q (w 0x8d404441ef8502 0x140c049810a8113 0x854077409380e6 0xfcc077c6390466) (w 0x39422f809904d2 0x494127842d0a3a 0x8562af861501d2 0x10b412281610a55))) (q (q (w 0x132a11ac0730182 0x22122c57b027a 0x147409f83f30132 0xeb42848180848f) (w 0xedc1c6829f0492 0x24413482b50976 0x39422f80990136 0xc3428a8245048e)) (q (w 0x147408580d5061e 0x8541458073046a 0x3a427a849d09e6 0x1272048c2f503f2) (w 0x26e27a84f3046a 0x26c085811f0921 0x13d424e80730122 0x26e2b483a68123))))))))) (q (q (q (q (q (q (q (q (w 0x1a1a048c0910971 0x134a048c09101ee 0x1762072c2190a66 0xa1c00b40e9842e) (w 0x476070811c802f 0x5220c0c20109d9 0x8140e841498226 0x806002857e83a3)) (q (w 0xb1a01fc213007d 0x7fc00a4205813a 0x7fe08c833e802b 0x189204ac0950409) (w 0x7a42604037806e 0x53e0a785ac840b 0x8562518679094d 0x916252819708fd))) (q (q (w 0x622123c1f90921 0x17dc188425386be 0x3a41948611002e 0xfca074c3430516) (w 0xc6c18f838b034e 0xab426885f8834f 0x4d61b5813484b3 0xebc0d981690775)) (q (w 0x51e1058209028e 0x59a0b4c1e9094d 0x16520d9c693052e 0x158c14684130532) (w 0x1752078c0f10c6e 0x87a0f4c34304b2 0x94343420b853e 0x87e18e826c804b)))) (q (q (q (w 0xc5a12fc28107f5 0x129a121c2430b52 0x85c066426f85a6 0xa5e3038566819b) (w 0x7e40ff81930081 0x2f401c404185ea 0x63402780148327 0x7e629f8214809f)) (q (w 0x1a4c34885fb0625 0x856244834083ff 0x5d2156c04f04b5 0x1432942b1881a) (w 0xb1e09181b2856b 0x99c1e380d703a2 0xd7c2ce41d183fa 0x1c409d8697056a))) (q (q (w 0x1a040e8849c80e3 0x9ac04880710952 0x43c0ff808280e3 0xc02038c07103a3) (w 0x9cc0c942e585be 0x14001807109fa 0x642a0407185ca 0x9ac048825a8327)) (q (w 0x4ae095856084e7 0x87a172c2df062d 0xef412584330722 0x4fc117421f849a) (w 0x94330422f827a 0xc360db86a28497 0x244135824b045d 0x60a117c68709ea))))) (q (q (q (q (w 0x15d40c584c10cfa 0x11342038457041e 0xcc14f81a708aa 0x10b40ea82470976) (w 0x15ec31786870af6 0x8bc27a813d0496 0x220c1c4f30d0e 0x42608483e900da)) (q (w 0x38c004806d08f5 0x4f408f861f0212 0x1a1c0c184f309ea 0x74c0a7830c8307) (w 0x6240c3814f8cca 0x2405e806d0276 0x69e34380e101c6 0x74e0d3862d0d0d))) (q (q (w 0x24117c11f0cc5 0x13cc34381d300da 0x1b4033861280db 0x1b634384f3034e) (w 0x56a0d3c1210d15 0x36c1de41d38852 0xd9c02081e1024e 0x10c026820f0672)) (q (w 0xa040cb863f04be 0x104429a81210906 0x118c235840707ae 0x43c343809108da) (w 0x8441c981268083 0x83a06dc3370672 0x1a3c2258407064e 0x2441de83bf01b6)))) (q (q (q (w 0x9340a240db832e 0x10a4021804d01b6 0x24414083d5082e 0x7542c18204809b) (w 0x1014224820f0c7e 0x4842418197009a 0xd9408786870122 0xeb41c683af06ce)) (q (w 0x12440c184bd0082 0x1060368247085e 0x53a026c0250475 0xd440b0842d02f6) (w 0xe04124819b06c2 0x15a4187807d06d6 0x1f621e83a5059a 0x66c1b680370701))) (q (q (w 0x7b4097833b02be 0x12ec10e807d03d6 0xc7c1c784c1009a 0x60c25e86870122) (w 0x12fc036842f09e6 0x8c201bc38d0082 0x5fc164838308be 0xb3419980250182)) (q (w 0xf0c1cd818b0976 0x1304102820f0ae6 0x13cc048826b0d0e 0x892026c247085e) (w 0x3041348023013a 0x8e048826b004a 0xb440b880ad02b5 0x8742e3829f059e)))))) (q (q (q (q (q (w 0x12f404880230976 0x136c021804d09e6 0x101c1eb84190846 0xeb4236846308d2) (w 0x43c02084bf006e 0x10bc24881830d0e 0x422011c06d048e 0x33c0b840258bea)) (q (w 0x109c1eb841d01d6 0xa7c29181570856 0x1244019802501aa 0x8740368247085e) (w 0x1a1c011801b0976 0x2440c184bd09e6 0x48c078401b89ea 0x9617f83148047))) (q (q (w 0xc5a01bc1df0391 0x6dc1f9404181a2 0x13614182768087 0x181a023c04701e9) (w 0x1f60a8806d8a0a 0xbc204ec28b0271 0x7ea056c05105ee 0xa2c13c40cf8d4e)) (q (w 0x29e02c80a681a3 0x36e08d811308fd 0x3ae14f838f04d9 0xa8a078c4810655) (w 0x7740ac40f58536 0x4e60ed834a8213 0xc03381610285 0xddc044837480cf)))) (q (q (q (w 0x98420682888113 0x53e20e8102828b 0xc4a0a8c123068d 0x70c1c441578a9a) (w 0x56e0c584fe82b3 0x1a7c2da81bb025d 0x81a0bdc19f0336 0x6142eb414d829a)) (q (w 0x30c15a417f89ba 0x24038826e8187 0x60c0a781748307 0x2941358091018e) (w 0x31e2508097053a 0x31c15f82c30a19 0x75404f8168829f 0x9ac0488340813f))) (q (q (w 0xa3406d8245013e 0xaac154854f0622 0x31c15f8301029e 0x44c0fd409f812e) (w 0x9ac048827d0092 0x2204fc09f014a 0xc0404f80c784a2 0xa9204fc097057e)) (q (w 0x19c204fc09f012e 0x27e04b809f0586 0x7425340c98192 0x27c062401d8322) (w 0x9f2062c0970032 0xd64310414f84a6 0x12fc00e84a282eb 0x168c189810f019e))))) (q (q (q (q (w 0xaac0a784a902ea 0xa3428a828b0ade 0x9ec13e827f050e 0x9ac04885ff018a) (w 0x32416182bf014a 0x7604b809f0bc6 0x2fc16180c704f9 0x740828097054a)) (q (w 0x145415382a90626 0xc5c082827a8123 0x64c06582bf0586 0xa92048c01d0122) (w 0x7404b80910182 0x84c30385c4803b 0x2bc01b4091842e 0x16f400e8330806f))) (q (q (w 0x25e2f582db003b 0x7204fc1150681 0x1342b140bf85be 0x7416c84e8809b) (w 0x1d428740c58456 0x15406f80fc80eb 0x3ec26a820880ab 0x27e0cb809e818f)) (q (w 0x1c002811d04b9 0x52003c0b701c2 0x10f202cc25b00b2 0x6c13040c983da) (w 0x33e00d825a8197 0xda206fc6670ca9 0x95c016816b077a 0x3b41d7808d0022)))) (q (q (q (w 0x111c07d850702a6 0xffc1ec842307a6 0xb600d82f507fa 0xd2046c1730ab1) (w 0x6c0e340358036 0x3b600d813881c3 0xde00d8133006d 0x101c1f083d10019)) (q (w 0xa242cb84210096 0x6c133400d8036 0x4e600d8178820b 0x3ea0a7c01b0419) (w 0x6c07f40fb8036 0x3f600d80fc81ff 0x8220a9c01b0391 0x6c0e2416b8036))) (q (q (w 0x5e600d81fa82eb 0x40a0c1c01b0459 0x6c13241038036 0x64600d8478830b) (w 0x17ca0cfc01b03c5 0x6c20441b78036 0xf600d803c8387 0xc1a0e2c01b04e9)) (q (w 0x6c16e41c78036 0x78600d82ee8393 0xbc2096c01b0259 0x6c08041e38036) (w 0x7b600d83408203 0x58a043c01b010d 0x6c1a541638036 0x81e00d823883f7))))))) (q (q (q (q (q (q (w 0xab20a3c01b028d 0x6c1be42098036 0x83e00d8214841b 0x87a108c01b06f1) (w 0x6c05342138036 0x3ae00d80ea814f 0x2b2078c01b01e1 0x6c03c40ad8036)) (q (w 0x42600d810880f3 0x5320a2c01b0289 0x6c02a414d8036 0x31e00d80c680ab) (w 0x16204fc01b013d 0xf6407e401b8036 0x856328843480b3 0x5da006c1110019))) (q (q (w 0x62c0e24111848e 0x2d41768202843f 0x89609e83248407 0xac2116c1d503f5) (w 0x81c07080cb070a 0xc52070c1df015e 0x10fc26040418082 0xd40a6844308ae)) (q (w 0x7dc0f383ba829b 0xff40cf81c503da 0x2ac24e41e7806a 0x1a040da40ab8972) (w 0xad2103c4b9097a 0x181409340198032 0x127407d81e503ee 0xf840e281ed0362)))) (q (q (q (w 0x61c0c5800b019e 0x6415a80bd014a 0x44c24e400b8276 0xad405e800b0033) (w 0x49e2be84a88017 0x2021c0430af9 0xf1c02a817900ae 0x14a425440018196)) (q (w 0x5600a80ce80af 0x23e16c866f011d 0x72209dc5cb0c0d 0x46c24141b183be) (w 0x72e08781cb0393 0x77e041802301b5 0x55435141cb8396 0xc4a0aac1870312))) (q (q (w 0x43c07385630276 0x62608786368277 0x240718045011d 0x43c17c807f0632) (w 0x11607381890396 0x43c03f81cb0011 0x23e2e4838680ff 0xc404782f90275)) (q (w 0x1fc07182c10c76 0xc60738045021e 0x1262022c10f062d 0x19bc1238119007a) (w 0x11416f859f05e6 0x1fe05c852c808b 0x158c0e584130012 0x11601880450526))))) (q (q (q (q (w 0xc4022858b0065 0x1161ee83088063 0x12a2018c03103bd 0x684254408f80ca) (w 0x6260ed81528277 0x12a200ac18f0029 0x2bc0b1419b8336 0xa6014832c82c7)) (q (w 0x15f20d0c3b90441 0x55609e804302aa 0x5520e5c24703f5 0x41407e80a50092) (w 0x12ea07ec0cb078e 0xb5c0a541058046 0x7b40c1839b03ee 0xd422b820503f6))) (q (q (w 0x101c0cf84c1071e 0xdcc19084c1019e 0x1d404e414b8226 0x91c06340758516) (w 0x3f4254409d81ae 0x52c25f40a7814e 0x8dc1748212818f 0x78c34781a5001e)) (q (w 0x1440cb828100f6 0x3e06e80350886 0x12a41c4831b0051 0x3740e0823f0002) (w 0x14641f94001814e 0x3e400a84a90052 0xe3c0cf8001014a 0x9c203844f014e)))) (q (q (q (w 0x12e426084bf019e 0x782000c14b01ee 0x120c054867b020a 0x32c04f83c7081a) (w 0x13042578603097e 0x1952000c14b0002 0x75409e81cd0256 0x120c104809f0952)) (q (w 0xd742954027897e 0x1ee2a9802900ca 0x12a4053c2050419 0x52c25f802700f6) (w 0x48c30b40278002 0x74115804c81f3 0x35c17980f8803b 0xa7c05a82030a42))) (q (q (w 0x314124821b0976 0xa34032855304f6 0xaf4254809f0906 0x31c26084af0c06) (w 0x60898001004e 0x12a2013c3bd07d9 0x37c00440298052 0x1a9400a404d827a)) (q (w 0x7ea00ac0f7097e 0x9540d24065840a 0x12e41b18051010e 0x11941bf848304fe) (w 0xccc18281510706 0x7dc0c582cd05aa 0x7b40c1839b048e 0x105c22b820503f6)))))) (q (q (q (q (q (w 0xff40cf838f0196 0x130400084bd006a 0x115c102839a80a3 0x12f425f8035066a) (w 0x402884c1071e 0xff4016805880a3 0xb6123849102d6 0x12f202cc1b50999)) (q (w 0x142043c4b9036a 0x6540a740518226 0x7ac0d540c583b2 0x6640ce812e818f) (w 0x7a417085d481bf 0x3e617085d681ef 0x12ec260858501c1 0x3f60d9848281c3))) (q (q (w 0x50a082c2d30991 0x21a089c27d0c1e 0x1302095c0cb081a 0x50e25e84bf0362) (w 0x24e04980670011 0x24e049845f0a05 0x21a0a1c2e70285 0x19bc0364087815e)) (q (w 0x334059406d8b92 0x584254414b8516 0x57e0af84a882a3 0x12a20b0c1870951) (w 0x184254413d827a 0x1ae03584a880c3 0x502039c0730951 0x15ec254414182e6)))) (q (q (q (w 0x61e0b986228307 0x18aa0cac4e70951 0x192c254419982e6 0x67e28e84a8833b) (w 0x12a200fc01f0951 0x14ac25441a58c2a 0x6c627b84a88357 0x12a20dac37b0951)) (q (w 0x5cc2d341cd8d12 0x6b60b981ac83bf 0x8020bec17d0951 0x132c25441e382e6) (w 0x7a632e84a883cb 0x12a2094c1290951 0x5cc0d14137826e 0x80619d84a88347))) (q (q (w 0x83a101c2350951 0x1634254420f82e6 0x69e0d384a88427 0x12a2078c17301e1) (w 0x19c254417b82f6 0x1e0b9800680cf 0x12a20b9c2250951 0x10c25442218c8a)) (q (w 0x89629284a88087 0x12a2005c00b0951 0x32425440df81be 0x5560aa84a88193) (w 0x12a2026c04d0951 0x1ec25441138226 0x30e06184a880f7 0x12ea049c0930951))))) (q (q (q (q (w 0xc4070422b8062 0x8c6028849c81c3 0x6c40d3801f0a15 0x65c123801f8906) (w 0x43411ac1fb0316 0x8c425f81dd046f 0x39403b80468473 0x47c048801f00fa)) (q (w 0x7ec0c581f3048e 0x8e409481dd021a 0x7e11881c100ce 0x1f434a4047857a) (w 0x62c123811f0906 0x19e175810d03f6 0x7c02384bf03ba 0x1cc020401f8462))) (q (q (w 0xfc17d40418516 0xfe14583150b76 0x11e00f80310285 0xc417381630971) (w 0x10608780410456 0x125434a813b00f9 0x10408d8119090e 0x8c400f8047021e)) (q (w 0x33c1fc80368083 0x12f400f822b0082 0x2bc0a9401f8982 0x7b40c581610262) (w 0x9a01bc0cf07f2 0x440b2815d0116 0x6040ba81530056 0x63c03c81330572)))) (q (q (q (w 0x65c03084828023 0x9e0ed81ed006e 0xae24181db013d 0xadc0b785a5051a) (w 0xaa01bc4bf05be 0x12ec05a81e10b62 0x12fc06583c7006e 0x45c0b7402b803e)) (q (w 0xde16f82e50626 0xec020c24701d9 0x12ec05a812a8077 0xac25c803b006e) (w 0xae00f84bf093a 0x178405c8217035d 0xb7c0b682b70012 0x9e01384ba808f))) (q (q (w 0x9c01b811f0081 0x9e015801f097e 0x1274041811501f9 0x9c00f802b821e) (w 0x24c2b48156806f 0x32c2068087044a 0x8ac087801f0382 0x7fa013c037004e)) (q (w 0x76c0084037823e 0xd41fe84bd097e 0x9c06783f90792 0x9e0d980328023) (w 0x94403581510225 0x93c0be838080c3 0x86203bc36b050a 0x3e416d800900fe)))))))) (q (q (q (q (q (q (q (w 0x35c0164079832a 0x86415983a503aa 0xdcc2eb849d0c12 0x2cc08785690a9e) (w 0x7c008828b00ee 0x64c22f8038805b 0x1f403c823280fb 0xb401b81a5069e)) (q (w 0x153c14581c100c2 0x4400f80770ad2 0xa7c0e980ca805b 0xfe4054818880c3) (w 0x12f424e8133019e 0xc40a5402d805a 0xdc0204079821e 0x4403c802d0083))) (q (q (w 0x47c123402d803e 0x754056816b093a 0xa4414c83030906 0x34c2db843504fe) (w 0x12e416f80f90142 0x1e404384ba80f3 0xd41fe802d0022 0x103420b80cf07c2)) (q (w 0x21a008c01f0196 0x1034008822b005a 0x65c0f640118196 0x44000849c803f) (w 0x180c11b84be805b 0x38401681c10982 0x12ec1c7820a80fb 0xb403e811f00da)))) (q (q (q (w 0x10bc084402d8982 0x1b6260802d0922 0xb6036802d0065 0xb426082bd097d) (w 0x19c24e406d81c2 0x40e084c10c06 0x384036802d0022 0x70c1d481588003)) (q (w 0xf2422883e70112 0x33c08183bb0886 0x5dc0eb81d9006a 0xc8425f820d031e) (w 0xb600083990022 0x3ec0b880dd0341 0x12c1fe83d90832 0xb440a4814f0026))) (q (q (w 0x120c0cb800d06e2 0x2d40ed809d02ce 0xa7c00b826b0642 0x4400080bf0976) (w 0x34020849c801b 0xca006c001097e 0x34009c02b006e 0x400880e90002)) (q (w 0x3e00781c6801b 0x10bc0f080b1028d 0x3c24181b3048e 0x118c1f0841700aa) (w 0x32c01d83fd079a 0x12e424e8035019e 0x40088321097e 0x8d40f6400f801a))))) (q (q (q (q (w 0x3e25f800f03b6 0x7dc0fa83b50059 0xff4062800f02ee 0x4419084bf006a) (w 0x4bc1a98136801f 0x5e0bd802f09fe 0x120c00b818d0035 0xa6400684b9093a)) (q (w 0x1a7c0dd85d30622 0x419483430c22 0x72a006c011001e 0x10d40ea800d023e) (w 0xd0c30885d30d3e 0x360008011001e 0xcc08781b30391 0x8c2000c00d0002))) (q (q (w 0x47c10a400d83a2 0x460cd836e801f 0x5e14c813b0049 0x55200dc001095d) (w 0x19b40f640258406 0x37c09781d502be 0x2405d85ef0bfa 0x79415b834d00e2)) (q (w 0x1a8c0f5804c8057 0x3240d5816102a2 0x14bc040402d827a 0x65c11180a50d02) (w 0x75425f849d0906 0x124047806b009a 0x80c085402d805a 0x12940b481f88077)))) (q (q (q (w 0x106028803508ae 0x62c0da849703d9 0x93c0f4835f0ad2 0x324005802b076e) (w 0x73c2f0402b8036 0x102025c2df056e 0x12c340402b8056 0x12424e800902f2)) (q (w 0x2c02081e50056 0x81400f402b8036 0x6c400fc4bf0906 0x6c01582030083) (w 0xedc10f81e88097 0x12c0f28247008e 0x80c03985db0016 0xea015c02b0036))) (q (q (w 0x12bc00c803b80e6 0x66000802b021e 0x4f4005802d0461 0x92015c0190036) (w 0x64015802580e6 0x1ec06d402b8036 0x12bc087803b03a2 0x6600c80010056)) (q (w 0x3e416d83950431 0xb6c0e782188057 0xabc10c402d81f2 0x6d406c83a3074e) (w 0xac1db835f06aa 0x1dc038820103d6 0x2cc2eb865e8057 0xac047828b0ad2)))))) (q (q (q (q (q (w 0x6411880770192 0x9c4077402b8036 0x2c06881a5049e 0x64101819f0516) (w 0x2e01580730036 0x2c00d80250461 0x4bc0cd802e804b 0x94015c1730192)) (q (w 0x2e00d800b0032 0x13e40468099030d 0x35433540198182 0xedc12480090596) (w 0x10a400c84bb0c6a 0x2c00d82310196 0x2f41478038804b 0x8c40128003000a))) (q (q (w 0x81410740038036 0x2c118800300c6 0x78c27e80088007 0x43c01882310c6a) (w 0xe005801b0006 0x182002c50b0065 0x176c12484bb085e 0x9600580d10032)) (q (w 0x9429e820505d5 0xa2c0928009016e 0xc028800b04d6 0x117a012c2310036) (w 0xe4113828b052e 0x8c4012801b017a 0x198c01f40258006 0x12bc08780030012)))) (q (q (q (w 0xc411886350002 0x43c11884fd004a 0xe0008025095e 0x63c07583e503cd) (w 0x2c00e84bb097e 0x6da00ec0030642 0x8bc12382e7040a 0xa2c03a81250012)) (q (w 0x6c118813f003a 0x91c03240038006 0xe00184c0803b 0x13f433182c10011) (w 0x91c217803c804b 0x12bc118810f004a 0xe26080010006 0x71424185b1048d))) (q (q (w 0x12740c78273009e 0x340058003097e 0x2ec04a808c801b 0x782012c2df00e2) (w 0x940a586810246 0xf84241805d0012 0x3403882730412 0x3a400580030036)) (q (w 0x74424e800d0006 0x68c312400d8006 0xdac14281350702 0x61c031802d049e) (w 0x2c04b80c10032 0x66001800d00e2 0xc25f80370221 0x18ba012c00b001a))))) (q (q (q (q (w 0x15a40348141045a 0x49400c8247019a 0x1c4007828b0016 0x94001801b001a) (w 0x4c012800301d2 0x4f42e840038006 0xc06180c10b9e 0x6c06080408017)) (q (w 0x1bc241400d8462 0xc26084b9097a 0x61429a81b10027 0x9608282888033) (w 0x87402c81a90511 0x640528349004a 0x32c206800d0976 0x3625f82310006))) (q (q (w 0xc2c2e882a10ae1 0x30c16f80c90816 0x66001800d0036 0x15c2016c1e10939) (w 0x8c2ca80f5047a 0x2ec00182df005a 0x33c1f08019014a 0x12ea00cc00d0036)) (q (w 0xc065840d040e 0x12ea00cc0190047 0x6c405280c10256 0x15c2016c0030032) (w 0x2c06081cf0616 0x7b2017c0c905be 0x65c34782cd0aee 0xc25c84830322)))) (q (q (q (w 0xbc25d80350886 0x64006801b005a 0x882006c4bf097a 0x8bc1098009017a) (w 0x1272016c11f0033 0x3400ac003002a 0x81417381bc805f 0x17c25f84c1097a)) (q (w 0x6c017812103c6 0x14d4009402f801a 0xbc00f4013830a 0xbe1638110803f) (w 0x7e00f800d097e 0x14c0f783230271 0x12e425e84830d1e 0x6fc1d140378006))) (q (q (w 0xccc04282630146 0x90410882190c0e 0x47c349827f0c92 0x12ac29a80368073) (w 0x7c0c28511082a 0x672006c4bf001a 0x10b402181f106b6 0xd5c0148183009a)) (q (w 0x8c400d800d027a 0xa61638246803f 0x15c1d38021024d 0x18fc0f6833303aa) (w 0xc25c8483032e 0x40401481850a6a 0x6c00f803507fa 0x29c006c4bf001a))))))) (q (q (q (q (q (w 0x54006401f897e 0xbc01c8246802b 0x5dc10681f303aa 0x3400f8015031e) (w 0x69a006c4bf0006 0x43c118851b000a 0x56000800d095e 0x78c00480050b11)) (q (w 0x34257810f0a36 0x1611880150002 0x4a00ac02d01cd 0x47429b4005800a) (w 0x43c28d80330027 0x8c4000800d095e 0x7541148242803f 0x86c1978333029a))) (q (q (w 0x32c206810f0692 0x400684af0456 0x12405280f10262 0x24071863b020e) (w 0x61428880e7045e 0x54255810f027e 0x42578231000a 0x1625f801f001a)) (q (w 0x560a283cf0259 0x3408780270009 0x3540528014800b 0x5602d85810216) (w 0x1600680050391 0xc25c865b0979 0x140018078801b 0xf8401a83fd0462)))) (q (q (q (w 0x8c0c28415019e 0x7f41e380aa803f 0x26a010c4bb0006 0xac00d402389f6) (w 0x1142424027800a 0x29410d82bb01fe 0x18f40ea840b058a 0x1a7c17e827f0532)) (q (w 0xc07b82df0b4a 0x14118801f004e 0x7c11880270042 0x854041401f893a) (w 0x14118801f021e 0x48428d8012803f 0x91c2a24021803e 0x7c002869505e6))) (q (q (w 0x12bc010803508c6 0x7a010c4c10002 0x7600d801d005a 0xff424182050a71) (w 0x7600e8021006a 0x7c0008019095d 0x5c0734019821e 0x43c0028019002f)) (q (w 0x8740d44019803a 0x8601283490512 0x8405281990bb5 0xc411581fd081a) (w 0x12bc00f8003000e 0x8600c8001003a 0x8409f80130391 0x400e84af003e))))) (q (q (q (q (w 0x122c28d85368027 0xc00380130236 0x400e84af021e 0x3ca003c019003e) (w 0xc40878299073a 0x1c00e80e7000a 0x43c28d80e6800f 0x600f8001095e)) (q (w 0x3619981310019 0x1c00f800f0009 0x4bc14a8010801f 0x2c16f80c7039e) (w 0x7c00d80c9000a 0x34011400b800e 0x7ec0c581d5039a 0x3c00d8247038a))) (q (q (w 0x10e425d8005003e 0x2e0058007030a 0x14005810f002d 0x2e0038027001e) (w 0xe940ef81b90359 0xe02006c00500d2 0xb8c2b4829506d6 0x7ec0c581d5001a)) (q (w 0x3c0028247038a 0x3600d80070016 0x407380150011 0x34087822b03c6) (w 0x2c007801f0036 0x7141a9815a8003 0x14001824702fe 0x102c16f82fc8007)))) (q (w 0x6c00280030182 0x7c003800f0002 0x17541a782588007 0xd0c001810f086a) (w 0x14003800f0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2394477 : (runProg 5 (evenMask 217) (s2394477,get4 s2394477 0) p2394477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h32 h55 h59 h61 h76 h95 h96 h97 h112 h117 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u12 := (R (R (R Z3924 u29 29) u76 76) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u62 := (R (R (R Z4064 u29 29) u93 93) u126 126)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have good : Claims4 f s2394477 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z1571 63),Z3616,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z403,Z2021,Z3900,Z403⟩,⟨Z751,(R u63 (R u45 Z2398 45) 63),Z751,Z751⟩,⟨Z1167,(R (R Z2909 u119 119) u128 128),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z129 65),(R Z1769 u33 33),Z3724,(R u65 Z129 65)⟩,⟨(R u12 Z471 12),Z2094,Z3970,(R u12 Z471 12)⟩,⟨(R u112 Z812 112),Z2594,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1218,(R (R Z3118 u123 123) u128 128),Z1218,Z1218⟩⟩,⟨⟨Z249,(R u98 Z1837 98),Z3823,Z249⟩,⟨Z557,Z2205,(R (R Z4063 u29 29) u93 93),Z557⟩,⟨(R Z966 u81 81),(R Z2671 u50 50),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1341,Z3328,Z1341,Z1341⟩⟩,⟨⟨Z334,(R u98 Z1943 98),Z3868,Z334⟩,⟨Z645,Z2257,Z645,Z645⟩,⟨(R u117 Z1065 117),(R (R u117 Z2749 117) u119 119),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u32 (R u12 Z1406 12) 32),Z3467,(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u32 Z1629 32) u64 64),Z3620,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z417 1),Z2043,Z3914,(R u1 Z417 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R u112 Z2472 112),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1780,Z3739,(R (R Z191 u66 66) u76 76)⟩,⟨(R u12 Z518 12),(R u98 Z2148 98),(R (R Z4018 u29 29) u93 93),(R u12 Z518 12)⟩,⟨(R u82 Z906 82),Z2636,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1256 u17 17) u29 29),(R u62 Z3195 62),(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z300,Z1852,Z3831,Z300⟩,⟨(R Z561 u76 76),(R (R Z2221 u111 111) u123 123),Z4112,(R Z561 u76 76)⟩,⟨(R u18 Z982 18),Z2690,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z1366 u59 59),Z3339,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z341,(R u98 Z1950 98),Z3876,Z341⟩,⟨Z671,(R u45 Z2294 45),Z671,Z671⟩,⟨(R u18 Z1089 18),(R (R Z2776 u50 50) u53 53),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z3496,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3680,(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R u112 Z2051 112),(R (R Z3945 u29 29) u93 93),(R u65 Z437 65)⟩,⟨(R u12 Z782 12),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨Z1192,(R u62 (R u57 Z2971 57) 62),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z221 65),(R Z1795 u97 97),Z3765,(R u65 Z221 65)⟩,⟨Z524,(R u98 Z2158 98),Z4038,Z524⟩,⟨Z917,(R (R Z2646 u119 119) u123 123),Z917,Z917⟩,⟨(R u18 Z1299 18),(R u63 Z3246 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z309,(R u117 Z1894 117),Z3837,Z309⟩,⟨(R u12 Z588 12),(R u12 Z2232 12),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u82 Z998 82),(R Z2699 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3439,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z345,Z1985,Z3881,Z345⟩,⟨Z719,(R (R u45 Z2302 45) u61 61),Z719,Z719⟩,⟨(R u82 Z1121 82),(R (R Z2805 u114 114) u126 126),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3540,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3716,(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u112 Z2057 112),Z3959,(R u65 Z449 65)⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R u112 Z2487 112) u128 128),(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨Z1211,Z3071,Z1211,Z1211⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z3789,(R u65 Z237 65)⟩,⟨Z551,(R Z2193 u59 59),(R (R Z4053 u29 29) u93 93),Z551⟩,⟨Z952,Z2654,Z952,Z952⟩,⟨(R u82 Z1323 82),Z3319,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z320,(R u98 Z1932 98),Z3860,Z320⟩,⟨(R u45 Z625 45),(R u112 Z2250 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u82 Z1011 82),(R u125 (R u117 Z2743 117) 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 Z1399 32),Z3460,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z377,(R (R Z2008 u111 111) u119 119),Z3885,Z377⟩,⟨Z735,(R u112 Z2370 112),Z735,Z735⟩,⟨(R Z1154 u55 55),(R (R Z2884 u55 55) u64 64),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3579,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1572 63),Z3617,(R u65 Z24 65)⟩,⟨Z405,(R u112 Z2039 112),(R (R Z3902 u29 29) u93 93),Z405⟩,⟨Z752,(R u63 Z2399 63),Z752,Z752⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1777,Z3733,(R u65 Z130 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3975,(R (R Z509 u66 66) u76 76)⟩,⟨(R u112 Z818 112),Z2604,(R u112 Z818 112),(R u112 Z818 112)⟩,⟨(R Z1229 u96 96),(R (R Z3119 u123 123) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z261,(R u98 Z1839 98),Z3826,Z261⟩,⟨Z558,Z2211,Z4103,Z558⟩,⟨(R Z967 u81 81),Z2678,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1343,Z3333,Z1343,Z1343⟩⟩,⟨⟨Z335,(R u98 Z1944 98),Z3873,Z335⟩,⟨Z646,(R u112 Z2261 112),Z646,Z646⟩,⟨(R (R Z1070 u81 81) u93 93),Z2753,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u32 Z1407 32),Z3488,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨Z88,(R (R u32 Z1630 32) u64 64),Z3632,Z88⟩,⟨(R u1 Z420 1),(R u112 Z2045 112),Z3916,(R u1 Z420 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R u112 Z2474 112),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1182,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z206 1),Z1789,Z3741,(R u1 Z206 1)⟩,⟨(R u12 Z519 12),(R u98 Z2151 98),Z4030,(R u12 Z519 12)⟩,⟨(R u82 Z907 82),(R (R Z2641 u119 119) u123 123),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1264,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1264,Z1264⟩⟩,⟨⟨Z302,(R u45 Z1854 45),Z3832,Z302⟩,⟨(R Z562 u76 76),(R (R Z2222 u111 111) u123 123),Z4118,(R Z562 u76 76)⟩,⟨(R u18 Z983 18),Z2691,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1375,Z3341,Z1375,Z1375⟩⟩,⟨⟨Z342,Z1958,Z3877,Z342⟩,⟨Z694,(R (R u45 Z2297 45) u61 61),Z694,Z694⟩,⟨(R u18 Z1095 18),(R u117 Z2782 117),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1424,Z3517,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1735 98),Z3683,(R u1 Z100 1)⟩,⟨(R u65 Z443 65),(R u112 Z2052 112),Z3949,(R u65 Z443 65)⟩,⟨(R u32 (R u12 Z783 12) 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,⟨(R u32 Z1199 32),(R u62 Z2984 62),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1796 u97 97),Z3773,(R u65 Z231 65)⟩,⟨Z529,(R u98 Z2160 98),Z4044,Z529⟩,⟨Z935,Z2647,Z935,Z935⟩,⟨(R u18 Z1303 18),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z310,(R (R Z1900 u97 97) u109 109),Z3839,Z310⟩,⟨(R u12 Z590 12),(R u12 Z2233 12),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u82 Z1000 82),(R u125 (R u117 Z2731 117) 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3452,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z346,Z1988,Z3882,Z346⟩,⟨Z721,Z2329,Z721,Z721⟩,⟨Z1129,Z2859,Z1129,Z1129⟩,⟨Z1500,Z3543,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1746,Z3718,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),Z2060,Z3963,(R u65 Z450 65)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2488,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨Z1212,(R (R Z3093 u59 59) u64 64),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),Z3794,(R u65 Z238 65)⟩,⟨Z554,(R Z2195 u59 59),(R (R Z4054 u29 29) u93 93),Z554⟩,⟨Z960,Z2655,Z960,Z960⟩,⟨(R u82 Z1329 82),Z3323,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z328,(R u98 Z1936 98),Z3861,Z328⟩,⟨(R u45 Z627 45),Z2252,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1023,(R u125 (R u117 Z2744 117) 125),Z1023,Z1023⟩,⟨(R u32 (R u12 Z1400 12) 32),Z3463,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨Z378,(R (R Z2009 u111 111) u119 119),Z3886,Z378⟩,⟨Z747,(R (R Z2380 u109 109) u126 126),Z747,Z747⟩,⟨Z1156,Z2904,Z1156,Z1156⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3613,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1573 63),Z3618,(R u65 Z25 65)⟩,⟨Z406,Z2040,Z3906,Z406⟩,⟨Z755,(R u63 Z2401 63),Z755,Z755⟩,⟨(R (R Z1179 u95 95) u119 119),(R u57 Z2922 57),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u12 Z158 12),Z1778,Z3735,(R u12 Z158 12)⟩,⟨Z512,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3977,Z512⟩,⟨(R (R Z824 u76 76) u96 96),(R (R Z2619 u55 55) u59 59),(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,⟨(R Z1234 u96 96),(R (R Z3120 u123 123) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z282,(R u98 Z1840 98),Z3829,Z282⟩,⟨(R Z559 u76 76),(R (R Z2217 u111 111) u123 123),Z4108,(R Z559 u76 76)⟩,⟨(R u18 Z972 18),Z2681,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1363 u59 59),Z3335,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z336,(R u98 Z1948 98),Z3874,Z336⟩,⟨(R (R Z669 u93 93) u109 109),(R u112 Z2266 112),(R (R Z669 u93 93) u109 109),(R (R Z669 u93 93) u109 109)⟩,⟨(R u18 Z1081 18),(R u62 Z2767 62),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z3489,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u32 Z1631 32) u64 64),Z3641,(R u1 Z89 1)⟩,⟨(R u1 Z421 1),(R u112 Z2046 112),Z3940,(R u1 Z421 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2476 112),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u32 Z1190 32),Z2965,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z207 1),Z1790,Z3756,(R u1 Z207 1)⟩,⟨(R u12 Z521 12),(R u98 Z2154 98),Z4032,(R u12 Z521 12)⟩,⟨(R u82 Z910 82),(R (R Z2642 u119 119) u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z307,(R u45 Z1867 45),Z3833,Z307⟩,⟨(R Z563 u76 76),Z2223,Z4156,(R Z563 u76 76)⟩,⟨(R u18 Z985 18),(R Z2696 u114 114),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3392,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z343,(R Z1982 u55 55),Z3879,Z343⟩,⟨Z695,(R (R u45 Z2299 45) u61 61),Z695,Z695⟩,⟨(R u82 Z1103 82),(R u117 Z2783 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1429,Z3524,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1736 98),Z3684,(R u1 Z102 1)⟩,⟨(R u65 Z446 65),(R u112 Z2054 112),Z3955,(R u65 Z446 65)⟩,⟨(R u32 Z785 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u32 Z1200 32),Z3007,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1811 34),Z3774,(R u65 Z232 65)⟩,⟨Z531,Z2166,Z4046,Z531⟩,⟨Z948,Z2652,Z948,Z948⟩,⟨(R u18 Z1305 18),Z3317,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z315,(R u34 Z1910 34),Z3841,Z315⟩,⟨Z618,(R u12 Z2239 12),Z618,Z618⟩,⟨(R u82 Z1007 82),(R u125 (R u117 Z2734 117) 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1394,Z3456,Z1394,Z1394⟩⟩,⟨⟨Z349,Z1991,Z3883,Z349⟩,⟨Z723,(R u62 (R u45 Z2339 45) 62),Z723,Z723⟩,⟨(R Z1151 u55 55),(R (R Z2881 u55 55) u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3559,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1763,Z3719,(R u65 Z127 65)⟩,⟨(R u65 Z452 65),Z2064,(R (R Z3965 u29 29) u93 93),(R u65 Z452 65)⟩,⟨Z805,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z805,Z805⟩,⟨Z1214,(R (R Z3094 u59 59) u64 64),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),Z3800,(R u65 Z239 65)⟩,⟨Z555,(R Z2196 u59 59),(R (R Z4059 u29 29) u93 93),Z555⟩,⟨Z961,Z2656,Z961,Z961⟩,⟨(R u82 Z1331 82),Z3325,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z330,(R u98 Z1937 98),Z3864,Z330⟩,⟨(R u45 Z631 45),(R u112 Z2254 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),(R u117 Z2745 117),(R (R (R Z1048 u17 17) u29 29) u53 53),(R (R (R Z1048 u17 17) u29 29) u53 53)⟩,⟨(R u32 Z1401 32),Z3464,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z384,(R (R Z2010 u111 111) u119 119),Z3896,Z384⟩,⟨Z748,(R u63 (R u45 Z2394 45) 63),Z748,Z748⟩,⟨Z1158,(R (R Z2906 u119 119) u128 128),Z1158,Z1158⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3614,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u32 Z1628 32) u64 64),Z3619,(R u65 Z28 65)⟩,⟨(R u1 Z411 1),(R u112 Z2042 112),Z3912,(R u1 Z411 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z2402 63),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1779,Z3737,(R (R Z188 u66 66) u76 76)⟩,⟨(R u12 Z513 12),(R u98 Z2145 98),Z3979,(R u12 Z513 12)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2630,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R (R Z3122 u123 123) u128 128),Z1235,Z1235⟩⟩,⟨⟨(R Z296 u66 66),Z1850,Z3830,(R Z296 u66 66)⟩,⟨(R Z560 u76 76),(R (R Z2219 u111 111) u123 123),Z4110,(R Z560 u76 76)⟩,⟨(R u18 Z981 18),Z2682,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1364 u59 59),Z3337,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z340,(R u98 Z1949 98),Z3875,Z340⟩,⟨(R (R Z670 u93 93) u109 109),(R Z2273 u76 76),(R (R Z670 u93 93) u109 109),(R (R Z670 u93 93) u109 109)⟩,⟨(R u18 Z1087 18),(R u62 Z2768 62),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u32 Z1412 32),Z3495,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u32 Z1632 32) u64 64),Z3644,(R u1 Z90 1)⟩,⟨(R u65 Z434 65),Z2047,Z3943,(R u65 Z434 65)⟩,⟨Z777,(R u112 Z2479 112),Z777,Z777⟩,⟨(R u32 Z1191 32),(R u62 (R u57 Z2966 57) 62),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1794 u97 97),Z3763,(R u1 Z211 1)⟩,⟨(R u12 Z522 12),(R u98 Z2157 98),(R (R Z4034 u29 29) u93 93),(R u12 Z522 12)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2645 u119 119) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1288,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1288,Z1288⟩⟩,⟨⟨Z308,(R u117 Z1881 117),Z3835,Z308⟩,⟨(R u12 Z569 12),(R u12 Z2227 12),Z4163,(R u12 Z569 12)⟩,⟨(R u82 Z997 82),(R Z2697 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3399,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z344,(R Z1983 u55 55),Z3880,Z344⟩,⟨Z701,(R (R u45 Z2300 45) u61 61),Z701,Z701⟩,⟨(R u82 Z1115 82),Z2795,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3536,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1739 98),Z3686,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u112 Z2055 112),Z3957,(R u65 Z447 65)⟩,⟨(R u12 Z788 12),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u32 Z1202 32),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1815 34),Z3784,(R u65 Z233 65)⟩,⟨Z550,(R Z2191 u59 59),Z4048,Z550⟩,⟨Z950,Z2653,Z950,Z950⟩,⟨(R u82 Z1316 82),Z3318,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z318,(R u34 Z1911 34),Z3858,Z318⟩,⟨(R u45 Z622 45),(R u12 Z2243 12),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u82 Z1009 82),(R u117 Z2736 117),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1395 32),Z3458,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z353,(R (R Z2005 u111 111) u119 119),Z3884,Z353⟩,⟨Z724,(R u112 Z2368 112),Z724,Z724⟩,⟨(R Z1153 u55 55),(R (R Z2883 u55 55) u64 64),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3572,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1765,Z3722,(R u65 Z128 65)⟩,⟨(R u12 Z460 12),(R u57 (R u45 Z2076 45) 57),Z3969,(R u12 Z460 12)⟩,⟨(R u112 Z807 112),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1215,(R (R Z3096 u59 59) u64 64),Z1215,Z1215⟩⟩,⟨⟨Z244,(R u98 Z1836 98),Z3816,Z244⟩,⟨Z556,Z2200,(R (R Z4061 u29 29) u93 93),Z556⟩,⟨Z963,(R Z2670 u50 50),Z963,Z963⟩,⟨(R u82 Z1334 82),Z3327,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z331,(R u98 Z1942 98),Z3866,Z331⟩,⟨(R u45 Z633 45),(R u112 Z2255 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u117 Z1053 117),(R u125 (R u117 Z2746 117) 125),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u12 Z1404 12),Z3465,(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨Z399,Z2011,Z3897,Z399⟩,⟨Z749,(R u63 (R u45 Z2396 45) 63),Z749,Z749⟩,⟨Z1161,(R (R Z2907 u119 119) u128 128),Z1161,Z1161⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3615,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2394477 ok2394477)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16913309820) (lf 155655) (lf 155655)) (lf 1384489) (lf 16443416787) (lf 3244303)) (node (lf 10671480967) (lf 1499191) (lf 9224371956933029609626) (lf 3318163)) (node (lf 118209782145159) (lf 68723570860061) (lf 135805324288167) (lf 10201374744)) (node (lf 999887088878010510) (lf 58829979607051) (lf 139104664330421) (lf 136351656640566))) (node (node (lf 4765048839) (lf 11611234443) (lf 9076798002144061571270) (lf 3522847)) (node (lf 1812127763) (lf 35737953558553) (lf 139103053766861) (lf 3424627)) (node (lf 6789122479188201341064) (lf 1441187618913452080) (lf 136905372803273) (lf 15033171996)) (node (lf 35736342732817) (lf 15906513101) (lf 1693419988130136120) (lf 119859653066816))) (node (node (lf 1138699) (lf 1360014) (lf 123709622509781) (lf 3359035)) (node (lf 10182981059645553156114) (lf 136902151184565) (lf 1585320401323098144) (lf 3416479)) (node (lf 120407194820755) (lf 1745097) (lf 139104396091565) (lf 126454441230366)) (node (lf 123708011454609) (lf 53331750395921) (lf 1711436585663037532) (lf 15435874382))) (node (node (lf 13624500363) (lf 1482805) (lf 9150593986187843240136) (lf 3342661)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 1013430876934635680) (lf 126453501706256)) (node (lf 10551681742394114621454) (lf 5973352521) (lf 16175169768) (lf 868387)) (node (lf 1482921) (lf 5839151123) (lf 2056439) (lf 14630600794)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 14564368533) (lf 3326229)) (node (lf 44533509398541) (lf 1396146124410372118) (lf 53332555816989) (lf 3490145)) (node (lf 7896026205551422750854) (lf 68723570745373) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 18144022470673) (lf 1679437) (lf 1135041811574325428) (lf 12482887738))) (node (node (lf 10134610055) (lf 4094042157) (lf 9076798002144061472918) (lf 3260709)) (node (lf 12013707411) (lf 66524816023605) (lf 1135028616763703500) (lf 3342709)) (node (lf 7969822190145161576584) (lf 106115557171361) (lf 9150666052578913616040) (lf 16107044892)) (node (lf 53328528744465) (lf 5436465223) (lf 136905641238713) (lf 12885770304))) (node (node (lf 2885804043) (lf 1466419) (lf 136904298930391) (lf 3522875)) (node (lf 1237015) (lf 136902151184537) (lf 123710025212121) (lf 83572547584016)) (node (lf 120409073868947) (lf 1876181) (lf 925803) (lf 138549069316126)) (node (lf 319523) (lf 132506252353741) (lf 139105067245805) (lf 16912449614))) (node (node (lf 112161729912970) (lf 4094074901) (lf 9150593986187843141784) (lf 3342667)) (node (lf 87421443301511) (lf 138001394393259) (lf 126459139874978) (lf 138548129792016)) (node (lf 1288046537603203086) (lf 14564270279) (lf 7852417075) (lf 16644333688)) (node (lf 1876149) (lf 120410953375891) (lf 3162371) (lf 15369764960)))) (node (node (node (node (lf 89070240874630) (lf 136355548954736) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 1761367) (lf 3391773)) (node (lf 720655664502898824) (lf 101717107859607) (lf 53332555767837) (lf 3342691)) (node (lf 84628054252200188107210772) (lf 139100906021045) (lf 66528037642313) (lf 286748)) (node (lf 35736342749209) (lf 5167996941) (lf 16577781975) (lf 15369453626))) (node (node (lf 13355901063) (lf 11611234445) (lf 53332287348809) (lf 3359031)) (node (lf 14161207443) (lf 101717107974297) (lf 14967070935) (lf 3424633)) (node (lf 17044376608779) (lf 12953518240) (lf 7181459499) (lf 100066161770526)) (node (lf 106113677910169) (lf 5302214671) (lf 1121531563521802424) (lf 639043))) (node (node (lf 9597722763) (lf 102816619602099) (lf 136903762043033) (lf 3440961)) (node (lf 47830433718279) (lf 9150449853405433594008) (lf 123710025179297) (lf 100065222246416)) (node (lf 51129505521691) (lf 56630687948871) (lf 876623) (lf 12886237248)) (node (lf 1400995) (lf 123709085524113) (lf 139104664527037) (lf 126458199326806))) (node (node (lf 43432789811215) (lf 16443154611) (lf 1558296054712647706) (lf 3424599)) (node (lf 118207768879239) (lf 1126003273486450858) (lf 893029) (lf 10939990040)) (node (lf 122606352326807) (lf 15638077641) (lf 203416228479026) (lf 12214452278)) (node (lf 12282306727) (lf 1744981) (lf 3326211) (lf 136354475212896)))) (node (node (node (lf 1543626759) (lf 15637749897) (lf 1540278906820018198) (lf 3359007)) (node (lf 1204243) (lf 1107986675685277846) (lf 123709890978005) (lf 3309933)) (node (lf 119307817394327) (lf 864795044787683500) (lf 132506789404873) (lf 12885426204)) (node (lf 53330676293663) (lf 7315496973) (lf 2039929) (lf 136351925076026))) (node (node (lf 110512261177481) (lf 1062952877763674252) (lf 66526426882073) (lf 3522871)) (node (lf 7748434236364146507923) (lf 136902151184567) (lf 1843297) (lf 3187075)) (node (lf 32437673615379) (lf 811075) (lf 68727060930637) (lf 117658348077086)) (node (lf 123708011454623) (lf 53331750412361) (lf 16980598971) (lf 14630469710))) (node (node (lf 11476787339) (lf 837769598330101922) (lf 136904298930377) (lf 3178821)) (node (lf 47832446984211) (lf 33539064487963) (lf 1013431976714764496) (lf 117657408552976)) (node (lf 85837127663781805736280084) (lf 127007083520135) (lf 7584161841) (lf 14631067738)) (node (lf 1384611) (lf 1080978823225868432) (lf 1139548161054703804) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 12685058197) (lf 121510733439131) (lf 3391835)) (node (lf 118209782145171) (lf 1548349) (lf 1941733) (lf 10201186328)) (node (lf 122606218043535) (lf 15638012041) (lf 112434676557187076642734132) (lf 15369420854)) (node (lf 15503646887) (lf 6241820693) (lf 3514795) (lf 1876074))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435907174) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 14295916693) (lf 3178773)) (node (lf 711647915559436422) (lf 1396146674501828646) (lf 9224371956382669815962) (lf 3375457)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 128108608413863) (lf 15369175064)) (node (lf 999886538786652302) (lf 99740291179273090748661770) (lf 1135043461982748884) (lf 138550679928886))) (node (node (lf 9597689991) (lf 12550758539) (lf 8191327264458147414166) (lf 3178789)) (node (lf 5570256915) (lf 66524816023607) (lf 139103322218709) (lf 3506547)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 136905372803241) (lf 1875996)) (node (lf 53328528777233) (lf 14027432077) (lf 1693419987324829752) (lf 123158187999296))) (node (node (lf 1006739467) (lf 11409866894) (lf 136903762043093) (lf 3391803)) (node (lf 99516071190675) (lf 136901614280857) (lf 1585320401323032608) (lf 3441021)) (node (lf 102815008776331) (lf 1876169) (lf 1135039063399366828) (lf 10604068894)) (node (lf 1008894837821472912) (lf 53331750363153) (lf 1711436585663037500) (lf 868430))) (node (node (lf 15944059559947) (lf 4094107701) (lf 8265118743802991411352) (lf 3162439)) (node (lf 87421443301523) (lf 103916399648939) (lf 1859683) (lf 9664544784)) (node (lf 1288047087694594070) (lf 5436416009) (lf 16175169744) (lf 1335402)) (node (lf 1876137) (lf 120410953392339) (lf 2056415) (lf 131956025983066)))) (node (node (node (node (lf 1204363) (lf 16107044970) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 16443482325) (lf 3490073)) (node (lf 44533509398537) (lf 101717107957927) (lf 68725718605901) (lf 3514795)) (node (lf 1253401) (lf 106115557187765) (lf 1108013067185733798) (lf 136349643374616)) (node (lf 35736342749213) (lf 5436448843) (lf 16712130791) (lf 117660227125306))) (node (node (lf 11208351879) (lf 3288702989) (lf 9076798001593970114710) (lf 3309861)) (node (lf 14161191059) (lf 66524816023577) (lf 15101321435) (lf 3252619)) (node (lf 7969822190145161560200) (lf 12953551032) (lf 7315742819) (lf 16643981340)) (node (lf 53330676293657) (lf 5436465167) (lf 136904835801273) (lf 131954281152576))) (node (node (lf 5033287691) (lf 3691421747) (lf 123709622509721) (lf 3350935)) (node (lf 17044108140563) (lf 136901614182553) (lf 123710025212113) (lf 9663905808)) (node (lf 981871590588432522) (lf 125358554317000) (lf 925799) (lf 12215148598)) (node (lf 352291) (lf 123709085556881) (lf 139105067180221) (lf 119861129461846))) (node (node (lf 1171471) (lf 12416622771) (lf 9150593986187708924056) (lf 3211601)) (node (lf 100615985504407) (lf 138001260109995) (lf 15302680738) (lf 10200776728)) (node (lf 88521357615247) (lf 15638012103) (lf 203417436569682) (lf 16912769148)) (node (lf 1026919682631073954) (lf 119861130461395) (lf 3187075) (lf 126458870415456)))) (node (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 1540279456911474758) (lf 3440925)) (node (lf 936836693155233932) (lf 100617327796375) (lf 68725987057741) (lf 3211625)) (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 66528037642281) (lf 1335324)) (node (lf 53328528793625) (lf 6241787981) (lf 16577781943) (lf 126456320278586))) (node (node (lf 13356032135) (lf 15906218155) (lf 66526963769431) (lf 3408183)) (node (lf 12013756563) (lf 136901614297269) (lf 14967070879) (lf 3449251)) (node (lf 32437673631771) (lf 581699) (lf 7181262891) (lf 102265185058846)) (node (lf 123705863954585) (lf 5302181903) (lf 1121531562716496056) (lf 15033172035))) (node (node (lf 10403029131) (lf 100617462112403) (lf 136904298930389) (lf 3506497)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 123710025113761) (lf 102264245534736)) (node (lf 51131384569883) (lf 47834057990151) (lf 843855) (lf 639011)) (node (lf 1466531) (lf 132505178546321) (lf 139104664395965) (lf 14362165334))) (node (node (lf 9961593089371192508422) (lf 12685090997) (lf 1558296054712582170) (lf 3490135)) (node (lf 118209782161559) (lf 1126003273486450842) (lf 958565) (lf 100065759117336)) (node (lf 122606352326799) (lf 14027399305) (lf 2007157) (lf 117659958689846)) (node (lf 15503532199) (lf 6241820755) (lf 3350935) (lf 138553498501216)))) (node (node (node (lf 2617368583) (lf 1400875) (lf 122610110881943) (lf 3408159)) (node (lf 1543675923) (lf 1107986675685179542) (lf 123709890977997) (lf 3285391)) (node (lf 101715094462601) (lf 1135011022429913260) (lf 132506789404841) (lf 639004)) (node (lf 18143888220177) (lf 14832738507) (lf 66528305946681) (lf 138550948364346))) (node (node (lf 110512261243017) (lf 11476983951) (lf 66526963769429) (lf 3178809)) (node (lf 1220629) (lf 136901614297257) (lf 53332555800657) (lf 3219847)) (node (lf 32437673615371) (lf 630857) (lf 68727060930605) (lf 119857371365406)) (node (lf 106113677861009) (lf 62128917192783) (lf 16846119099) (lf 15033172046))) (node (node (lf 13624270987) (lf 819754100241744018) (lf 123709622395033) (lf 3195205)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 1013431976714764448) (lf 119856431841296)) (node (lf 85837127663781805736280076) (lf 127008023044231) (lf 7583965233) (lf 15033172003)) (node (lf 1417379) (lf 1728595) (lf 1139548161054572732) (lf 123159932829786))) (node (node (lf 9731956871) (lf 16443220149) (lf 9224371956933029675210) (lf 3440987)) (node (lf 100615985488007) (lf 35738222026805) (lf 2007269) (lf 117657945423896)) (node (lf 720663361889681550) (lf 50033081294923) (lf 139104933028053) (lf 126456051843126)) (node (lf 15503515783) (lf 7852433429) (lf 3547567) (lf 16108003440))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 14832836821) (lf 3277077)) (node (lf 1187857) (lf 1396146674501828630) (lf 1810525) (lf 3408225)) (node (lf 7895918115861830975622) (lf 68723839311917) (lf 1108013067185963206) (lf 126454038577176)) (node (lf 1318945) (lf 120410282221707) (lf 1135043461982748852) (lf 105565599039546))) (node (node (lf 11208302727) (lf 837764100167843978) (lf 9076798002144061571222) (lf 3195173)) (node (lf 10134659219) (lf 66524279136281) (lf 139103322218701) (lf 3539315)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 8855486620552901755048) (lf 15435874332)) (node (lf 53330676293661) (lf 15906611405) (lf 136905775456441) (lf 15369502784))) (node (node (lf 5033271307) (lf 35737416605713) (lf 119311441764505) (lf 3440955)) (node (lf 116560313360530) (lf 106115288604825) (lf 1585320401054597152) (lf 3539325)) (node (lf 120407194820747) (lf 1745101) (lf 1080994217999302828) (lf 131951999451166)) (node (lf 1008911880453079184) (lf 62128917192721) (lf 1711436585662906428) (lf 16107044942))) (node (node (lf 24740957921293) (lf 3825639445) (lf 9150593986187843240088) (lf 3342663)) (node (lf 100615582834835) (lf 138001394393267) (lf 7181492323) (lf 131951059927056)) (node (lf 1288047087694594062) (lf 7047159881) (lf 16175136976) (lf 16107462768)) (node (lf 1482925) (lf 118211795902611) (lf 2023647) (lf 136354072559706)))) (node (node (node (node (lf 1335435) (lf 16643981418) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14832803989) (lf 3522841)) (node (lf 114908697059465) (lf 101717107957911) (lf 68725718605853) (lf 3539297)) (node (lf 48932092846101) (lf 106115557187757) (lf 1108012517094375590) (lf 138548666662936)) (node (lf 53328528793629) (lf 6241755211) (lf 16712130775) (lf 119859250413626))) (node (node (lf 13355835527) (lf 7315267629) (lf 1777753) (lf 3326245)) (node (lf 10403111059) (lf 94300641436780481642561560) (lf 15101321431) (lf 3375481)) (node (lf 1269787) (lf 106115490054304) (lf 7315742763) (lf 16912449564)) (node (lf 53330676293649) (lf 5302214727) (lf 1121531563521933528) (lf 136352327729216))) (node (node (lf 2885902347) (lf 3959873587) (lf 136903762043081) (lf 3375425)) (node (lf 30238650343447) (lf 7084382990303170461848) (lf 123710025212065) (lf 86871082516496)) (node (lf 981886983751221386) (lf 1630279) (lf 925775) (lf 12482723875)) (node (lf 811043) (lf 132505178579089) (lf 139105067049149) (lf 123159664394326))) (node (node (lf 17043571204107) (lf 12685058227) (lf 1794139) (lf 3359063)) (node (lf 118208171548823) (lf 138001260044443) (lf 827491) (lf 86871619387416)) (node (lf 122606352326811) (lf 13490512009) (lf 203417436569650) (lf 102266795671606)) (node (lf 1368103) (lf 117661972979858) (lf 3227907) (lf 15033253984)))) (node (node (node (lf 1006706695) (lf 12416524425) (lf 1540279456911474710) (lf 3490077)) (node (lf 936836693155233928) (lf 828762948696850582) (lf 53332555702301) (lf 3309929)) (node (lf 88520954929301) (lf 139101174472885) (lf 108807456308923179341512744) (lf 12214255644)) (node (lf 35736342749201) (lf 5436448781) (lf 16577650871) (lf 12483117114))) (node (node (lf 9740205152083120300038) (lf 12684992653) (lf 53332287348761) (lf 3424567)) (node (lf 14161240211) (lf 106115288719529) (lf 14967038111) (lf 3506553)) (node (lf 50029859676187) (lf 614467) (lf 1941613) (lf 105563719991326)) (node (lf 106113677910161) (lf 1712209) (lf 1121530463204868280) (lf 868419))) (node (node (lf 11476770955) (lf 102816485367955) (lf 123709622493337) (lf 3522881)) (node (lf 30238650327059) (lf 9150449853405433495704) (lf 123709890961617) (lf 105562780467216)) (node (lf 85835946946058649289785356) (lf 98531217785703672605851654) (lf 1974385) (lf 1335374)) (node (lf 1859747) (lf 132506252353681) (lf 139104127525053) (lf 131955757547606))) (node (node (lf 87420906365067) (lf 12416622741) (lf 1558295504352788506) (lf 3539287)) (node (lf 100615985488019) (lf 1126003273486385306) (lf 1876195) (lf 102264782405656)) (node (lf 122606218076311) (lf 15638143177) (lf 8389599349) (lf 119858981978166)) (node (lf 127005875314855) (lf 7852433491) (lf 3416479) (lf 15436914790)))) (node (node (node (lf 4764852231) (lf 10994736873683535806474) (lf 119311441649815) (lf 3440927)) (node (lf 1812111379) (lf 1107986125593821334) (lf 139103322218715) (lf 3359091)) (node (lf 119307817394325) (lf 1135012671898681516) (lf 136904835915977) (lf 14362001436)) (node (lf 35736342732825) (lf 15906480331) (lf 1693419988130267224) (lf 12885540928))) (node (node (lf 900812294115631238) (lf 1392806) (lf 66526963769417) (lf 3309881)) (node (lf 46731190542357) (lf 136901614297241) (lf 1585320401323098192) (lf 3375485)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 123155906297886)) (node (lf 123705863905425) (lf 53331750412305) (lf 138555311210682) (lf 827470))) (node (node (lf 11476885643) (lf 837768498751226002) (lf 136904298930329) (lf 3260741)) (node (lf 47830836371463) (lf 1414163272303001626) (lf 1013431976714698912) (lf 123154966773776)) (node (lf 85837127663781805736230924) (lf 117661167575174) (lf 132507057856721) (lf 15033720928)) (node (lf 1482915) (lf 6107603027) (lf 1139548160517701820) (lf 15369715802))) (node (node (lf 10671497359) (lf 16443154581) (lf 8191345281055680184474) (lf 3490139)) (node (lf 118208171532423) (lf 35738222026781) (lf 1892455) (lf 119856968712216)) (node (lf 999887088878043286) (lf 58829979639883) (lf 139104933028021) (lf 12214681654)) (node (lf 127005875298439) (lf 14564368595) (lf 3383707) (lf 16643981413))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 16443449557) (lf 3293461)) (node (lf 44533509398543) (lf 1396146674501730326) (lf 68725987057755) (lf 3440993)) (node (lf 7896026202252887867526) (lf 68723839311901) (lf 1108013067185963174) (lf 10201415704)) (node (lf 18144022470681) (lf 13691871370) (lf 1117027413064843444) (lf 12482797626))) (node (node (lf 13355786375) (lf 4094009387) (lf 9076770979996205891734) (lf 3227941)) (node (lf 10403094675) (lf 35737953542169) (lf 1008927827197329612) (lf 3309941)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 9150634525732254580904) (lf 868380)) (node (lf 35736342700049) (lf 5436465227) (lf 136905641238745) (lf 126456722931776))) (node (node (lf 1812062219) (lf 35737416572945) (lf 123709622509769) (lf 3506491)) (node (lf 116560313385109) (lf 136902151184553) (lf 12986944727638820388896) (lf 3383707)) (node (lf 120409073901723) (lf 1876173) (lf 1135037413527748780) (lf 136350046027806)) (node (lf 1008911880453030032) (lf 101553901283135817486237712) (lf 1711436585126035516) (lf 16643981390))) (node (node (lf 95117487743115) (lf 7852204085) (lf 9150562459341049888920) (lf 3162443)) (node (lf 118207768879251) (lf 103916399583387) (lf 106993846205060452603936802) (lf 136349106503696)) (node (lf 1288047087694561294) (lf 14027399367) (lf 132506990739664) (lf 16643981347)) (node (lf 1876141) (lf 120410819158163) (lf 16779231454) (lf 138553095848026)))) (node (node (node (node (lf 1335443) (lf 16912449642) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 16443416725) (lf 3375389)) (node (lf 114909770817679) (lf 135802102669491) (lf 68725987057749) (lf 3228003)) (node (lf 48932092911641) (lf 139101174472891) (lf 1908841) (lf 10603446300)) (node (lf 18144022437905) (lf 7315497035) (lf 16712130743) (lf 123157785346106))) (node (node (lf 11208417415) (lf 12684992683) (lf 53332287348821) (lf 3244331)) (node (lf 12013723795) (lf 106115288719541) (lf 15101321375) (lf 3408249)) (node (lf 17044376608787) (lf 12953551008) (lf 7181459531) (lf 10940039198)) (node (lf 88521357598865) (lf 43435743043599) (lf 1121531563521933496) (lf 138551351017536))) (node (node (lf 5033385995) (lf 3691405331) (lf 119311441666201) (lf 3408193)) (node (lf 47830836387863) (lf 9150449853405433594024) (lf 123710025179345) (lf 10939924496)) (node (lf 33537319477275) (lf 47834058006599) (lf 876647) (lf 12483584058)) (node (lf 1368227) (lf 132506252353737) (lf 139104664527069) (lf 15369683030))) (node (node (lf 17043571204103) (lf 12148170901) (lf 1558296054712647754) (lf 3408215)) (node (lf 100615582834823) (lf 846779546229620890) (lf 860261) (lf 10200834072)) (node (lf 88521357582479) (lf 14564335817) (lf 203417436438578) (lf 105565330604086)) (node (lf 56628540137479) (lf 119860996235410) (lf 3293443) (lf 131956428636256)))) (node (node (node (lf 4764803079) (lf 15637881001) (lf 1540279456911376406) (lf 3522845)) (node (lf 936836693155217544) (lf 1107986675685277862) (lf 68725987057693) (lf 3244397)) (node (lf 101715631349911) (lf 139101174472877) (lf 136905372803303) (lf 12482723868)) (node (lf 53328528793617) (lf 7315628109) (lf 1117028512710705334) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 15906349229) (lf 66526426882121) (lf 3506487)) (node (lf 14161436819) (lf 106115288719513) (lf 1008928926708973726) (lf 3539321)) (node (lf 50031738724379) (lf 680003) (lf 68726792478765) (lf 10603839518)) (node (lf 123705863954577) (lf 53331750412365) (lf 16980599003) (lf 14362001486))) (node (node (lf 10403045515) (lf 102816619585683) (lf 136903762026649) (lf 3547567)) (node (lf 47830836371475) (lf 9150449853405299277976) (lf 123709622460577) (lf 9664315408)) (node (lf 85837127537679366701088780) (lf 127008023060679) (lf 7584161873) (lf 14362632278)) (node (lf 10773348927599370633250) (lf 1008921229187940496) (lf 1139548161054703836) (lf 136353804124246))) (node (node (lf 9731956875) (lf 16443187381) (lf 122610379350171) (lf 3359067)) (node (lf 118208171532435) (lf 1126002723126591642) (lf 1908965) (lf 105563317338136)) (node (lf 122606218076303) (lf 14564270217) (lf 8121131093) (lf 123157516910646)) (node (lf 12282290311) (lf 5973385237) (lf 3449251) (lf 868453)))) (node (node (node (lf 4764917767) (lf 12550774955) (lf 118211661586583) (lf 3490079)) (node (lf 5570207763) (lf 1515577) (lf 139103053766869) (lf 3391859)) (node (lf 119309428072601) (lf 1581121) (lf 136904835915945) (lf 14630469660)) (node (lf 53328528777241) (lf 14832771277) (lf 1693419988130267192) (lf 117660629778496))) (node (node (lf 900812294652502150) (lf 1392782) (lf 66526963769369) (lf 3326265)) (node (lf 10182981059645284720658) (lf 106115288703129) (lf 12986944727638820388896) (lf 3391869)) (node (lf 102815008776339) (lf 1679561) (lf 139104396091597) (lf 15369224222)) (node (lf 123708011454617) (lf 62127843434513) (lf 2072701) (lf 1876046))) (node (node (lf 13624369291) (lf 837769598262853778) (lf 136903761928345) (lf 3293509)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 1013431976446263456) (lf 15369109520)) (node (lf 1302559) (lf 126457260597382) (lf 132506990739664) (lf 15436374118)) (node (lf 1417385) (lf 6107619411) (lf 1139544861982818492) (lf 126458467762266))) (node (node (lf 10671480971) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 3539291)) (node (lf 118209782210711) (lf 68723839311931) (lf 57731273252903) (lf 123155503644696)) (node (lf 999887088878043278) (lf 50033081278475) (lf 136905641074869) (lf 131953610063926)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3260681) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186240ac36f0695 0x206632688178d8e 0x4f40b1481b82c6 0x19562fd8654903b) (w 0x194440fc6b30d61 0x208e227834a9043 0x1ac4412c6b30d0d 0x20a62d084c5104f)) (q (w 0x1a0a415c1990989 0x1b1c356482d902e 0x20c63638682905f 0x1a0c320c6c70c81) (w 0x20be41786309067 0x188241ac29f0531 0x122439446218bf6 0xbf438f48378fc6))) (q (q (w 0x153c40248398646 0x4f40b248058a92 0x60241ec1991077 0x3fc0c1483f836e) (w 0x210e15182829083 0x21161b585030a4d 0x211e2b283a10ac1 0x59a424c025007d)) (q (w 0x1762425c193019a 0x1932426c22f0466 0xc8c16d884f8c82 0x141a428c19905fe) (w 0x11442d9485383f2 0x215e15f81ea90ab 0x1a1242cc45b09bd 0x179a42dc6bf0d82)))) (q (q (q (w 0x3b40be485d8b22 0x2186076818090bf 0x48a431c7570021 0x217a432c44b01da) (w 0xa7c095485f896a 0x21a62fe86bc90cf 0x113e076844f0245 0x16d2344c68b0d11)) (q (w 0x13ec3ff82c908ba 0xf3c26f486b89ee 0x18d62fb863490db 0x130a30cc8690c31) (w 0x1b043274869905a 0x1b1c33b486f8d7e 0x191a438c6830cef 0x1b0432148738bf2))) (q (q (w 0x19f243ac61b0c87 0x1d64008487390e6 0x21de33b86bc8eb3 0x4243cc76b0021) (w 0x1d7400847518ea2 0x1d3e3a7801090f7 0x75c302869b0c51 0x17cc3304629817e)) (q (w 0xd2a43ec62d067a 0xcba43fc4a50946 0xb1442b4881862e 0x208e222882290af) (w 0x2192441c1f90479 0x1b1c31848658366 0x221e4178286910b 0x1932444c8210b41))))) (q (q (q (q (w 0x165414c488b910a 0x223e2fc8636911b 0x175a448c61f050e 0x19c2449c4f909f6) (w 0x225e30e88958d66 0x1b1c3364899882e 0x187244dc6ad0cdb 0x223c144489d8c6a)) (q (w 0x4244fc24d0c3e 0x7e414e474b8e96 0x228e250834a9143 0x1ddc3b984330f01) (w 0x229e3368682914b 0x187a454c6c10d7d 0x11442d845f98bf2 0x1e8c15187f08c3f))) (q (q (w 0x1dac42b48ab8eee 0x22b6186830f1002 0x1d5e3e7875703d5 0xbc23e7c6590679) (w 0x1762457c1d103a6 0x215c458c4f909f6 0x7aa42bc5b9115e 0xb1442b88010ed6)) (q (w 0x153439b476b857e 0x15343ce48578e8a 0x17cc31648af8f56 0x16e42f345f383ae) (w 0x22ce03f817e8c5b 0x4fc45ac0e302f9 0x22e6186832a916f 0x22ee179805d05e1)))) (q (q (q (w 0x22f618785b905e9 0xa7245fc22310f5 0x60a460c1cf03a6 0x23160a188c380fe) (w 0xb72463c6430c65 0x16dc2f348c9849a 0x23360a0817c9197 0x19bc467c6c10cf1)) (q (w 0x234e1ef847091a3 0x23560f9851b0a15 0x1fa43f9888103d5 0x6fc198475d8eba) (w 0x236620680c491af 0x22640b348db84f2 0x236e05288da91bb 0x90a46fc1f90a15))) (q (q (w 0x154c39b48e183f2 0xf7c3ef48e38e82 0x239e2a8874291cb 0xbf439648e98e6e) (w 0xc1c40748eb85fe 0x230400848ed8e4e 0x29c46c48c18b2a 0x1e742a987a691df)) (q (w 0x1edc2a987d08f4f 0x1d563aa801091e3 0x1f6a137c26f0189 0x8fa479c721026a) (w 0xf9421248f58446 0x84c2b24445888a 0x15841b8852691ef 0x152c40548f98ac6)))))) (q (q (q (q (q (w 0x7c412048fb8a9e 0x1d04099872491fb 0x13ec2d748ff8f26 0xdd42b2490189ee) (w 0x12343ed490386de 0xb42482c7210fe6 0xb4a168c2d503c2 0x1a8216ac1df03ca)) (q (w 0x1ace32286a18d66 0x15602a80590121 0x151a363c6c70d39 0x85c2b285610742) (w 0xe6c1c3490783c6 0x17121cdc47f0906 0x17d435f89098aea 0x1afe191864f0beb))) (q (q (w 0x1714437c86f0645 0x243636086329217 0xc6a263c827098d 0x17dc361490f84e6) (w 0x151a2fbc6b10b8a 0x9cc17946b189f2 0x244e2f0891184d6 0x170448ac8a90d5d)) (q (w 0x213c16e49178b3e 0x246e12689198646 0x188c48ec6b90bd1 0x167a48fc1d70006) (w 0x15dc2d049218a1e 0x248e21f85a08aef 0x1a7a492c5750e8d 0xddc01e469f8d82)))) (q (q (q (w 0x203415187a8924f 0x249649287489253 0x17a62f585e90005 0x21ea2f5c5750add) (w 0x20bc2d1492b8282 0x934142492d850e 0x19342fe8631125f 0x24ce17f83231263)) (q (w 0x24d615082a30e15 0x77c0f0831b0655 0x17ee2fd8648926f 0x10fc26382a51245) (w 0x75427a84e8898f 0x192632086bc89d3 0x22ac15281b10dfd 0x168a491c7f10502))) (q (q (w 0xbe42ed4939904e 0x231c141493b8ae6 0x228e24f88a2918f 0xa1249ec4070b0d) (w 0x39c211488b9116 0x52423f493f9046 0x250e117823e9283 0x17724a2c2b50655)) (q (w 0x1ae433349478816 0x25262ba87c88ccf 0x252e2b2850f0b45 0x176a4a6c377012d) (w 0xa943d6494f861e 0x10941b4835e92a3 0x126c1a549538856 0x255e180871892ab))))) (q (q (q (q (w 0xd2a443c8870b3d 0x111c1a54959880a 0x2576212895b8882 0x19e24afc4590695) (w 0x1a742b5490d921a 0xffc1a545fd8bfa 0x16cc13b85888d3b 0x12644aa49618b5a)) (q (w 0x25962dd85e692c7 0x15d44b3c4390b41 0x25ae1ff83ee92d3 0x424b6c237065d) (w 0x9cc19746f18de2 0x247432c496f8662 0x12a232cc33d0006 0x764008491d861e))) (q (q (w 0xf3e1e7834a83b3 0x25c62d684fb12c1 0x25ce26f839f09b5 0x119e19f834508ce) (w 0x1dc243ec87d03ad 0x101c2eb4975849a 0x78c01c834a92ef 0x25e61e284c48073)) (q (w 0x25ee25781b3116d 0x16c24bec49d0bb5 0x13024bfc5ad042e 0x260e0b18981905a) (w 0xa624c2c0cf02c5 0x1b0430d498784a6 0x7041e584dc9313 0x11c448682849317)))) (q (q (q (w 0x1962486c3df049a 0x142a1bdc37b06fe 0xb7a4c6c37106ce 0x17c1c3498f90ea) (w 0x59a02fc47f08f6 0xc8a23dc285113a 0x22241914991860e 0x151e1d285469113)) (q (w 0x1dca4c9c14705e5 0x12cc25a877507be 0x265e28b8564932b 0x266620b88a70989) (w 0x16ba33cc9890cf1 0x11541a549898b16 0x143c2b2499b88b6 0x252e155894a933b))) (q (q (w 0xf3a4afc45312bd 0x8840f543cf8792 0x267e0fd81f30022 0x5944d0c82d0989) (w 0x269603883bd1347 0x22624d3c13302c5 0x26a64c280cf086a 0x26ae36481890dd5)) (q (w 0x25c0498023007d 0x11c443884c08047 0x26be10a803c935b 0xe0c2f8864b0cd1) (w 0x6bc0c046698006 0x223e44786729363 0x227414249b3850a 0x13024dbc163136b))))))) (q (q (q (q (q (q (w 0x59a338c671104a 0x58a412c415112e 0x22640b149a19342 0x141a4dcc0df1133) (w 0x13124ddc1f50a36 0x198419e43b98772 0x18c641886308cc3 0x19ca418c55d0b59)) (q (w 0x19544c846738d16 0x195c31c49bd8d1a 0x108401884248c73 0x270618082dc937f) (w 0xa224e1c1bf0659 0xd7c21049c58c72 0x20b40b249c7937e 0x37c0b149c98986))) (q (q (w 0x20c641884d89397 0x16ca4e6c8950829 0x273e28f8507041e 0x1414283803306b9) (w 0x274e28b85ac93a3 0x11ca292c2130a49 0x197c19e49d5827a 0x275e1e685628cbf)) (q (w 0xa1233ec68b0cf9 0x26f426049d981be 0x276e4108322937b 0x157a4eec2f90655) (w 0x1c40b249df8a2e 0x278e15c85b093c3 0x9ba108c2111091 0x74c12e426f8152)))) (q (q (q (w 0x160e27d858284bb 0x16222c3c4fb0b0d 0x754275458989f6 0x96e0e9825a89d7) (w 0x7fa112c1d10449 0x74c12f41ff839e 0x211627b884484bf 0x9622c2c4fb0b09)) (q (w 0x13e42a2425983a6 0x14a627b85288a8b 0x149a2a1c4f90a85 0x164c46f452789ee) (w 0x237e27d893c9093 0x87249ec58b13a5 0x13bc28a421d8396 0xe0e19a83828a2b))) (q (q (w 0x14f22bcc4f30af1 0xccc1aa453d89e2 0xd560e684e68667 0x25f2222c0e70889) (w 0x22b43b544e78b6e 0x22b62c589ce8ed7 0x19a24bec1d1133d 0xcd41bd4669866a)) (q (w 0xdee2f78002866b 0xa2f7c5f10005 0x188c0eb40038bda 0x17c631281d68bdb) (w 0x75a311c62703ad 0x196c19e41d78c56 0xcf632e833c8c4b 0x182a308c6c10c21))))) (q (q (q (q (w 0x1a2c30a460b8d16 0x183632b860c8c2b 0x198a30bc6570c2d 0x1aec2f846278d72) (w 0x189635d86248be3 0xa315c6ab0d1d 0x1aac31140038d56 0x17fe34d85fe8c47)) (q (w 0x181a19ec69b0679 0x1a041bd46078d02 0x195e340865e86f7 0x18fa304c64b0c11) (w 0x192c2f7463f8c96 0x73e0e780108bdf 0x420eec1dd0021 0x74400841d583aa))) (q (q (w 0x74e0e9801083a3 0x420edc1db0021 0x1d7c008464b8e5e 0x19763b280108cb7) (w 0x4232fc7130021 0x1d8c00846638ed2 0x4636780108d03 0x7aa004c00903d5)) (q (w 0x3c0f5400d801a 0x13b419c8354801f 0xd5627a84ea83d7 0x2692275c2131089) (w 0x64c4d4468b832e 0x1a6e09b89c08d1f 0x1aae006800903a5 0x158a35cc2fd0645)))) (q (q (q (w 0x19e40b246bb874a 0x168444d84148d83 0x1c4e09a89ca8d9f 0x171a397c3050be5) (w 0x17bc34846198c32 0xc9c41085a28ebf 0x1d9609a89848ec7 0x27323b4c2491069)) (q (w 0x2772410c61d0872 0x21dc2384835853e 0x11c44688414908b 0x267e1ef8439019e) (w 0x179a367c0d30d9d 0x19e423849a58b16 0x4dc42285c49353 0x15a423848458602))) (q (q (w 0xcb24e0c5c50d36 0x225c0b049cd8ed6 0x2086067882082c3 0x73a4e7c0d30829) (w 0xa9436749d38056 0x17de2fb85a08d9f 0x105219ac34f0669 0x164c2f349dd819e)) (q (w 0x14f432b869893cb 0x17c434985148d33 0x1a4e3af81ea8be3 0x168203cc0790301) (w 0x252a3afc2850ad2 0x21824f3c61d103e 0x123442249e98366 0x14ec29c887c908b)))))) (q (q (q (q (q (w 0x14ee186832e8a73 0x27024f5c51713a1 0x11c24e0c48d026e 0x161a4f6c135091a) (w 0x1a8433d49ef84f6 0x175c4f785dc93e3 0x27ce1d484bc93df 0x233c44a86850826)) (q (w 0x229c20949f58cf6 0x11bc1d383ad097a 0x7b428348a793ea 0x83428a49f58a1e) (w 0x229e1ef88a68a2b 0x27de25a80ed0849 0x25de4f7840512ed 0xaac4fcc1ab0645))) (q (q (w 0x108405883ee93f7 0x1a5c29e49fd8852 0x164428c850493ff 0xdc42b04a0186ae) (w 0xe741c34a038ac6 0x167428a85a0873b 0x171442d84c08a2b 0x14341b58506940b)) (q (w 0x16441ad842886d7 0x2826136825a940f 0x58a505c2f705ea 0xf3c26e4a0d90d2) (w 0x4a446d812a941f 0x110426d48db865a 0x27f2508c4ad141e 0x27f2509c34106ce)))) (q (q (q (w 0x28561a0859106ae 0x120250bc5190ac9 0x2c05a8a19870e 0x31250dc05f07da) (w 0x2876094812b014a 0x262250fc4b30bcd 0xc8c2e2829f0ae6 0x1a3434286551152)) (q (w 0x28864cb83b50986 0x876311862f0439 0xcaa317c5171441 0x216c2e34a218572) (w 0x125c180885b8986 0xa6c135825c9447 0x3ec0fe8a25853a 0x28a621685b0944f))) (q (q (w 0x110e22684430695 0x1136282836913a1 0x115e22f84570695 0x2582515c2c90661) (w 0x145c2c5893d0816 0x10141cf8814945b 0xd042908960902b 0x28c616485b2945f)) (q (w 0xc92519c2ff0645 0xacc2d74a3585fe 0xc442ed4a378afa 0x2cc12d4a398afa) (w 0x258251dc2f105ea 0x179a1b8c34106e2 0x95c14e49618b1a 0x28fe13d8588947b))))) (q (q (q (q (w 0x158a520c3b50ac9 0xbfc3174a43876a 0x291611b85da8c5f 0x16c2523c0cd02c5) (w 0x15042ec4a49857a 0x270618089c09497 0x19a4332833b0665 0x7c02780a10bde)) (q (w 0x1054209846f08e2 0x13e21a89ce803f 0x7a19dc0af05e5 0x138c2fe401f87be) (w 0x168c2ac83268bfb 0x199641384c08ab3 0x2732413c341094d 0x15a414249cd861e))) (q (q (w 0x293606f8166939f 0x293e19f834508c1 0x158a528c37508c1 0x19dc00f496d92da) (w 0x7e26086830cda 0x16b2360c6c108e1 0x9242b84a538a3a 0x295e21984c494ab)) (q (w 0x1a8a52cc3fd07dd 0x14fc4f74a5b8ce6 0xb2c2d94a5d868a 0x151252fc58b0a3e) (w 0xf7c20a4a61868a 0x104e1ef841294c7 0x2092444c5751111 0x5f2532c0cf07be)))) (q (q (q (w 0x15f42d84a6781ea 0x29ae43884be94d3 0x137c26e845910fd 0x29b6066847a88b3) (w 0x29be1a583a50abd 0x16ca538c0d31219 0x169c2af4a73858e 0x1a122afc53f0bae)) (q (w 0x16222fac4c10bea 0x29de2d78a75880e 0x29e624b81a31409 0x16ca53dc13708e1) (w 0x2c40e74a7d8b1e 0x15443b84a7f805e 0x18a2541c77d1503 0x4341fb8265013e))) (q (q (w 0x56423882070456 0x19dc191832502b6 0x1a3434186550c2e 0x125c4de410d85fa) (w 0x8ae1ef89ac840f 0x1e021fbc54d0ee1 0x1740e846298556 0x2a1618085c6937b)) (q (w 0x144628885130a71 0x1712289c4890e29 0xa9c191426784ce 0x9b417b42a785f6) (w 0x343a542fb85ea 0x26b229cc779001e 0x2429c4a878912 0x2a2603887708a73)))))))) (q (q (q (q (q (q (q (w 0x179c545c5010479 0xfde1fb877e951b 0x229a547c07b0481 0x20412048a7890e) (w 0x14041204a9183f6 0x1a0c33684129527 0x2a5e24384bd152b 0x176a54cc6730825)) (q (w 0x14b42e14a9b84da 0x255620289548a5b 0x8f24a0c5bb1281 0x33c46e4a9d844a) (w 0x2a7e0c2832e91bb 0x2222550c1f30a0d 0x21c42374aa385fe 0xd0423448718982))) (q (q (w 0x1de429c446588ca 0x14e6162833088d3 0x7fa3bcc2bf0659 0x6d41984aa58426) (w 0x2aa60f9823c954f 0x2aae186830b08d1 0x2ab617a80b305e1 0x2abe341866d14c5)) (q (w 0x4d40b24ab1897e 0x2ad60d1870e9567 0x10a255bc24d0ad9 0x24b255cc42114fe) (w 0x1414286850f03da 0x2af60ef88f89577 0x21ea55fca590851 0x2bc0e94ac181fa)))) (q (q (q (w 0x233607b88cc9587 0x282a562c3e912a5 0x7e414d4ac78446 0x7440e782429593) (w 0x2b3612682829597 0x2b3e17e81a10649 0xb72495c1451255 0x3dc0be4ad1918e)) (q (w 0x1bec07b86f095a7 0x2b5e0a2817e95ab 0x129a55fcabf0855 0x2b662ed85d9074a) (w 0x1ffa56dc24d0add 0x13b448f4add9202 0x174c51f43398672 0xac016850c95bf))) (q (q (w 0x2b8e2ba859e95c3 0x16ec17a4ae5903e 0x3ec07a886295cf 0x12041ff83ec95d3) (w 0x14005810695d7 0x2bae575848295db 0xa6c14b80fb1585 0x2bbe48a85c281f7)) (q (w 0x17da578c5170a0d 0x26722fbc575087e 0x8e4006499d876a 0x2bce136825c8473) (w 0x13a57ac0df0829 0x4cc38d49b39366 0x1ca257bc7890e6e 0x2be63cb87450266))))) (q (q (q (q (w 0x11ea57dc4970981 0x8bc1124afd81be 0x243a74aff847a 0xbda580c791001a) (w 0x602581c1470b76 0x22d2582c0e90102 0x73c11e48b58282 0x340048b0783a2)) (q (w 0x2c2e21989ac9613 0x8fc11e805713a5 0x2c060078b0093a7 0xbba586c25b05e5) (w 0x88c0e84b0f84b6 0x2c4e55689d29623 0xbd2584c00f1611 0x2c5610f8b139626))) (q (q (w 0x192a23cc47912d5 0x3c39f8009001a 0x102c2c3464b8e7e 0x167a4b5c5dd0bb2) (w 0x3c3a84aef95de 0x2c5e3d28009001a 0x15842b283a10d61 0x38c09f81829633)) (q (w 0x60c2f182f29637 0x1fc04081dc963b 0x21162ba8844963f 0x904110808103a1) (w 0x19942d04b21847a 0xbdc11782f29647 0x120e05b8482964b 0xbc2593c36b06b9)))) (q (q (q (w 0x83c11e4b2984e6 0x2cb61a6850c9657 0x28ea585c3df1615 0x251c2c34b2f8626) (w 0x2cc6059829c928f 0x2ca2599c5411579 0x251c2c24b2984d6 0xef41e287c48b0b)) (q (w 0x121c244872c878b 0x50c09f887a928f 0xd041f74b358f1e 0x296652c842906be) (w 0x2cde3f2843f0df9 0x16f259cc3cf0ac9 0x289259dc38708fa 0xd542834b3d83ee))) (q (q (w 0x1e3c2448716967f 0x12d409f8ad29683 0x3f4040818295a7 0xe6a5a2c4b51687) (w 0x16ec5a281d107d2 0x2d1611184b5028e 0x131e1de8497098d 0xa725a3c0ff1181)) (q (w 0x13125a4c59503ee 0x51c5734b4b877a 0x2c364888b0c95cf 0x251c38f84970fcd) (w 0x2d362ba86e8928f 0x2c3a55fc5e1157d 0x298a5a7c2ef015e 0xe8c03446718ce2)))))) (q (q (q (q (q (w 0xcb21d1c091012a 0xbb41214b518616 0xe942a24b538bce 0x4fc071817a8a8b) (w 0x2d5e1748b2a96ab 0x2d661a184f713a1 0xd042544b5b89ea 0x251c48244a9867e)) (q (w 0x2d761638330920b 0x17642a2c5450bb5 0x10944df810296bf 0x2b840fd824096c3) (w 0x2cfe2f08b3e96c7 0x2d961e583d10695 0x2d9e014802f0481 0xa6c14b8ac39586))) (q (q (w 0x7e43a04b698bca 0xdd42924b6b8a9e 0x16ca5b6c5af0b62 0x162420383410a4a) (w 0xd141eb452596da 0x2dc6119823c96df 0x2cac12080590449 0xcaa595c20f03be)) (q (w 0xf3c50b4b73861e 0x15825bac341142f 0x12ac02f4b778a2e 0x15f418885d896f3) (w 0x153c3a04b7b8b72 0x10145bfc93d16fb 0x12e43a1846d094e 0x2e0443f873c9703)))) (q (q (q (w 0x159429088a30e76 0x28e41d2857d0e7e 0x2dfa5bdcb7b0b72 0x1d0c5bd873f102a) (w 0x2dee2dc857d1472 0x148c4bf85cf0ac1 0x205429185648b9f 0x238a2e7c5cf0e7e)) (q (w 0x173e2e7897f8b16 0x13625bfc2c716e5 0x29042624b81879e 0x6ac19186530d12) (w 0xb2c17c87350dda 0x16bc2ed829f058e 0x290621685230b72 0x14fc39f89030695))) (q (q (w 0x25fc520857b0ac2 0x157a520c5230b9e 0x290439e895f0792 0x173e2dc85cf0e7e) (w 0x83c1aa850711c5 0x25fc2e78a418b66 0x173e5bd864b0a46 0x25fe4bf85231481)) (q (w 0x176c2ef85e31061 0x4dc48d483190fe 0x24f4471491b85fa 0x25fe4bf864b0afa) (w 0x1592520c51711c5 0x29044bf873f102a 0x178459585ae96f7 0x16bc2c787309707))))) (q (q (q (q (w 0x1954191829f0542 0x2e160d584c50d1a 0xb1c5bec98916f9 0x176c17c8b850e6a) (w 0x1bb439e857b1706 0x1d0c22b895f0696 0x10b439f85610a7e 0x192c2b2836f076a)) (q (w 0x2dec520897f0b9e 0x178413985ae9707 0x2e162be85d70bbe 0xf7c069824d1365) (w 0x16bc39d8731053e 0x1ccc2f085b7146e 0x9cc5be49b38afa 0x1bb439e89b30bb6))) (q (q (w 0x110c22b895f0e72 0x15f43a18b850a7e 0x25fc5208b7b1706 0x11ca2e7c73f0b9e) (w 0xf4c1a5497f86fa 0x27f4003835e9367 0xdd429449fd87de 0x290628f8506946f)) (q (w 0xa5a367c4390d9d 0x10e437a4b7b8572 0xf7c53d4b7d8f32 0x140198ab89707) (w 0x10cc21c86fe970f 0x1c2c21a87f09713 0x10fc37d4b8b9712 0xad41984b8d8f9a)))) (q (q (q (w 0x3d45988a66971f 0xd041a283d894cf 0x5040a281ce9663 0x2e4e1ef84749723) (w 0x2e565c58b8d0fad 0x2e5e37c84350f6d 0x11f25ccc271052d 0x1c1a1c2c49b070a)) (q (w 0xcaa5cdc7ed086a 0x16411e4b9d862e 0xa5c057825c973f 0x7e447c4ba18536) (w 0x77c1178237047a 0x2e9603f81ce9747 0x9025d3c3730079 0x266c4364b9f973e))) (q (q (w 0xb9414b4ba9867e 0x15c25d5c5e11742 0x296e1ef8a6314b6 0x291a5d6c5231631) (w 0x154c4014a47830e 0x2ec603f88f4975f 0x2c7609f82551639 0x2ece21685b31729)) (q (w 0x13d427481f31611 0x13dc23185ac89d3 0x2ed61a184fb0692 0x2ede242847f1209) (w 0xd2a5dcc95b09bd 0x111c4aa4bbb8b02 0x2b7e2058ade92ab 0x151a23cc0b508f1))))))) (q (q (q (q (q (q (w 0x16e451c454789f2 0x2ba607f8ae89473 0x14e2420c4b51081 0x2e245c64bbd8376) (w 0x27a625a89e89713 0x1aaa466c4b51199 0x163c4f146ab801e 0x22d625988b493c7)) (q (w 0xe12599c1e71665 0x4045a443858956 0x284e1b78a129693 0x1d92517c343145d) (w 0x73419c4765830e 0xce62f18abe839b 0x2db2513c007144d 0x77c5d649019202))) (q (q (w 0x14462778510957f 0xce2263c19b098d 0x164c51343398b76 0x2af60f38abc944f) (w 0x432563c00b158d 0x1804039410d826e 0x63439640038006 0x1e4458040738fe6)) (q (w 0x122409b822a8c03 0x2c0616a832a8f23 0x2db601985031549 0x2e3615783150655) (w 0x2eb63e483bd0dd1 0x2efe36583bd0e35 0x8f45cf82330449 0x2f0e157832a9783)))) (q (q (q (w 0xabc5844bc59612 0xcfc3584bc7856a 0x3d607a89869793 0x15824c3c57514f1) (w 0x23e253cc4f709f2 0x149a5e5c1f903e2 0x2bc5794bc99792 0x1c62057c29b052e)) (q (w 0x1744e94af3833e 0x141c1b58528979b 0x3d607a800e979f 0x5f25e8c3150c95) (w 0x7d45d04bd381d6 0x2f605e887c97ab 0x3ee07d81f7039d 0x1eea43ec27b0b5d))) (q (q (w 0x20fa1dfc6dd077e 0x164c564483f80fa 0x2f5e18089089593 0x198a5ecc00f1595) (w 0x1ffc004800d001e 0x2c9e593850c97b7 0x298c3e64bdd86aa 0xdf423a47cd8fb6)) (q (w 0x2f86171829497bf 0x1092332c6650b45 0x2b40a54be38802 0x2f9e014808297cb) (w 0x21de4f688770b89 0x2c225f4c0570105 0x22325f5c30d0616 0x16e44b5488d81e6))))) (q (q (q (q (w 0x2fb62a085dc92d7 0x2fbe2a085851495 0x2fc609a848d133d 0x20020ebc30903ad) (w 0x21e23ffc7ff0aea 0x3400786630aea 0x7523ffc7ff0012 0x13d4004800d001e)) (q (w 0x20060fc8bce83ab 0x73a5f9c2510d55 0x10042c44bf5801e 0x1cac24687e48b13) (w 0x52424182f297ef 0x4c409785ee8907 0x2fee0c2833097f3 0x17625fec1a50e6a))) (q (q (w 0x30062c28bff8b72 0x1094215836912b1 0x300e21c8a6292b3 0x28ea2a2c54517fd) (w 0x16e42a24c059652 0x300453085868a8b 0x9dc530c5450b72 0xa414d45458a8a)) (q (w 0x7dc1214c018056 0x2f265e48b18980f 0x164c604c1f9052d 0xa6c0fa8bf29817) (w 0x1bb2606c5930532 0x1c3c0cf8bfd058a 0x2ff6186830b0c96 0x216a607c51b11c5)))) (q (q (q (w 0x15842b28535076a 0xbe45fe8857181e 0x125c186830b0c96 0x1c3c18787490e7a) (w 0x2ff60a489d290b7 0x262453aca750b65 0x303e163858b0a3e 0x24b2608c2c511ad)) (q (w 0x24b6152843901a6 0x2b22609c2c71311 0x7e45934c1581fe 0x16e418882f2982f) (w 0x104407e8ad49833 0x306e2a686f895ab 0x1c0c006800f0de1 0x176a60ec7030012))) (q (q (w 0x17945b14c1f8b6e 0x3400486809843 0x742611c7f9001e 0x1ee2612c00f0012) (w 0x243aa4c278962 0x30a63df800f001a 0x15842b2853f07ad 0x94e12982969857)) (q (w 0x20ec616c1330e3d 0x16e41784c2f82ca 0x30ce0e8823c9863 0xc5c2cc8add1611) (w 0x308a61ac32b062a 0xc5418b865b0a9e 0xc5453c8008986f 0x3261cc32b062e)))))) (q (q (q (q (q (w 0x30d42c58c3714f2 0x30e41958317062a 0x30d453c800e986b 0x30d61958315062e) (w 0x30aa61bc5d10ac1 0xcac61b85b51206 0xcaa615cc350a46 0x30de61a8523186e)) (q (w 0x1f4c3e183510d1d 0x16bc609858d1006 0x1c9c3838133186e 0x6ec18787ed0f2a) (w 0x2d7461581b50b9e 0xcac18b8c350a46 0x153c2a887c08b9f 0x30b609e8c2c9857))) (q (q (w 0x30d42918c131855 0x16d22e7cc370b9e 0x15842b285d109ae 0x30d42918b5d0b9e) (w 0x150458445b58656 0x16d416382c109f2 0x16d42d285610b9f 0x136c2f185d69827)) (q (w 0x16a429085ab10fe 0x16d4194856109ee 0x14842d58830986b 0x30d42b084f70b52) (w 0x2ce261acc130b6a 0x304c2bdc5ad0af6 0x30d427c853f12be 0x21fc19484e0986f)))) (q (q (q (w 0x16a4290855d1062 0x13e429f895f186e 0x148660985b5186a 0x2ffa2aec30f1861) (w 0x29e45844831861e 0x16d416382c11863 0x90404783d6986b 0x2e7a61bc00703fe)) (q (w 0x1f4261cc1db03fe 0xffc61c89bf14e2 0x121439284a7026e 0x30ee38287df0ef6) (w 0x4dc339804f0e41 0xf7c497890d0c6e 0x86c11e4c3d81a6 0x1f4a620c1ed187f))) (q (q (w 0x1a2425f4c438a9e 0x24bc3ed8637086a 0x12fe62180d3187a 0x4dc21a8a6b08e1) (w 0x1c543b9877707be 0x15c225fc4bf0eea 0x139409b847113e2 0x1bac37d83df049a)) (q (w 0x12fc37e86f30e0e 0x30e41a583ff137e 0xed450181e71876 0x12fe2b1839f090a) (w 0x29ae06984351561 0x1d3a34ec69d137d 0x1e2c34e81ff173e 0x1bd43b6878d14d6))))) (q (q (q (q (w 0x61461b84bf0f1e 0x16dc242839f065e 0x292c41885df0bc6 0x16a428b85ab076a) (w 0xa7c2b08a030ac6 0x16d416382c90572 0xc5c0f385211826 0x1bea25fc5cf186a)) (q (w 0x21ea290c0df019a 0x16ae006800f0012 0x16d632f81a30021 0x173e0d1819f0d91) (w 0x1a3431c8acd1505 0x15443c4474f898a 0x1d3c525c795137f 0x1be23a7c185053e))) (q (q (w 0x10fc535c7070aa2 0x20342a887c69563 0x7b43a78ab11827 0x17842f18b868e9f) (w 0x2e1e2a887ba9563 0xac61ac225047d 0x2e1c3f64c37800a 0x2c2415f874f170f)) (q (w 0x13e45e38b2b1782 0x4dc09e870e8e9f 0x2b3444e8a469877 0x1c6c3c48c3d9876) (w 0x23a42a886f90ee2 0x31162a887b89887 0x4d438b4c439886 0x1f8461e8742988f)))) (q (q (q (w 0x1e54383877d0e4e 0xd5428381ed1886 0x30dc0ff4c3d853e 0x33c3c54c37841e) (w 0x1dca621c6f50e66 0x148629086f3019e 0x2f1c61e8c371781 0xed43a781bf0372)) (q (w 0x13e42a08565065e 0x16e42f084bf0ac2 0x172c2b0474f8b6e 0x63c0c986dc8ee7) (w 0x30de0068010978f 0x1d3a2d5c7e90b55 0x1dcc195474f8ee6 0xc54196474f8e9e))) (q (q (w 0x30f606f82868ee7 0xc8a624c1b5065d 0x742625c2a10322 0x29ca626c0e701e2) (w 0x17946044a738a3e 0x2b6e1ef8ada9813 0x171426085731451 0xdcc046803c9453)) (q (w 0x6040be80a70246 0x16b2046c5e301c6 0x8e2627c4fb09ee 0x8f211cc05900a2) (w 0x21da628c2f10516 0x8fa43bc307091a 0x6cc42c4c5380fa 0x2dc60fc8b7090b3))))))))) (q (q (q (q (q (q (q (q (w 0x315625781b902fd 0x2c4a397c3030e5d 0x123c3304c57846e 0x10f41dc4c598926) (w 0x316e0f68acc8773 0x23d262ec07d02fd 0x2b8459348f580ee 0x318624b871c98bf)) (q (w 0x16c2631c5171311 0x7cc5204c6588ba 0x188e31189fe9483 0x27fe5bb82331631) (w 0x1eda633c3d50ac5 0xa22634c7d30aa2 0x1ac1204c6b83da 0x31be4a1890e98db))) (q (q (w 0x1f4a638c87502d1 0x2d9426f4c738aa2 0x641b0865898eb 0xe5402183fb0136) (w 0x58c26084c30b8a 0x1af40ad815902ca 0x190430a85f90d12 0x4cc24b82dd0c8e)) (q (w 0x9ac19540198602 0x15921b0c26d0137 0x249a1cac37906e6 0x9e40928121004a) (w 0x280c451402584e6 0x31de0158aa487f7 0x15e263cc48914f5 0x114c26d43f587ea)))) (q (q (q (w 0x11545b24453941e 0xb6a2bcc4db09ba 0xc6263dcacd1882 0x17ec4644c7d845e) (w 0x2322640c68d18ff 0x270a641c64d0c82 0x6c429c4c85857e 0x322632188c8990f)) (q (w 0x158c48183a50695 0x20be417892e874b 0x21b2645c4870b89 0xfd42b84c8d92be) (w 0x1aa40f583f58ada 0xf5426e46918d22 0x148439c46a9836e 0xe9620283a4991f))) (q (q (w 0x3192648c87f09b5 0xf344d94c658592 0xa5c5cf8ac2879b 0x14924d9c1f91592) (w 0x1762292c90104e2 0x2da2561c27704e6 0x13942b84b69973e 0x2a765cf8a9c9927)) (q (w 0x325628c83d30ac9 0x2e824ddc5931375 0x9cc14b4c9783e2 0x7e41204c9984da) (w 0x7e462f82409937 0x15e264ec3550b26 0x23ec4014579837a 0xa8c1914805900a))))) (q (q (q (q (w 0x1e742a887a891f7 0x32861518714993f 0x2c62651c3df0bd5 0xef43e34ca5843e) (w 0x15be1ef856e994f 0x2da2654c0710f8d 0x227461e4cab83ee 0x130c2198ca6913b)) (q (w 0x15444064ca78982 0x32be2a7880c995b 0x186c45485e51451 0x272a514c8170d06) (w 0x1c6a658c0df136a 0x12cc38f4cb3860e 0x8dc5bb4cb58e1e 0x187431a8c6a996f))) (q (q (w 0x32e621984c098d7 0x329c26084330dcd 0x15442a487c4994f 0x1cac5df8a568a93) (w 0x204c5d68a569977 0x329e6538cbb092e 0x1b9265dc13511a5 0xeee1e286d70776)) (q (w 0x1efc4e885530fe9 0x32f627a834309ee 0x1fba4c1c1351305 0x178c45d4cbf8a9a) (w 0x33062a886e29177 0x16bc202837508c5 0x87c11f4cc38b62 0x24d431486f2998b)))) (q (q (q (w 0x24d44a886f68c53 0x331e2a8870692a3 0x1bb2664c4870cc9 0x332e208852101a6) (w 0x1f92666c3bd0db5 0x3092667c41507be 0x13e45ff4c25801a 0x17946274bff89f6)) (q (w 0x1c4c244898099a3 0x3c006814a9303 0x33562a0856299a7 0x260a1e3c66b078d) (w 0xc4c5f6466b8912 0x267426249838bc6 0xe76030839c97db 0x2400681cf052d))) (q (q (w 0xd24253889299af 0x201a1a3c5e3068e 0x178c51d4caf995e 0x336e02b814a99b3) (w 0x33763558c2505ed 0x178c6128cd305ed 0x1254248866099bf 0x23243598ada892b)) (q (w 0x338617c88c88d67 0x338e3dc81370e35 0x1dd2672c5170b65 0x19d23e5c7cb01be) (w 0x1c0a549c5938a 0x1aac66f4ce7800a 0x240078c3699bf 0xc441898cdc986f)))))) (q (q (q (q (q (w 0x9c43554ce98bc6 0x33b609e876c99d7 0x335e2f286ab19ad 0x179410b820f0a0d) (w 0x1cdc25987b899df 0x33ce2f28c5e99e3 0x33d639884b30ee9 0x33de0d281ad0d95)) (q (w 0x1f1a650cca10e55 0x197a67cc7710546 0x33ee0068009001e 0x34004800f0cb9) (w 0x33fe0d2871a99fb 0x340612683df0ae1 0x340e32086bd1211 0x34162b082371631))) (q (q (w 0x341e40784870fc1 0x1e72684c24d15a1 0x7b45964d0b8aa2 0x1a943108168965b) (w 0x343e0c687189a1b 0x15824efc53f13bd 0x63438b4d11846e 0x345618b8bee9a27)) (q (w 0x203268bc13302c9 0x3466407880b097e 0x346e18b831503a9 0x347624488691565) (w 0x65e0c681970d95 0x1d2268fc1bb065d 0xc2c3bc407380e6 0x1de618a87789a43)))) (q (q (q (w 0xcc266bc00f19ad 0x2ad43664d238376 0x6344d34197832e 0x19762a6865c956b) (w 0x1c8265fccbf0f75 0x6344c04d258312 0xbcc45d814a9303 0x22ee66185da8297)) (q (w 0x349e0cc81930ded 0x34a60cc81ab0dd9 0x3c00680090eb1 0x64c0c686ea9a57) (w 0x1bb40cf870e9a5b 0x1fec67e4d2d9a5a 0x1be421f87c699fb 0x34ae3ee8d2a9a5f))) (q (q (w 0x1b22698c43f0f31 0x34bc1de86e7087e 0x1572699c4c10986 0x1b7c61b455d984a) (w 0x1bac0d486ca986f 0x67c67d45cf8b9e 0xc5c6244d35983a 0x34e624387c89a6f)) (q (w 0x34ee386843f1025 0x1eda698cd310de9 0x12c459b4c27984e 0x1f6259bc4b9172a) (w 0x12e448284b118c2 0x1be457b898498c3 0x1c6c24b87c89a7b 0x13042438bac9a7f))))) (q (q (q (q (w 0x10d45a54d41898a 0x35162a687449a87 0x350469984871a75 0x27064e0870e9a83) (w 0x33f2292cc0d0a49 0x351e6148cfd8a9a 0x1be46a4c19f0e35 0x1c240cf87289a97)) (q (w 0x352c6a7c54d1a9b 0x30740cf87229aa3 0x79468a4d359a6a 0x1e6c09e87e69a2b) (w 0x254c59d89e49aa7 0xda42358405068a 0x2cc05b842b084a 0x289414e80070016))) (q (q (w 0x7842c98bd49677 0x7d45d589e497ab 0x7d615a832b03c2 0x2fd6006800917e9) (w 0x1094215836908d5 0x2d065a0878c88d7 0x2f8e46f8be30b0d 0x35560ef851b1631)) (q (w 0x1e326abc5730bbd 0x5946178717026a 0x269c40e871e9ab3 0x33ee3918cfa9ab7) (w 0x35765d68497177d 0x357e38484350fa9 0x1c725cdcb9b0fa5 0x2b5a6b0c6eb086a)))) (q (q (q (w 0x34441974ad780ea 0x24c1b9803e9a23 0x163c5bd40938122 0x29ce2c58a7296f7) (w 0x332a56ac0ed15a9 0xd0c5ba4ccb8502 0x2166257885896eb 0x1aa242ac58d10a9)) (q (w 0x12fc68a46a9895e 0x2b5e2598ad69a2b 0x303a241c5bb0905 0x7840124c0f83c2) (w 0x23e653c88f8804b 0x2fba1b8c34306e1 0x13c434c4bef83ca 0x236003808c8d33))) (q (q (w 0x62278c4f10c45 0x77c61c4019831a 0x218625a88608c47 0x214a41fc4af107d) (w 0xd0c5d448538b26 0x26ce2c989b29753 0xe921b8c36f06e1 0x63433543a594f2)) (q (w 0x81e0d282068cd7 0x21e261cc18d1a39 0x197c0088663130e 0x13146ae84c0930f) (w 0x2dbe1a08b6e9a3b 0xfb41ff83451431 0x12243654a198736 0x8cc6124d5d8db6))))))) (q (q (q (q (q (q (w 0x1576355855c9ac7 0x158a6b2c137150d 0x176420584a7073e 0x359e2c988ca894f) (w 0x228c2ed8a5d1775 0x1dca6b4c1e90b6e 0x17ec16e4773855e 0x35b62a987ba9ad7)) (q (w 0x2d426b7c0cf134d 0xa3c1784b51855e 0x123438b428f8bc2 0x12641e74d718f1a) (w 0x63e0c786ca9ae7 0x1ca24d5c9ab0dd9 0x269a6bac745030e 0x266c26f4d77830e))) (q (q (w 0x26ac0c3818e9af3 0x136c22a8a0e831f 0x137c4a680229af7 0x3c0e78b268047) (w 0x1c1a4a6c009001a 0x13726bec7d30872 0x2eac2f34d7f893a 0xad419581e103e2)) (q (w 0x35b66b687ea9b03 0x218c3318433130d 0x4d40b0486390f6 0x36042c9880482c3) (w 0x74e12b81d2930f 0xd5440285931001 0x1e3a400c98704af 0x1eea4c3c78b0866)))) (q (q (q (w 0x10e43824d818a9a 0x32645d54d838fa2 0x36162c981f90bce 0x1c243a28d6f0e51) (w 0xa2c0b582ee9b0f 0x2c24119823d047e 0xcac15788f914f2 0x19946b64d89928a)) (q (w 0x15942dd850f120a 0x3314147808f0bce 0x23e453c8b090466 0x70c195829f055e) (w 0x20044a281851b12 0xcaa147ccaf172a 0xa3e1478665856e 0x347439083010f1d))) (q (q (w 0x1ad445486890b86 0x34762ba85a10d5e 0x3626407854f1011 0x6140da8caf1a3a) (w 0x154c47f4d1d972a 0x1adc31081651a7a 0x168c47488f111ff 0x15942878caf172a)) (q (w 0x1ac0c281c3011e 0x2dae5b587429b17 0x8cc11f8d1d1b15 0x23e453c8b090a6a) (w 0xa3c195829f055e 0xa3e4008665128a 0xa3a332c35518bd 0x5bc5f0428f993a))))) (q (q (q (q (w 0x2fac0f888fd047a 0x36220b7c32914f2 0x2c40b38bb70c32 0xa5429a80c9020a) (w 0x216c17182e70ac6 0x8f4035808f00f6 0x2fac0f888fd1756 0x6140b78a790386)) (q (w 0xc2c19482f91002 0x3944314105851e 0x2e7c171829516ce 0x29e45f581f1047a) (w 0x39619482f90376 0x4144f281f91755 0xca4400830b01ca 0x2f2447c40e5851e))) (q (q (w 0x5be4548a84820b 0xf230cc5530f91 0x8dc0824395872a 0x216e6c2893711f2) (w 0x2004147832901ca 0xa2c5f482ee81cb 0x87c11e823f03ee 0x25141958bc31612)) (q (w 0xa3e53c81c10372 0x2e7c1718be70529 0x2fac0f888fd047a 0x7040dc828f0652) (w 0x164c570428f94f2 0x8cc0418abd06aa 0xa5611e8241173e 0x23c42ba88ff0b41)))) (q (q (q (w 0x153c6c1486396d6 0x362465788631afa 0x7e4119823f00d6 0xa7c58482951796) (w 0x6144a2832b1786 0xa3c53c81c1037e 0xa5640080e50372 0xa3c14a832910b5)) (q (w 0x1cf2072c80101ca 0xa3e0cb86dd1a4a 0xa5626f8ba70255 0x39419882b504ad) (w 0x2e3c4b78c3084af 0x79c5d1832e90b7 0x39412b886390b6 0x1c946b7874081cb))) (q (q (w 0x95e3e887930e0a 0x23f63ea8d870f2d 0x23fe3f984330fb1 0x7e41978b9f15fd) (w 0x2bfe1098a9c950b 0x1c825b5cd750e11 0x78464b4ba3830e 0x2eae15a89b2974f)) (q (w 0xc045dbc13305b9 0x2f5e2468bd69793 0xd2a5f0c2b70661 0x126424d8be796ea) (w 0x30ac5d787c297d3 0x30ae0478564975f 0x2cea5d3c2b5174d 0x2b8404180ff0372)))))) (q (q (q (q (q (w 0xcbc047859506aa 0x358c10f822f0ac6 0x26cc15782b71612 0x8f41208b9f1756) (w 0x200453c8baf03f2 0x2ccc5e240e581ca 0xc3c5ff8805128a 0x66c3664ae181ca)) (q (w 0x63e0c789ab0e1e 0x17ba4d5c1f11539 0x1cda24ac49500da 0x10cc3f74b3b9a7a) (w 0x300a408c8110faa 0x261c3cc416182c2 0x30ec616873a9757 0x1d044d387249863))) (q (q (w 0x2e344d58b0898bf 0x2b844028b3314f2 0x2dbc23549ab81ca 0x20c14e81b9016e) (w 0xadc047835d01f2 0x220466a802d03b6 0x14345cf82411742 0x14640fc8b8d1612)) (q (w 0x1d3c0fa835509ee 0x164c40089e50c5a 0x3092072c0e51356 0x18411f41f5843e) (w 0x8c6118809280c3 0x34a439a446b847e 0x6a436a48019a4e 0x26ae03e89b08353)))) (q (q (q (w 0x26c614e80b71449 0x71a570c4890ce1 0x343c39a4c9780fa 0x6a60d486f6993b) (w 0x10cc63485950849 0x2ba44604d0f885a 0x207c2ac48c18282 0x156634686870caa)) (q (w 0x13142ad85570ec5 0x66438745578ab2 0x4822accc9d034a 0x21022adc125124e) (w 0x153c3e0476380fe 0x1dc11f454f8f86 0x1f061ef8c9280ef 0x177a420ca5912a5))) (q (q (w 0x97612e827104da 0xfea493c1f10479 0x2a6a4a9ca790baa 0xdb40934a5984e2) (w 0x2c5e64a9b86d2 0x324e02e823e95d3 0x230264ec3010be9 0x1b22460c411028a)) (q (w 0x197a68ec1ad0356 0x68c36a4d25834a 0xb7267bccf70e32 0x194c32383230ed2) (w 0x289401482408ed3 0x34a62f380070b76 0xf626bac5b714b9 0x3e45624d8386e2))))) (q (q (q (q (w 0xe844bb4ac58b2a 0x170a4bbc44912b6 0x332c647486f90de 0x332e0d086c8991f) (w 0x26aa03cc0fd00f1 0x10e437c4d8581da 0x6740d386ca9b0f 0x332e66586ea9b17)) (q (w 0xcc26c6c3070d7d 0x6cc26d4d8f841e 0x15fc16685b29b23 0x15fe49e88ad0a2e) (w 0x243a6c9c1b909b5 0x3656198832f05aa 0x3126cbc7fb0695 0x3666091812904ea))) (q (q (w 0x1c5a665cd8b1995 0x1dba6c5c6f5033a 0x1534405495192a2 0x158a6cec5491b37) (w 0xa42144d9f9782 0x62c3654da1805a 0x4f42384da3832a 0x369e40e86791b4b)) (q (w 0x36a639d818b0e3d 0x1c6437b81870e69 0x36b60c886ea9b57 0x1b726d7c2a51575) (w 0x69e68e86ff034e 0x2782622cc450fc1 0x1aea434c3bd10d2 0x36743e146bb873e)))) (q (q (q (w 0x36b268ec54913c3 0xf4426f4dad8316 0xf440de84de9b63 0x1c840c5873c9b67) (w 0x58a2acc5590f46 0xcfc41348919122 0xaa615485ec904f 0x1e8a2f6cd6b0d19)) (q (w 0x420d3c1a70352 0x7046d841a98312 0x111e223887e9ad7 0x1c3a67fccff0f39) (w 0x36ac6d686ed033a 0x32ce65987c89b57 0x36b638d81870df1 0x1cda6d8c135148d))) (q (q (w 0x36126dac71b13da 0x7ec5474d85896a 0x36e622584de9b6f 0x36ee1ad81fb0a19) (w 0x36f619182f91625 0x36fe1ff8405138d 0x37061e881b709bd 0x370e38781a10d99)) (q (w 0x1a5a67fccff0f75 0x6643a3462b8c56 0x325c0c146978fe2 0x368c6e14c9782fa) (w 0x61426f83d51b47 0x271c6df89fc9b87 0x25264a487c6938f 0x1f244fec551101d)))))))) (q (q (q (q (q (q (q (w 0x2f5c324869a9b7f 0x2f5e68182dc8c93 0x27261d883a71391 0x1a0c0b283ab0985) (w 0x11cc33f86770c42 0x3e40e849c99392 0x3e62ca829d1692 0xa7414f82491231)) (q (w 0x29d20e8c1f91592 0x2ddc63185170a82 0x29d60148c069233 0x271a5a4c55f12bd) (w 0x323c39849c792c6 0x225c20c45218a42 0x1dc457e8736912f 0xac0ff4c078f6e))) (q (q (w 0x340e4398a7a991f 0x37162f284d10b61 0x371e16382c11611 0x31de11e8c77047d) (w 0x1f243dc83df1b69 0x20746234db58f6e 0x334c66e4c4782c6 0xc3c1608a3a99a7)) (q (w 0x7d251dcb730b72 0x2dfc51d82c11162 0x59a0facb73061e 0x16e45974a3b80e2) (w 0x339413b8588965f 0x12745094b7f927a 0x33762dc885c9427 0x277a6e4c2770599)))) (q (q (q (w 0xa7c4d949df8792 0x37366db8bdc9b97 0x2b126e7c3a509bd 0x2e646314ac58962) (w 0x28c32c4b998566 0x27432c40a387e6 0x2740b143f387f2 0x8fa04ec0cb0222)) (q (w 0x23bc09140cb80fe 0x116c6b543f989b6 0x108c2c8835e8cb3 0x266c2704dd193ee) (w 0x6c40be41bd837a 0xc8c101872e89c3 0xadc4e14203864e 0x270e53187a08e5f))) (q (q (w 0xe6a6e9c5930a19 0x2c62dd81490162 0x300c2ba889b12cd 0xfb61a283ec9137) (w 0x60a4b3c1f91ba5 0xac414c4b5396a6 0x52425b4dd58bca 0x225c0b44dd7827e)) (q (w 0xa2459684189bb3 0x2cb62f28635112a 0xd341a8850b0fd5 0x4cc658450b8bca) (w 0x148c2bd47eb849a 0x13242678b488af7 0x15ee2f285e30af6 0x11d25a4c2730bb5))))) (q (q (q (q (w 0x162c2264ddb8cf2 0x163c5244ddd8a2e 0x340048bd89493 0x233c096847097b3) (w 0x8bc2ef4ddf85e6 0x162c5294de18a82 0x4d46ed871294a7 0x376e2db805e8e27)) (q (w 0x378e2ef85a7108d 0x286a314c62912a1 0x2d9426e4951893a 0x37046484de5836e) (w 0x3140914dc1836e 0x21b64368c90818b 0x22b24f5c58b13d5 0x15045bb48ad86aa))) (q (q (w 0x15f44568c291923 0x228c60f4de7927a 0x1e3c35c8720983f 0x311c3c64de98f46) (w 0x122439d4d5b9ab6 0x379e6f38bae9bd7 0x1c6a6e0c4af1b81 0xd9c2824ded8316)) (q (w 0x7041984def93a2 0x36d633e8db49be3 0x27726f9ccf90f39 0x33cc12049dd8872) (w 0x2c962f18b249beb 0x28ea6fbc30b0655 0x23c26fcc6eb019e 0x133452c8dfb9812)))) (q (q (q (w 0x1dce15785e30ee6 0xcb43248dc50fad 0x94413682710f16 0x37ec38e82af0492) (w 0x12dc15787730fb2 0x37ba3b9c46d02be 0x14e45f54dfb86aa 0x146c2b24dfd865e)) (q (w 0xd041b780c49bff 0xdbe139887c818b 0x21f610f830d1625 0x16ca1aec02d06b9) (w 0x2c526e4c5ad1b92 0x323c11e4e01996e 0x2dc12d4c8f847e 0x36ce22d8db29c07))) (q (q (w 0x25aa702c57910fe 0x381e2dc8c050466 0x285e43f84a3142d 0xd72105c20b0be1) (w 0x37fc120850906ce 0x2c622f8c51b03e6 0x2bea62bc56118ae 0x329462b49399272)) (q (w 0x9044c6835c98af 0xd7658484e911aa 0x17d2274c2bf0655 0x1e043bb88a5092e) (w 0x2f7a46ac7150f06 0x1dd43b8877d07be 0x24bc2cd8ada931b 0x19fc31c80df15ea)))))) (q (q (q (q (q (w 0xf7c33d86a1112a 0x20e641c87a08b37 0x329621784310cc1 0x2eba4a5c6ad1295) (w 0x2abc2624dff8b22 0x9a448f4aaf886a 0x44410480150452 0x59c0898327013a)) (q (w 0x91412382a8802b 0x58204ec3250646 0x164c4504161819e 0x9a60c586b88453) (w 0xc8a154c1f91009 0x206c1914015802a 0x206e148823c864b 0x2082450ca7714f9))) (q (q (w 0x36a43d0482187be 0x203c2468726923f 0x1e64151878494ef 0x36a609a872694fb) (w 0x20e63c6891f1071 0x247e669830b1909 0x3392669cd270f45 0x163c0724ce58b16)) (q (w 0x22a429682da9a4f 0xd64284452d8c86 0x382615c833086b3 0xd2705c8751791) (w 0x2fac5e240358412 0x2f161578df68413 0x22e410f830d18a1 0x153436b4c518bc6)))) (q (q (q (w 0x105c447892e9bef 0x10e4707c0d31c1b 0x2f240998c709c23 0x31c60698aae9793) (w 0x384e3c6878f0dea 0x1a270ac3b3082d 0x25404b805180a2 0xcee056833a9c2f)) (q (w 0x29b2059c0b319b5 0x2932536c2a10322 0xe9266dc0df112e 0x163c45043a5902a) (w 0x179c17582429143 0xa3465581d29c33 0x260e4c18d1c9957 0x1bfc39e819119a5))) (q (q (w 0x10d436448019002 0x30041498e1899a7 0x32ac0e9858f051a 0x1e7e4e1879e83a7) (w 0xa4c0e982230479 0xa4e6af87ee83a7 0xefe1dd83bf0fdd 0x19e00280670125)) (q (w 0x148e15d85231141 0xaec29185250535 0x74c128858f0d56 0x2ffc4a286aa8a47) (w 0x14966288251061e 0xb8c4938a7917d5 0x1fe2171c32b1a3a 0x1ab4363856d09ca))))) (q (q (q (q (w 0x141c21f87f50b42 0x2f6c3ff8c1d09ee 0xad435581d50b56 0xb8c14f828b056e) (w 0x314412882490bca 0x2b7429142518a4a 0x149412885990572 0x335a128c5e518a2)) (q (w 0xa2e45c8bc503e2 0x166415c8b7b15ba 0xa5a171c2510bca 0xa2e12885e50516) (w 0x22e40f181051009 0x302427d84f91062 0x41617182510516 0x1fd453c854b0ff5))) (q (q (w 0x94627a84f710a6 0x94415a8c510411 0x2e342c24105820a 0x2da2104c5e30bb2) (w 0x1fea128c1f1056a 0x2c24145ca790a9a 0x1efc18b831505c7 0xc5c18a82511612)) (q (w 0x2e9c58442098412 0x13e42f28317062a 0x13d633887e289cb 0x13e44a28b8d1611) (w 0x1396104810509ca 0x1e22291c5411009 0x148a292c7970a9a 0x82610484e516e2)))) (q (q (q (w 0x2cdc6b7882d15f5 0x63425887d70e16 0x13963f284b30e8e 0x1b9c27281bb17c1) (w 0x125c099818d10d2 0x1f943e384b30e8e 0x21a43e344e58e56 0x13943958137090e)) (q (w 0x4143cc82091026 0x1e42291c6e7030a 0x12d40d887d7172a 0x1cac27285230e8e) (w 0x82440981050f32 0x15a45024523830a 0x161618084871aca 0x1e5e3a389c90f8d))) (q (q (w 0x121c0c28523036a 0x204c272872b026e 0x148e08287990412 0x4dc40984870f2d) (w 0x1e5e08287990e56 0x1e5c25a8be11729 0x2bec2c285ec8f2f 0x4dc40983010f2e)) (q (w 0x161608287990e56 0x1b9c3a382b7154d 0x67c0d1818d0e16 0x139439585230b0a) (w 0x82408287991026 0x148e0c28be089cb 0x1f41978c6f154d 0x61429185cf1a5a))))))) (q (q (q (q (q (q (w 0x16162f28ba68a47 0xa2e584828b1851 0x12d43db45ed8b0a 0x1dce3b987388f2f) (w 0x1f5e15783611119 0x3ac196826d1ba9 0x1dca3fac2af0362 0x1f5c3fa8c3b1616)) (q (w 0x1e44396477389ca 0x1f2409e89c88f23 0x1e443ec84b50e92 0xd8414c47919a76) (w 0x179440e80c90fb3 0x13043468621055e 0x238c1b08c088fff 0x34ba416c7ff055e))) (q (q (w 0x10fc376813d1392 0x20b63b984e5105a 0x12d45c48c9d0e39 0x1c763b984e5105a) (w 0x30240b8885b1009 0x328a416c5e50532 0x20b6157882d0492 0x19dc34685fb1381)) (q (w 0x130434288a90d06 0x1ffc34186c7105a 0x1e4438e84330982 0x139429185ed0ee6) (w 0x11b448281050412 0x25fc278471d8412 0x1e24106838f0a22 0x2c8c2ce85c10612)))) (q (q (q (w 0x11cc2ba85f507ba 0x98438b89ed026a 0x19dc3a687870bda 0x207c34288a90d06) (w 0x1e6c24384c10d0e 0x82427285230e3a 0x8340e6438f820a 0x26b42b580a101a2)) (q (w 0x298c4b4859d0612 0x19b42ba85f507be 0x1a1c40f86830d8e 0x1bd402084870982) (w 0x1fd407d878b0e2e 0xe3c39984b501ea 0x9840f485850bca 0x139429185ed055e))) (q (q (w 0x414104871d0f36 0x34c43eb8baa81a3 0x4142f6871d01a2 0x3d60828a4a81a3) (w 0xaa207dc1b10661 0x8bc11b823d1796 0x20120e6c1e7065e 0x8fc0fc82331796)) (q (w 0x7340b9820d8482 0x79c10641cd83ce 0x158c5b88bae841b 0x205c34184c3076a) (w 0x347403588e91076 0x3d44a3820d039a 0x824236852301a2 0x23e440240d1820a))))) (q (q (q (q (w 0x4142c2832b046e 0x18842a9825681eb 0x2c8c4a484c10d1a 0x10cc07a829f056e) (w 0x311425884b30a46 0x23c4082820909ca 0x347207acc450962 0x168c28781cd8ac2)) (q (w 0x2cdc2608687103e 0x7e45b4829f056e 0x148c27280f516e2 0xeea07ac1050412) (w 0x1a1c26283b50ac6 0x212428785a3103e 0x2da414f807b005a 0x12c46e6407b83f2))) (q (q (w 0x2dc403d8083128e 0xcbc0b985e5173e 0x7e4120823d045e 0x2da415b8b370a46) (w 0x82407a8baf03f2 0x1ee27280d1020a 0x8f407ac1f9175d 0x2e1c03d8a21045e)) (q (w 0x106c0b884b680f7 0x179448089e310b6 0x26cc6b6420980f6 0x1ec12885ab055e) (w 0xabc2f287d8841b 0xaa62198afa84af 0x205c514868309ca 0x1c9462f87d1092e)))) (q (q (q (w 0x83408287931012 0xe3e57b81628613 0x205c3418afb0e35 0x10cc2a98cf1071e) (w 0x3440c288f10c32 0xc24106810509ca 0x5c45c6832b05f2 0xabc0c282570192)) (q (w 0x1f2469f8a28871f 0x23c42a98cf11a7a 0x278c08c820908da 0x8340828309071e) (w 0x61412b81710192 0x179464c82f9171a 0x466157832b04f6 0x3443f38b370be9))) (q (q (w 0x3cc63089e309ca 0x46420884b10836 0x2e3419582f904f6 0x61412b82af041a) (w 0xabc19882af1366 0x2b741288cd68233 0x8262f285990572 0x82406885851a55)) (q (w 0x83403d81050962 0x32f458440d18232 0x1ec08285e50b0a 0x25ba03dc0d10232) (w 0x313c63a40d1830a 0x83c4888c24820b 0x240c1e784628233 0x318c6728997080e)))))) (q (q (q (q (q (w 0x34c20b420994f2 0x371c195420d886a 0x16e40fa4257843e 0xc262f28d2683eb) (w 0x153a1c7ce0b134d 0x101e07282b91366 0xae615c89b3175d 0x1f1c20dc99f0df1)) (q (w 0x1c6c6e281bf091a 0x25bc5e1827b0f92 0x12b43db82af171a 0x1e2425587b9027a) (w 0x118e20384af0e6e 0xcc43e382b70835 0x12b43db84d31c12 0x12bc39b8789027a))) (q (q (w 0x1ee438d87c9091a 0xade203807b0956 0x61469e816f0c35 0x14d411b832f0e5e) (w 0x1f2424682b70ac6 0x1ee43c484af0e6e 0x1c6c25687b70956 0x17720b7c40700f6)) (q (w 0xc5c5998541142e 0x1efc2f1816f097e 0x30a20b7c40700f6 0x1ec231816f04a2) (w 0xa6a0b7cd1d080e 0x2f1461441d383a6 0x31440b742b782de 0x94415b416f880e)))) (q (q (q (w 0x2cba0b7c40702de 0x256c5c042b783ca 0x74c14b4407893a 0x162c52041d38b1e) (w 0x106e2c6861e852f 0x2032231c33b0305 0x13e46b144e58866 0x1cd40c486d489e3)) (q (w 0x36ea288cda30e32 0x16e44a745238b22 0x16162dd89928a9f 0x2b122f6c4a11ae9) (w 0x8840654619800e 0x8862558d7e8197 0x2afa30fc58b16fd 0x2c058471d8b72))) (q (q (w 0x1cbe2c78b988163 0x19a1d2ca790749 0x2dac47e406783be 0x7de0fb8d288e9b) (w 0x37923b9c58b1231 0x72c10e4787895e 0x1e2e2568bb8843b 0x3842105c4ef0415)) (q (w 0xdcc0624791854a 0x1e4e29f8de2818b 0x28a3e8c0ed1ba1 0x12b420340a3866e) (w 0x101e0ef846a866f 0x2542235c58b0afd 0x724101457f8b6e 0x1f5e1898e068407))))) (q (q (q (q (w 0x1dca2bdc1e30af5 0x61c0b0477383ca 0x1f4625a87d082c3 0x15fa3ecc4d512ed) (w 0x12b44e3457f8956 0x1f5e0f287d68feb 0x220e8c59303a1 0x2c623ffc2c5057e)) (q (w 0x10cc591482d8a2e 0x20ee2558b809063 0xcda199c4ff0665 0x4dc390433787c6) (w 0x1ee03d80e489ff 0x283c1e483fd16f1 0x88425585b71126 0x1ec25580e49093))) (q (q (w 0x1ec0dc88e690b7 0x2fc4382486982de 0x202439287df100e 0xabc4d9480791e2) (w 0x216c40382511612 0xc2465e8869037e 0x3940b78553095a 0x7e46cf425180f6)) (q (w 0x9446288d9d1006 0x39426985510aa6 0x3072128c07b02de 0x1d5c6958cfb02c2) (w 0xc3c47b80ae82c3 0x2e340b082b5128a 0x134c6568d9d1a2a 0x39418485e3095a)))) (q (q (q (w 0x1ec0df885b02de 0x2262057c25110d2 0x1b6421c80cf0766 0x1b9c0c280e5095a) (w 0x1b2c09a81bf0d92 0x5bc05780710db6 0x1ec0e0885b10d2 0x30dc038864a80f7)) (q (w 0x3964a1832e815f 0x5861878bff0ab9 0x5ba128c07b10c5 0x14ea0b7c25119fa) (w 0x2e3c0b742af80f6 0x5be03d8b51055e 0x5bc03d8a851009 0x32dc416407b84a2))) (q (q (w 0x1ee15c807a82df 0x9466968ba30dfd 0x31144e485511b51 0xad652c86aa855f) (w 0x1c9a15cc18d0e4d 0xae415783098912 0xabe5c38551188a 0x49c09281bb0079)) (q (w 0x143401784268573 0x4f43c4435b86b6 0x2f7a286c7370f72 0x29142eb455d827a) (w 0x30b44c78c2e8db3 0x1c00580828eaf 0x1a5e34b87ac900f 0x52a404ca7d0ed9)))))))))) (q (q (q (q (q (q (w 0xd9c1eb414b8bc6 0x2f1c51d86dc905b 0x1c5c183879a90b7 0x34e43dc486391d6) (w 0x75e13181d690d3 0x22360a281410ea1 0x93423a887305c1 0x231c17048a187be)) (q (w 0x239e01d8a1c918f 0x23ae202881514dd 0x1c843d181a10db9 0x34b439e48f199ee) (w 0x145c4758a2c91ef 0x240661d890c91fb 0x21ce53d88731191 0x245a324c24d0c91))) (q (q (w 0x15942b1850f0a6a 0x245e1ef86ce921b 0x1b023b2c6790ec9 0x6a432f491987be) (w 0x220429c8b088353 0x385a493c32f062a 0x249c60e8b65042a 0xcbc6f88881062a)) (q (w 0x3212493c4a50946 0x239c43f4945862a 0x7840f182c51336 0x1b5a473c4a50946) (w 0x1c924a7c6e10aa6 0x154c3a049518aa6 0x1cda3a0c9510312 0x253c3a0871b0312)))) (q (q (q (w 0x1dd43f5873a8e83 0x2546151877c929f 0x36424bbc2fd0e4d 0x6fc440497f895e) (w 0x9bc061814a931f 0x2eba4c9ca1d0256 0x1ee42a687e3142e 0x1424cfc4ab0fba)) (q (w 0x319c04a80970a82 0x4a413a812280a3 0x1c3c5c18732812f 0x32ea4d3c677090a) (w 0x154439349c18cee 0x52a4e3c71b1387 0x14468e414b8676 0x14626684cb094a))) (q (q (w 0x2ce17a80b305e1 0x264a4f1ccbd10fd 0x264e0958a1d04f2 0xbca0a5c5e30295) (w 0x48c04b826f11de 0x2d9c08448ef8bc6 0x23bc19d814b051a 0x35120a5c9930bc6)) (q (w 0x1cdc0a585d50ac6 0xc8c05d88668297 0xbf4326860f02b2 0x52c39989a7026e) (w 0x12b439c870f0e6a 0x132c25184850956 0x14444cf84c9099a 0x42205dc4af00a2))))) (q (q (q (q (w 0x30c5d78b671366 0x128c0958129143a 0x12b425784c9099a 0x8cc2b18d1c8297) (w 0x90411f820f17ea 0x178c45882750996 0xa3613a823f18fa 0x1c543b786b90ed9)) (q (w 0xa7c0f68291187a 0x205c31a864d0482 0x48c0648c470c3a 0x12b4634814b051a) (w 0x14444cf84c9099a 0x52e05d84af00a2 0x32404b80af1851 0x271c09a8ab302c6))) (q (q (w 0x9041078511102e 0x13244c9823f043e 0x12bc25584a3099a 0x267c02880bb0296) (w 0x23bc5f28118815f 0x2ee4c985e317fe 0xbe41398323162d 0x88c057864d0176)) (q (w 0x90411f820f043e 0x12ac0a58993053e 0x144426484cd0946 0x2eba057c4af00a2) (w 0x424095826f1816 0x2bc4038d990052 0x128c26684c900a2 0x16440d84ad095e)))) (q (q (q (w 0x366401481090106 0x12b402880af100e 0x12bc26484cd0946 0x4d461d87168053) (w 0x1b4c038891880a3 0x1e9443f40af8f12 0x466391887e8177 0x52e26585651a39)) (q (w 0x17944f1802906f2 0x179465e4029895a 0x12bc474426f895a 0x1ffc0848d98851b) (w 0x236c440807b001e 0x12b4257814b06f2 0x239c4a284c90946 0xa643f84cd0052))) (q (q (w 0x42661680510f19 0x1cca014c26f0051 0xcbc152891d1202 0x12143258b5d0e8e) (w 0x1ec39886ed0e76 0x1ccc6ef866e8297 0x10e41ef890114c6 0xa7c160826b0e8e)) (q (w 0x1cc40a58315065a 0x12142f1873b0dda 0x52e03d852118d2 0x58c4ee8927031d) (w 0x19fc33d8621112a 0x1484634848508e2 0xa4440814b00f6 0x12ac25184a5099a)))))) (q (q (q (q (q (w 0x31a41ef84af095a 0x13344b74291895a 0x13260c38da68677 0x1756395870b0f32) (w 0x2474152894f0f19 0x2d740c3832f0fca 0x1c7c3ba8d2b0dfa 0x385a307c07b18d2)) (q (w 0xf7c2ea40398072 0xcbc48e80510522 0x31a424281e316ba 0xcec307807b0a42) (w 0x133401488810296 0x12b425584a3094a 0xf7c2644051895e 0x58460e8cfb0c02))) (q (q (w 0x52c19d860f00a2 0x1ec63485211102 0x121425584ad095e 0xa426684a50946) (w 0x52e4d4816280a3 0xf7c0a58135138d 0x36ac24284ad18d2 0x14601484af00a2)) (q (w 0x29aa148c4ad18d1 0xa40288291019e 0x12ac62284af11d2 0x1462558c448053) (w 0xeb468e8de70f8d 0x300c23a8419085a 0x1dd2148c3df14c6 0xa7c15087df1366)))) (q (q (q (w 0xa443dc88390aa6 0x225430d88cf019e 0x261440b864d0c3a 0x12ac08484ad18d2) (w 0xa4219dc4af1b56 0x225430d88cf019e 0x12b463489850c3a 0x42419d87a10523)) (q (w 0x29ac2578dab0956 0x2ebc2f88c228677 0x12b42a88d1d06aa 0x2ebc5ea87708993) (w 0x1ee461486b31656 0x12b463484ab0992 0x178c01485db0ae6 0x2ebc60587708993))) (q (q (w 0x296425587b90d66 0x1df2266c0290bc6 0x1f845d786b31816 0x296413b84cd0aa2) (w 0x12b463484ab0992 0x178c01485db0ae6 0x15444bb8c9e8993 0x1c6c17e879c899b)) (q (w 0x42426484cd0bab 0x132652584af0956 0x177426485411a39 0x19a2264c0290bc6) (w 0x37406b80490a66 0x356416f8475071a 0x190433b89c11ab6 0x1c6c0c58753102e))))) (q (q (q (q (w 0x3392024c7b907be 0xa7c4d98cf908ba 0x1243268269175e 0x12b4634871b1a3a) (w 0x12625784ab0212 0x23241268b2d0c89 0x3bc593426981be 0x62c3be81f903a2)) (q (w 0x31141ef872704d2 0x31a42f28baf06aa 0x12b4024855105f2 0xcec25784ab0212) (w 0x327c52584c905f2 0x2a841ae85648093 0x77c0f08baf0a36 0x6f61ea81bc81df))) (q (q (w 0x252a024c0490519 0xa943e342698872 0x36b437c84bf0fd6 0x1c6c68e87890ee2) (w 0x12403d84ad18d2 0x20d4464433b851a 0x18d430d8643125e 0x300c3c0435d8c3a)) (q (w 0x225403d835d0eea 0x13266bb838d8c3a 0x1e4423a83af02d1 0x1c541ef838d0b36) (w 0x1ec264871f0e56 0x166c2ae87068993 0x1bf4379870b07be 0xa340848c690992)))) (q (q (w 0x12bc03d85210956 0x12fc608833b095a 0xebc38944c98092 0xf7c0c38a651372) (w 0x1e3438b8b7d0eda 0x31a425f84c90dea 0xa34084807b095a 0x304419d84ab095e)) (w 0x3af8092 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,193138594659002634868287946758),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(12,2535548817783202240660741470543901),(15,144296673199045706213600313230392679481376),(17,557140120736011962995505766540),(18,57128423450335020332531856),(20,139103322235101),(26,9740205157030922625030),(28,64080743203938902759178385),(36,1139534415749710010),(39,12618009843415447429145),(40,15101321306),(42,770203506942501000),(47,9224371956933029675212),(48,13624262795),(51,6383294109016499798155),(57,1135030262003892257),(59,11409694859),(60,8191322730618527293575),(61,1581239),(70,621511189427015803494387097747),(73,50780788066544879878111366),(75,7969808679346279465096),(77,106115490029747),(78,7870367244415686452791706793541649),(81,2028471242300489109506482273075206),(87,3772884740819176438776301409787930),(88,999919526350086291),(89,75565907353110006476292239),(93,9335065932722649694272),(94,136125575894832257351907518491613175422997),(98,63173790476717909743943826),(101,11611136139),(104,12953493537),(114,106114483224718),(119,1108018014786863273),(122,1499303),(124,7932924208294927843466),(125,106115221414041),(130,616568496804060427642066960529),(132,981886983951605787),(134,58654213782778251633642296189116481565),(140,1139534415615557660),(165,27808651527870649867649046),(176,9334921798841533825192),(183,1135044011470151869),(199,86871620321313),(203,86871083065377),(211,1008911879848984609),(212,5387097863744825597983),(222,72846193360509895460462737),(230,1933544),(231,91819019944070),(232,571983612040409045366091284506),(233,1121499123901980838),(234,124806650757288),(235,1000293334364073784938147889181),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(250,1139547607875936438),(251,1108007568822165639),(255,1035927981128999046),(257,1012731670813146649329471381536),(259,4612122915974116999197),(260,9187564043225508806808),(261,277330306866150144393750085666),(262,12618009843414642122777),(264,109962371203209),(270,32040223802813787805122570),(272,1139534415481405600),(274,102266125508746),(276,127005875388566),(277,29319845736440270485192730),(280,428378941370356768791719952518),(284,71335035919336430130815115),(296,1008893188150403103),(297,9076626847213997572243),(299,9187505475537887256747),(300,102266796671155),(301,100067639189650),(302,9335115471767855325330),(303,102266796662930),(307,14020088496554242416693),(308,124528251687765581784162329),(311,15369773279),(325,12081004712),(326,15101321246),(327,123155906691105),(328,626465670183413444024851447833),(329,8855446079355061403737),(330,37389040611228483354066910387989774470),(331,136904701657257),(339,11806208973589042167833),(340,106390084357094681826557981),(343,123159932690463),(346,76473782489603823409397928),(347,1139513522277163178),(348,4381495708741934918596408827347078),(360,1116998273120780440),(362,1116994424628682904),(369,98967590600783),(381,1126002723327918234),(388,58280626593883),(402,19647258430245742634549270),(409,98531328466168114862940166),(410,16617195862012337906097615151594356742),(411,626470506071762928445400178892),(412,9261233907786281304210),(413,9335065933821221470286),(414,14794739153262386675778),(419,1139536614840328410),(426,227),(428,8560329705973458714759),(429,74357461319994025528934535),(430,10589300325476649353238),(432,12953493683),(437,1108012517094400166),(439,1121531562716274869),(440,1135044011805515977),(445,14942159955973048975366),(449,12175328513094859710474),(450,8302021236950171861131),(454,5821665640401092964344557912399894),(455,37781108803955435071840278),(458,1085459878837821574),(461,9224371956382669422730),(462,15906463915),(465,6346400617020588638344),(466,16175046873),(471,9335137992517254332585),(476,12987052816778052313120),(477,131951059804241),(479,131956428898385),(482,131947905556497),(483,118478862757740625932124176),(486,1085492868750647441),(487,1085492869623087313),(502,117661905821842),(505,16617236399593237087901235419493253126),(506,112443752373287389384572978),(507,16107618358),(508,4564091871487704361947860422541448),(509,9335137998564904116443),(515,6383294109016499798150),(521,1540281106246066246),(525,1121530462063755417),(545,1121521666105204940),(546,9076798001594171072659),(547,9335079445721964552407),(550,9076843046387410739414),(551,64987179116067311202762888),(553,75264524628598619127906464),(555,1121521666105114777),(556,76473745596118427655340192),(561,619037121962496781635378372750),(562,1117015867454570648),(563,74961702850856956909060248),(564,819754099772031030),(565,5050916748232006472816148891484312),(572,14832787611),(573,16926990841650492131688462),(577,8191340768108727459987),(586,1115169304938632429110081844723050369817632774),(595,626473226634521949622574465212),(596,138553297944777),(607,139104932995265),(611,2535600817008393658009086796701713),(624,8191223650876633850006),(626,1116950988214444119),(627,1139544861244612796),(628,106115490029721),(629,136355079839911),(632,130304208887976),(634,4868318080587031359486662940033046),(639,1008859099196514331),(645,574471886302310373981977960519),(646,981886983951990811),(648,105563720646689),(649,819708464737247286),(650,931039717331005828323848421448),(656,963870386419859479),(657,127008761372807),(658,16107651130),(659,1117020816129196200),(660,1117024664621220008),(662,126035128903319903525101618),(668,106114214789273),(669,106115422855328),(670,13429734148749316948012),(673,138554573168812),(674,76473708756653132450570412),(675,138554371711148),(676,1966187),(679,1139544860908855483),(683,36574175444400737622622240),(684,123158188507169),(685,455612715245090992391564951686),(686,104576031409769848825667615),(687,626473226929692370600772370637),(695,1666395639909113906),(699,1693419986251063352),(700,8412728729588269785233),(701,9335174030110500839593),(703,9335065931624077754572),(705,138555110105300),(706,986391685037965471),(707,136355885252788),(708,138554908500148),(717,104878779373510317423648799),(725,1008905284121591904),(730,5387097863744826122273),(743,83572548182049),(746,105558351257659),(756,14351864145614343323654),(757,1666400589724663858),(758,1139547061341610189),(759,15089733908562725388294),(760,1085494518957654185),(761,15089887040847405711394),(762,37783396411922746716946464),(763,37783396411922744837865497),(764,3514655),(765,3547451),(766,227064385798226),(767,3285257),(768,837768498281513018),(771,3318037),(772,3350805),(773,3514649),(774,3547417),(776,3416349),(778,3514653),(779,3547421),(780,1035948325248360595),(783,9298280541963484332243),(784,3547423),(785,1035927981464371334),(786,14499591248083033849922),(787,3187015),(788,1116998272919207993),(789,2990435),(790,139104731513019),(791,5050916748228279694518374927654944),(792,2892087),(794,3449143),(796,3547447),(799,3350841),(800,3383611),(801,3416379),(804,4612231004014038671389),(805,810742502202261534),(810,3547457),(811,14942313105852063088706),(812,8302034742800446333073),(813,1035908187906162790),(814,1080944184179867727),(815,80273610948636),(816,15052993570294320398402),(817,1116972981198831736),(818,1108012516288807055),(819,3187019),(821,3579078226246335963158),(822,3383639),(824,29319845736440270485192726),(825,3514711),(827,3383643),(828,2842911),(830,3514715),(832,80273610948714),(836,3514721),(837,3579064710499651502097),(839,3579060201952221806617),(840,1010270902270517678032560750642),(841,262474119589653374185372729350),(843,9150593972440189042721),(844,277331515939597768003812868140),(845,11585118278274758623261),(846,4990037330259762480084607338872967),(847,3416435),(848,3449203),(852,1085491220019667089),(853,1026919683100868776),(856,138554371571884),(860,11806208973589243494429),(861,16175046861),(863,37783396389389903294038048),(864,27808651527870649867649038),(867,3383667),(871,4464634531228745654297),(876,1139548161054572717),(888,684627416971264024),(905,225331384312115152915699851293),(910,1130540411842420905),(919,9187564043223428407462),(928,126454441574433),(933,819735405792378934),(934,86447051503473952019382384),(935,1139548710609158337),(936,864771402066083904),(938,80273610948686),(939,65888671044021605074460686),(940,981864992377716826),(942,67706967152371988312326240),(943,931024605758134528723592339478),(945,968374535870169227),(946,12802450262551355957273),(948,8681480432176133911903036615426074),(949,7121285487298574753916),(953,1121528813870055597),(956,1139516820744831129),(963,8412728728488221335697),(965,8412728725739174199456),(969,76473745654662473696518332),(971,122606217510990),(975,103371201321342811081539606),(979,15436611648),(992,13651072556336153288754),(997,8043744286519219970071),(998,103371422700298189270614038),(999,14315123807345938333762),(1000,65289927305007554123473030),(1003,9335169496821374828717),(1004,76473782489606574738956497),(1013,26296313544650700127199261),(1018,609136020975763665466160767176),(1023,8412584594056007590023),(1024,1008911880251703329),(1026,1966310),(1027,86871284777103),(1028,9150449853955188408377),(1032,9150666047630171045977),(1034,125359158403281),(1035,3383583),(1036,2629919),(1038,10551947470165694996502),(1039,3449209),(1040,10588976083897812246553),(1041,1026940026482163865),(1042,26599578134303431016497166),(1043,123160135155913),(1044,36574286124865180886564896),(1045,12986944725439260139551),(1046,1008921229187932304),(1047,1697889498870243350),(1048,36574286124867380379582496),(1049,2892091),(1050,12952510521),(1051,1080983764853334109),(1053,72846193360509896467611860),(1054,86441775180659589822799886),(1055,123705729663121),(1056,609136020754371208081289920646),(1057,11437526296992653131814),(1058,4612231004015582208029),(1059,16175136973),(1060,76473450434699700440080544),(1061,10551974489564368805902),(1062,1139548161054187691),(1063,2629947),(1064,309514328670813196232205615135),(1065,127558852821175),(1066,1121523864993988761),(1067,16107421726),(1068,1013424278857834649),(1069,708169407630230618701450911766),(1070,137454457438423),(1071,968361891486449817),(1072,968361891486441614),(1073,138550947881021),(1074,8302003194510626160776),(1076,1135026959375114318),(1077,1031448022679232632),(1078,76473450448213248302579872),(1079,37783211994006760236449824),(1080,29319845736440270149992480),(1081,227808473316442479900456362010),(1082,2580767),(1083,37783211917454912755327005),(1084,1134987379708313724),(1085,1008886590141939808),(1086,137451907014829),(1087,1139536065151606984),(1088,139101174341792),(1089,15503646890),(1090,3383607),(1091,36574286156372784414244886),(1092,37783396371375504784556064),(1093,1445686270402904086),(1094,8080538682834816122944),(1095,2810167),(1096,16926990787607296603275286),(1097,139105000005852),(1098,3449175),(1099,1292580927314640918),(1100,26599578080260235488083990),(1101,37783396384898398025883670),(1102,10588822942266880737311),(1103,1292565532339650582),(1104,27506272463000450896314394),(1105,1139536064883155144),(1106,9150593984536427307062),(1107,4612122917624928198735),(1108,3416445),(1109,9150593972441799458873),(1110,136904701575337),(1111,16107700288),(1113,999887088878043275),(1114,986376289995923603),(1115,8191196629828960985235),(1116,106115422945453),(1117,42041906585667374903234593635350020248),(1118,1139516821147566234),(1119,8264983612170240573536),(1120,8080642278820653785222),(1121,999886538786652299),(1122,999901932284985483),(1123,17833722122377505911652378),(1124,1414163272303042586),(1125,139104731513051),(1126,986406526632845459),(1127,3416411),(1128,2842967),(1129,1558296054712688666),(1130,623996741465752980959711903776),(1131,123708011643033),(1132,121508115685522),(1133,66801121396443998319747208),(1134,26599578080260235488075790),(1135,136355885293748),(1136,127005875323022),(1137,15436333086),(1138,1035947767908458579),(1139,76472860120860096462061721),(1140,1294366),(1141,8892375604000712237256),(1142,138545579171901),(1144,123158188392481),(1145,1008926169741123611),(1146,12550545547),(1147,1008893188150403102),(1148,1117025214578606248),(1149,11806461178467179749408),(1150,76171514199764864455123144),(1151,9298167937122211668057),(1153,16175014089),(1154,138553499271261),(1155,1135039609665061033),(1156,1711436585998450748),(1157,37783211921949166198521888),(1158,72845455040332552609693752),(1159,1135011022429954220),(1160,1126002723596443802),(1161,1112491924714332314),(1162,3121529),(1163,4464634533428104454169),(1165,27505460738705563997962269),(1167,41542999814807164865976231753162145945),(1168,1693481561117065272),(1169,74961665682618988334882871),(1170,1135043456143368222),(1172,1116998267818156087),(1173,8265127720761850642528),(1174,4464580488031405129753),(1175,1396148323836420118),(1176,1445687919737495574),(1177,37781330205429911982964758),(1178,1116976274834137143),(1179,1135013221453201577),(1180,309521583664748076135027572765),(1181,1139548159443116093),(1182,1121530463808970968),(1183,564567761230167837053526679699),(1184,8191345281055680061587),(1185,12684992654),(1186,1139534413736353945),(1187,138553095626845),(1188,138555109056590),(1190,609136323207223068872374845608),(1192,819721659748982841),(1193,1139543211708735677),(1194,8412728729038447386839),(1195,864759852227338299),(1196,609135416291474911569611686038),(1197,1026944424662982860),(1198,609135416402159879611496366230),(1199,1121521666642092236),(1200,137455665397975),(1201,1026944424931451080),(1202,135254830178491),(1203,127008761233591),(1204,13872514559909296537625),(1205,9335169523759611076788),(1206,1085481872359006368),(1207,12953493664),(1208,9298280544712330510548),(1209,1013431976446238880),(1210,100060793102387),(1212,12987016787981636993041),(1213,1013412731167121555),(1214,8523422681736376803474),(1215,1013430876934234265),(1216,29319808829440772280672285),(1217,1139533316036714669),(1218,10551929440923711389721),(1219,8265105217604838694970),(1220,1121530463204991160),(1221,8302034753246612430993),(1222,12766128783787173527578),(1223,1139534413736288409),(1224,11806479192865420607517),(1226,1004402783132737590),(1227,136905372786896),(1228,29319698144468883111936022),(1229,1026944424662892697),(1230,16174096465),(1232,29319698112917294823981078),(1233,29319698112917294823981070),(1234,137455665471710),(1237,999886538719543441),(1238,29319845736440270149648410),(1239,900821639964467334),(1240,9076748446053338235030),(1241,15503655095),(1242,1292563883072307222),(1243,16926990841650492131721238),(1244,26599578080272879938953242),(1245,1085494518957400233),(1246,94018647244934),(1247,12483125306),(1249,647196),(1250,1544764912113598486),(1251,28),(1252,29319845736435318991872026),(1253,10551929453568162258970),(1254,76471679376105446244032636),(1255,11437508292489815449622),(1256,9076843046387410714824),(1257,11409776786),(1258,12765561280205473407007),(1259,132506990518417),(1260,11437373169657520209951),(1261,1697892797673570336),(1263,9335174030110903509197),(1264,1966186),(1266,137454457438391),(1267,86749319824808420141703193),(1268,1013428124329910414),(1269,9187564043226314358984),(1271,9335178537559157080276),(1272,3039579),(1273,12986944727638820380743),(1274,1108012517093613607),(1275,9076770979996205572249),(1276,11806353092076122865689),(1277,11806461196059701379097),(1278,16912449615),(1279,9298280541963551563947),(1280,1085494518957662409),(1281,16175169737),(1283,8523395679932774531207),(1284,103916064104594),(1285,9224214310052061986962),(1286,29319845686869884500394006),(1287,72846193360510996046315680),(1288,8892357587952868188320),(1289,626472017118343472590240751817),(1290,8523395681032353800393),(1291,9335137995816125079773),(1292,75566055066689026934325386),(1293,75566055071195379367837900),(1294,65289816507438526505361544),(1295,137455464046751),(1297,37782916796570231252451357),(1298,9076635854412245549202),(1299,1040433780786192519),(1301,136902150979737),(1303,9298280544712934490313),(1304,9187586561773535764633),(1305,11806479192865622130720),(1306,11806479192865622065184),(1307,1117024664621359272),(1308,1139547609687875765),(1309,10551893412126692392977),(1310,9076640358011872919699),(1311,138554908508349),(1313,16175169617),(1315,10551785325185745502233),(1316,1121530462130856089),(1317,1523770),(1318,10551929453568162258958),(1319,1117015867454570701),(1320,9150634522432981614804),(1321,1121530463137759433),(1322,203421664428114),(1323,12987052816778589241376),(1325,3615971714397513334806),(1326,9335178537559492624589),(1327,1121523315305160857),(1328,76473708756653132450529452),(1329,1540281106246066198),(1331,74357129084918423297974419),(1332,9335174032858675609781),(1333,1245208),(1334,2398324455051618361358),(1336,227808473500905415388657041433),(1337,1121523315305357481),(1338,100616723685511),(1339,138545579401307),(1340,1974501),(1341,12765561280206010277917),(1343,116009685147786),(1344,12214689846),(1345,1490998),(1347,29319808829438021958082586),(1348,819684821075894287),(1349,135805324288170),(1350,1126028015451226282),(1351,11141259399),(1352,15503450247),(1353,135805324288142),(1354,1589820702147141702),(1355,37782510941183411804045382),(1356,1932094273827299398),(1357,7416487435122425118868),(1358,12483657894),(1359,12953550881),(1360,1108013067185963177),(1361,37783396371375504717447200),(1362,1049465169229701254),(1363,106115221414033),(1364,15503540393),(1365,7121294495598012334134),(1366,1126003273486385299),(1367,29319808824933322819051542),(1368,1130522268155568263),(1370,10551974491763392094230),(1371,1666395640378646583),(1372,74357129233564151586283658),(1373,4990044759108075033841701747089430),(1374,1117025214578606253),(1375,138555177181353),(1376,67707778714526292569571424),(1377,1139548160517415093),(1379,1126002723394896011),(1380,127005942538390),(1381,80273879416966),(1382,1396148323836420134),(1383,11806208973588706598929),(1384,18136064262251954405949466),(1385,968376734960574611),(1386,968361341193633816),(1387,986376289995858059),(1388,76473782561663619088154812),(1389,13651113082135461191735),(1391,16443482301),(1392,29319808829440770737152022),(1393,1693422187489067064),(1394,1896084170720739384),(1395,986391685037899935),(1396,1269899),(1397,75566055066689030155616402),(1398,963870386017198219),(1399,37783396497499936803749944),(1400,9187586566722344992934),(1401,864744459064320025),(1402,12617969311018801094687),(1403,102265185222683),(1404,1080966175754420251),(1405,12987070831177165439005),(1406,26296202859679909463449614),(1407,128105588293801),(1408,9150454358654328348824),(1409,986391134678106271),(1410,999887088878035079),(1411,9799024774),(1412,125356406571176),(1414,75564800543960885569470610),(1415,56826413423925238221193362),(1416,102815814008966),(1417,137451571470506),(1418,137451571470509),(1419,864790096045736000),(1420,138554640236716),(1421,8191196629278802469006),(1422,56826413419410092379496590),(1423,99516473819279),(1424,95118897176722),(1425,36574286124867380446691360),(1426,1004405533187612826),(1427,9076838540038198575238),(1428,1126002723596443818),(1429,12483764393),(1430,8539466439748039542110470267093014),(1432,131955691233424),(1433,1139547061341700269),(1434,8264857502583775559738),(1436,1085495068847775956),(1437,86445059002893715792052256),(1438,9076635854411171774599),(1439,138004280434854),(1440,1008926175781429306),(1441,999917325447807111),(1442,986406528444883103),(1443,7932924197847889428614),(1444,9335178535359059796149),(1445,12986944725439192760337),(1446,1134986279055695888),(1447,56826413423925238221193367),(1449,74357129102932821740273806),(1450,6899802946929194852494),(1451,1130507422869692585),(1452,1108012517295931606),(1453,135255434240214),(1454,136902151053472),(1455,9335178535360401997996),(1456,4990022473165680938130737479221394),(1457,135255434215559),(1458,1026944424327389329),(1461,1080950782188978209),(1462,128106460790951),(1463,123159598211216),(1465,139101174456504),(1466,132506655137993),(1467,136905372827879),(1474,9335174027362191507637),(1475,1835104),(1477,1117015863091470423),(1480,986380138286637190),(1481,1558295504688332826),(1482,1117015867252736089),(1483,963853889651286094),(1485,1008923974476578905),(1486,139101174431917),(1487,1360011),(1488,9076635854963142459558),(1490,752188558744346758),(1492,8892344075503443116185),(1494,1134986279256858705),(1495,230),(1496,12550660235),(1497,74357498204473872100819033),(1498,9187586560124805365912),(1499,11584825526706189361181),(1501,9335156008563756302517),(1502,106114214731921),(1503,79171347423260),(1504,15906324646),(1508,37781108803954885181751310),(1510,10403070091),(1511,74962477695182193261084838),(1512,76471679385112646035685406),(1513,8191178615430451511449),(1515,37783396389387154447810586),(1516,1026919682631073934),(1517,1116991675178483832),(1518,1108012516288807046),(1521,74962477717695242857513110),(1523,8892371100401353261260),(1524,8892371100401353335003),(1525,1026926830597660840),(1526,12987593253132591366176),(1527,9335178537559492362413),(1528,37783396384898396348194841),(1529,8412557571359201657000),(1530,1026919682631073959),(1531,1117012562744901725),(1532,123615100178952994481725446),(1533,12953518113),(1534,120409073991835),(1535,139103590383803),(1537,12618117932005862875158),(1538,9224218816401475289258),(1539,529893348768457662137108791310),(1541,127005942538418),(1542,69823878640316744065187990),(1543,1135044010798751913),(1544,123708011520153),(1545,2031736),(1546,1040449723772100767),(1547,9076838540038198714502),(1548,1139513522210095258),(1549,10201473048),(1550,810742502202212376),(1551,9335151504965135564988),(1552,127008761438343),(1553,98967590600810),(1554,1026919682631098536),(1555,122601586999374),(1556,98967590600782),(1557,1085495064350826639),(1558,119850727104539),(1560,119857371111451),(1561,91269264130182),(1562,102266125271178),(1563,810742502202146832),(1564,3579078221848289452046),(1566,11437373169657520111647),(1567,1359915),(1568,352295),(1569,7896044219949998620695),(1570,1785946),(1572,106115489849489),(1573,11806208974138932191257),(1574,968367938397724810),(1575,136905708314840),(1577,11409809553),(1578,1013416029702013070),(1579,1135044561225973947),(1580,123315045737123898500644930),(1581,1396207697665654839),(1582,999887088878043281),(1585,1121530463808970936),(1586,9187586568371209511065),(1588,1753174),(1589,1292624905967648790),(1590,1359887),(1591,1135011022429954190),(1592,29319808824933324362612761),(1593,14362001487),(1595,128108541165738),(1596,12765583798204147130397),(1597,94912114091322507130232882),(1599,1950091627960131610),(1600,1589803657770491930),(1601,1445688469694636058),(1603,106114214781081),(1604,1878034033922203674),(1605,14020088509750865256508),(1606,616566985757479887894736347296),(1607,126456052400296),(1608,1139547611097522349),(1609,10403037323),(1610,132506654941329),(1611,67708037117566510790017174),(1613,15503646862),(1614,309521583406471141105158324253),(1615,1572928),(1616,1116992767508553756),(1618,123314123386405015691821122),(1619,106394770402072395923513376),(1620,1116958680366063631),(1623,16644882552),(1624,26296202859679909463449626),(1625,138543700123709),(1626,122601586540572),(1627,1121528813870096557),(1628,12987052816778924843040),(1630,16510656726),(1631,16107962464),(1632,9664323600),(1633,616568497505045712391198146712),(1634,12550774926),(1635,10201194520),(1636,309521583664748077786442694688),(1637,83572547919905),(1638,8043428987816060264527),(1639,103372308143962049745707030),(1640,136904567415000),(1641,5608458770086332391440),(1642,139104395853997),(1644,8228094636420958159018),(1645,26297162157928485549760526),(1646,1139537714217672891),(1647,564568063572199609165763903646),(1648,1414234190803034138),(1649,119852002402331),(1650,1121528813870317752),(1651,119857371897991),(1652,76472970810329540158881946),(1653,1103507265045233832),(1654,6863008500583537827867),(1655,1040455773703315625),(1656,122601586933790),(1657,8523413698179507732623),(1658,1004402778501988382),(1660,1116992768381034553),(1661,98967590600732),(1663,123158187851809),(1664,13651032017342168522807),(1665,11621863147636018077725),(1666,138554640236733),(1667,1135026959979126877),(1668,2213875032013177929754),(1669,12885778496),(1670,1670852505929695246),(1671,67103131445364080509722713),(1672,1085495066498539680),(1673,837722860897443871),(1674,1139548160853024941),(1675,10551803340134145040398),(1676,869262905857409130),(1677,1139535513248047272),(1678,240),(1679,106115489800337),(1680,869297544567718041),(1681,106115221364881),(1682,5387070839945555353633),(1685,981883686357368922),(1686,86871619936289),(1687,1116976276981882958),(1689,106394622395774242019573792),(1690,6641602578040524382241),(1691,1139516820207952017),(1695,138544975421518),(1696,871585959133813122041635364896),(1697,106389051186294267465375761),(1699,131953476337832),(1700,53331548708889),(1701,83569393909793),(1702,1080947480969617441),(1703,1080947479962837025),(1704,131951596675105),(1705,9298140900131283918875),(1706,138554640228521),(1707,1139540462862303349),(1709,10552519497137359413270),(1710,981863890114289680),(1711,8855401009271242760281),(1712,963853889651286044),(1714,29319808829438023770046493),(1715,1139537714217705655),(1716,76473708761173775380611253),(1717,8302034751047320739985),(1718,15436873824),(1720,981886981737521210),(1721,8892357587952935330001),(1723,10551803339584254976022),(1724,68917073752780512433537177),(1725,72846193360510996045889689),(1726,963853891262038105),(1728,15033311328),(1729,76171514222287809119092880),(1730,118208171548817),(1731,684613669787197518),(1732,16913318012),(1733,837753097937174561),(1734,37783396389389903025405981),(1735,106114214846624),(1737,8302034753247350628511),(1738,76171477090079192823103640),(1739,1080980472493310064),(1740,65289816399337291370348680),(1741,16106995791),(1742,1966159),(1744,9076798002144061022343),(1746,12765561280206010277919),(1747,27808651527885493341773846),(1748,58280223432731),(1749,105563720712225),(1751,4990044759108075033841701679734806),(1752,10551947467966604615705),(1753,1013431975439179921),(1754,15828441442210022670414),(1755,15503335559),(1756,8302034750498034417817),(1758,96723289783473781921480736),(1759,2064508),(1760,9335079445721628532881),(1761,72846082666532452210057249),(1763,1121521664494346412),(1764,616568497062287809880083726488),(1765,15503646777),(1766,1108012516288807057),(1767,8892344075504785686688),(1769,1040455772025577638),(1771,8265145765399077544083),(1772,26297162157915291007500302),(1773,9335052421375286984908),(1774,9187564043226314383574),(1776,9335151512112028033195),(1779,1139547611097399374),(1780,96722330575308745335046176),(1781,8043492038211044360221),(1782,42885315829791),(1783,9076843046387410714833),(1784,123708011643025),(1785,1116998272918601785),(1786,1040455773703553190),(1787,9664602128),(1788,708147644862472143941228789777),(1789,1108013067185864913),(1790,1026926830463221913),(1791,2023639),(1792,9224493565668645888173),(1793,116010692018355),(1794,9335079445722031136913),(1798,26599578080275080573018134),(1799,26599578080275080573018137),(1801,4543799549295761414899856572866592),(1802,12617969311018599497743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3438b81870521 0x12ac14681090dea 0x1246088291895e 0x134453988048993) (w 0x15343a644cd96ba 0x42463484cd071a 0x1ec60885210956 0x1c221c6c4ad095e)) (q (w 0x13241c684cd8a9a 0x124608833b075e 0x27c42ae438d851a 0x9341d7c3df0f82) (w 0x34ac6118b270cb6 0x3c00484690c02 0x2fd40ea8c29001a 0x224c2f28945131e))) (q (q (w 0x12b463485e30052 0x12ac146804900f6 0xd746bb438d871a 0x4241d7871f0dfa) (w 0x148463484ab051a 0x12b4257804900f6 0xebe126838d0676 0x1c9452386790ab9)) (q (w 0x37d438288e50fbe 0xa340848c69075e 0xcec25684af0956 0x200a1d7c355071a) (w 0x2254596841906a2 0x291c12683df0c3a 0xebc38387270fc2 0x31a4255828d0212)))) (q (q (q (w 0x12bc024807b0a42 0xd541c6833b095a 0x1c543b2898c86a3 0x31a41a886f30eea) (w 0x424024807b095a 0xe3425784ab051a 0x232449d8ada86a3 0x1e521d7c69f0c86)) (q (w 0x61c1ef871306fa 0x1bd43c687170eda 0x12ac1468c6906a2 0xcec256804900f6) (w 0xe34148433b871a 0xebc31982888523 0x4242f18029049a 0x148463484ab051a))) (q (q (w 0x12b4257804900f6 0xa4419d81ed071a 0x1bf444f8d7686a3 0xa3425583510e3e) (w 0x12403d838d0a42 0xcec0f684ad095e 0x19e44c6433b8522 0xcec37987151aee)) (q (w 0x4241c685210522 0x12ac024807b051a 0x12625784ad18d2 0x225423a83ad0831) (w 0xa4630d861d119e 0x347219dc3ad0825 0xa843d0435181de 0x27ac5d7438d8dfa))))) (q (q (q (q (w 0x1e840ca86da875f 0x1326676877488d3 0x13462f1889319bd 0x28e4268857b1a39) (w 0x12401484ab095e 0x176c2c08be689a3 0x2ebc077828b0622 0x224c25685e514ba)) (q (w 0x134402485e30052 0x6f428840ef9a3a 0x62c39441bd9b56 0x260c07744d18e8a) (w 0x2852014c0290092 0xd546e9404992b6 0x178c13b8b4881df 0x105c1d4882a8a67))) (q (q (w 0x205c341861d112a 0x298c4688a7a8abb 0x6b4373457b87be 0x6d45df41ad8fe2) (w 0x22144e784148c1f 0x80c143465b8cda 0x2ddc1d089968407 0x1bfc0d286f68cd3)) (q (w 0x67439046798dd6 0x1ddc658873c8d67 0xfce1b183f28e0b 0x314c58280e31379) (w 0x258a389c9ab18ba 0x166c6d247399b66 0x4f423a474d87be 0xff4091476587be)))) (q (q (q (w 0x1f0644982b48f23 0x2fca40dc5751061 0x13dc14d829d042e 0xf7c0a5873c8537) (w 0x206440e44f78ce2 0x1c59e482b9466 0x1e4620187909073 0x1e9439f818b0e45)) (q (w 0x1e962568db88e7f 0x1c6a433c0291c09 0x85c5e748938aa2 0x864294489f8a0e) (w 0x183c414421986f2 0x183e2a6871a86f3 0x214a245c48b0cc1 0x3b427048b186aa))) (q (q (w 0x2fd40ea8af089c3 0x2894175829c91a3 0x3bc59380070062 0x289a077c5e106aa) (w 0x2c9c016803116a6 0xb62c981f912ce 0x317214ec43510e1 0x363c0ff41b7836e)) (q (w 0x1ec03e81b50482 0x162c64748e5800e 0x8bc65b8c7691df 0x60c25a8c689203) (w 0xf5a48cc0c901a6 0x87c477891d86e2 0x20b428248ef83be 0x6c405985e106aa)))))) (q (q (q (q (q (w 0x323c04788ef05aa 0x14ec45c830d047e 0x2c641d081df043e 0x2ce03d85610aca) (w 0x20c4038057161d 0x8f411f81b10056 0x79410f853b061a 0x13a4584402b80f6)) (q (w 0x2eba186ca7917d6 0xac186882d9aaa 0x10fc664402b8b7e 0x207c5718c1291df) (w 0xa7c2df8d410d0e 0x16fc6aa8beb0656 0x29e45c38baf030a 0x16fc23680b30a1e))) (q (q (w 0x95c647402b8056 0xac55f851717d6 0x11b40598a7900f6 0x85c584402b8b7e) (w 0x29e4198896f0a76 0x291c572861c84af 0x1ddc37f87f111e6 0x34ba493c73d0e42)) (q (w 0x1c1c37589390aa2 0x371c4938c1311de 0x6142878a7900f6 0xa7c01581bb036a) (w 0x16fc23680b304ae 0xb5428b8c76924f 0x6ec03d8927043e 0x11b405982570056)))) (q (q (q (w 0x20b45f5402b8b7e 0x16fc015832b0167 0x24b43f8402b94f2 0x1e2a16ac7770dfe) (w 0x26d2416ca111ae6 0x249e0668a47054a 0x24ee26d898b12bd 0x12ac5d489631af5)) (q (w 0x126c64689629297 0x137224dc4ab08a6 0xa94143494f9b9e 0x260e0ef8afe92ef) (w 0xa6615e858f0531 0x163e4cb85171bdd 0x2b22114c26b0451 0x145c4ff40eb81d6))) (q (q (w 0x7e42c98a3c931b 0x264e2248a36931f 0xcc46ca8b5705a5 0x267e03d832f12de) (w 0x35e24d3c58b0b1d 0x1ec64f49a9837e 0x26f609b8718936b 0x53e0a8814f1211)) (q (w 0x355a0a8c4cd0df1 0x2c0458c49c185f2 0x302a4e7c07b1a0a 0x1245d749dd8492) (w 0x27b625684a513c7 0x12b46c18a1307b1 0x31ea1cfc39f0b1a 0x27c612686390bf6))))) (q (q (q (q (w 0x27fe2168dc91715 0x1bc403a8bcd02fd 0x1f40c04a0580f2 0x281450ac0f71427) (w 0x281637f81851a5a 0x29846778cdd0be1 0x1f5e1aa87d705a6 0x1b9a510ca890da1)) (q (w 0x268c3dd4a299952 0x2ffc50b4a2d8e6e 0x311251bc54f061e 0x70c64a8d6909ee) (w 0x2e540c28c690a42 0x9040fd8aca89ef 0x28dc27b816b027e 0x9dc096854f090a))) (q (q (w 0x88c19787d71222 0x30142a285bf0ed6 0xcac03d81f50b72 0x11dc25b44f7861e) (w 0x16e4488853302da 0x23c0e147d78052 0x83c2b2824102e6 0xa43eb8b09042e)) (q (w 0x151427b85970bce 0xcac19781f50ed6 0x2ffc2dc85bf00f6 0x87c15b41f5861e) (w 0x3120fac07b03ea 0x162c28340c581d2 0x1c24069877e81d3 0x13de32d8682841f)))) (q (q (q (w 0x15164bc8d5d0981 0x196e37f80d30f99 0x196c2608545106d 0x13d22a2c6730d12) (w 0x83e3f7820f106e 0x143c26085a30fe1 0x7b4284881f0d06 0x22441a6861d102e)) (q (w 0x13d612889b91396 0x28423b5c58715b1 0x1f36014886d088e 0x1274014884910d9) (w 0x313c47e87f48faf 0x9c01e48378b1a 0x9e21181271536 0x29aa01ec4fb19d5))) (q (q (w 0x11740114127819a 0x58a011c10516ca 0xc04439410586ba 0xf544a7435d826e) (w 0x13ee0df8d7a88bb 0x37c09e8d0d1a01 0x109c2f284229093 0xcbc12b8d04884f)) (q (w 0x21ce63f867484af 0x1a4606a85ef0d21 0x265c3b786490f59 0x219c3d787a7136a) (w 0x6144a587a107aa 0x15646d585110e7e 0x4aa39fc8af0e32 0x4ae10c8529042e))))))) (q (q (q (q (q (q (w 0x293210ccded0f39 0x1a0c310866d1c2a 0x2932294c0df0d1a 0x37c0358cf318d6) (w 0x28f60af8250946f 0x2c62520c5e310f9 0x2ebc68e85171a22 0x291e1ea8d1c948b)) (q (w 0xd042568355075d 0x33441e743af9662 0x291c1d78d1d099e 0x133e39f8784875f) (w 0x33ca39fc35513d5 0x9bc1e74a5986aa 0xeb46ec426f9a3a 0xf7c422870e94bb))) (q (q (w 0x1d1c3a4873b0e66 0xebc25780290956 0x2e4a530c4ad18d2 0x166c06f807114ba) (w 0x4f442287150d96 0x9345e44a6587be 0x1e043958a2901be 0x12b463483af14ca)) (q (w 0x211438d4a6594c2 0x29943e38a6f87be 0x29962568c69075e 0x1c41268bc90e3d) (w 0x1ee436d87750f96 0x298425684ab14ca 0x21242718b2c8f97 0x5a430e83df049a)))) (q (q (q (w 0x1f9c6a980df00e2 0x36243c187c90dd2 0x31a401484ab0f96 0x2ba3e5ca61095a) (w 0x42438b8d710312 0x12bc3cd878d0da6 0x12ac01484ad18d2 0xa446ad40af94c2)) (q (w 0xbfc0de81d10192 0xd141a484cb136a 0x298409e87cb00f6 0x12b463483df015e) (w 0x12bc255826f1662 0x32bc4228724837b 0x154c05783af037a 0x6f62568c6907be))) (q (q (w 0xbfc0fc8c3f0ead 0x1e8423487df00e2 0x12ac2a981bd0db6 0x2bc3e5807b14c2) (w 0x12b45378c68837b 0x6f43dc83af0f8e 0xa46df80af0956 0xf7c43b86ca815f)) (q (w 0x1b9412b86d5169a 0x1ba436d86cd0a9a 0xa425586e70dae 0x2bc1d784d3095e) (w 0x122a0dec4ad18d2 0x18d4326846f0406 0x205c1d6834f119e 0x293466d861b0c3a))))) (q (q (q (q (w 0xfc43d481950546 0x1ed41e7825701be 0x34746df877d0fee 0x1c463480af09a6) (w 0x12b42f28cbd037a 0x31a41ef80290aa2 0xebc2a8880d095a 0x14625788e900a2)) (q (w 0x37cc44381ed1be9 0x31a43b880df0f8e 0x6562578737095a 0x1be40ca853b123d) (w 0x143c28d8949122e 0x17942f183551bde 0x2bc2698029095e 0x1ee43df84ad18d2))) (q (q (w 0xebc3e38d1d0956 0x1465d780510ee2 0x1c6c4a483df10ed 0xa43e484af0e6e) (w 0x12b43db84ab0f72 0x14403d83af0f3a 0x6563078728815f 0x1b020dec8770e4d)) (q (w 0x28a43958bf7026a 0x1ec28881bd0aea 0xf7c1d784ab00a2 0x27f405784af0aa2) (w 0x12ac62280af0052 0x26d425680af18e6 0x146523828d00a2 0x2be09e82ff05b9)))) (q (q (q (w 0x59c1d983ab1331 0x6f606784350aba 0x80e4a488691645 0x9be4a48d3f1645) (w 0xcaa146c7390af1 0xce2148c4bf02de 0x12d42f38b530066 0x37fc04080fd000e)) (q (w 0x2ce53c80b28067 0x247219cc1df120d 0x15844e783a10b1a 0x6c40da81b90aca) (w 0x87c63b434984ae 0x29e403d85171b8e 0x31140158dbe869f 0xb4c48885bb075f))) (q (q (w 0xcac19c8349069e 0x95c0dc81b10166 0x2dbc3b540b380f6 0x30940dc82170aca) (w 0x2c344728b45065e 0xc3c5b98b331226 0x16e466e84bf117a 0x12d453c80b30c5a)) (q (w 0x2c1a059cd1d00f6 0xd2609f80330286 0x15443aa40b38166 0xfc609f8b06869f) (w 0xcc3408033069d 0x12d442e8bae869f 0x102413c80c688d3 0x31e21280b9023a)))))) (q (q (q (q (q (w 0xa8422488891825 0x1ea40c28707038e 0xa8c444411d885a 0x10b408e84511826) (w 0x73208ec7a9030a 0x8f408e8ab916da 0x2b4c1408c23046e 0x12d407b818300fa)) (q (w 0x203c05985e10692 0x4762dc82e905f2 0x71a0e6c2a31b19 0x16bc20d85b11326) (w 0x9cc0e6880d18c6 0x61453b8727023a 0x16ec3f0818300fa 0x28fc40780b30f52))) (q (q (w 0x2b4c17280c707ca 0x16e425a834901ee 0x2ebc17485e11552 0x2572063c469069e) (w 0x159417783d7016e 0x1f459f823b108e 0xd2425a80f70306 0x2de1aa8a010bc2)) (q (w 0x1adc32a88ed0645 0x304c15185750b3e 0x203c05987a9030a 0x347405b850f0a2e) (w 0x16e43fc80c7175e 0x31e1a78ad308d2 0x47668e8517175d 0x1e7467c89490b3d)))) (q (q (q (w 0x19546598322838f 0xa8c2a881c70d6e 0x614287811d1826 0xa0464f85b915a6) (w 0x341405b40b38166 0x1efc2dc8d1d175e 0x31c2f385510166 0x2ce6ff834f096a)) (q (w 0x2eba05bcb470e95 0x2dc07b8a83131e 0x17da019c0330166 0x2ce37b87ad0c52) (w 0x1a6a019cbb10065 0x2ba462e40b79a06 0x8de4e185d4818f 0x9e61268ad105fa))) (q (q (w 0x193419186b9046d 0xa8448c8287110a 0x12d45a18ba503da 0x2d0c46181ce846f) (w 0x8dc53542e5896a 0x2ba446180ed1496 0x8de0058033096a 0x3b409682791b15)) (q (w 0x8dc0c2818102fe 0x7b403f8033096a 0xd264988a4a846f 0x54211bc237173d) (w 0x3b420e862919ca 0x60a0a8c29f0502 0x1414150815115d2 0x164403f84b5046e))))) (q (q (q (q (w 0x25f411f4151863e 0x1c240768c1a869f 0x18a437881510a2e 0x3b407b85230542) (w 0x2c1a0a8c0ff063e 0x3dc2918151046e 0x14fc5dd4151863e 0x8de0f485dd0bb6)) (q (w 0x1f92077c1f901dd 0x2c621f2c7db0866 0x1403d8b9f154a 0x1ac41f6847c8837) (w 0x8cc2f185b70a8e 0x1df21f6c05d0016 0xd54461876302a2 0x98406d8690883b))) (q (q (w 0x7b44be82891086 0x191431a86a10482 0x86c27c824d05c2 0x1d843da8baf09fa) (w 0x16fc02c80410016 0x326a234c5b90f2a 0x11a43be448b80b2 0x10743a1813d0916)) (q (w 0x1e5402e8baf0bc6 0x4f423444cb8b72 0x132c077877d0f2a 0x9fa234c5b9175e) (w 0x230c5768115022e 0x25f423487431166 0x132c0778b2704be 0xd5427c85e10bc6)))) (q (q (q (w 0x1740058005175e 0x4562dc85c90b96 0xef417088330985 0x1fb466081370912) (w 0x31540c281b50e4e 0x97e3f085e31166 0x18d45cf829f18b5 0x4f417086450656)) (q (w 0x1df4126825f0e86 0x1e5408a89b50f52 0x1f0c10d85b90b96 0x16602c805d0fc2) (w 0x16602c82230b79 0x4560fc80f901dd 0xa7c151832b0f51 0x1704361881f0b3e))) (q (q (w 0x2034287857514ee 0x4543be898d1632 0xba41758543101e 0x1f8402c82250b72) (w 0x1665d782330a6a 0x97e566883505b5 0x17ac35286390bf6 0x26340f6880d08d3)) (q (w 0x934407821b173e 0x1c1c228861e8997 0x19342f58c4b1826 0x1d0c32286410d42) (w 0x1ea417f841d05b6 0xf6c3be824d0996 0x1741f6847d0916 0x1e542a38543101e)))))))) (q (q (q (q (q (q (q (w 0x1642dd85b7044a 0xe74119821b0bc6 0xbfc5254059975e 0x15446f943ed95de) (w 0x15d41f6831f083b 0x11a21f6cdbf1826 0x304c64f8771049a 0xfb46df8a4b0aa2)) (q (w 0x2c642878b9f03da 0x11f424583db131a 0x178c2de85470a86 0x2ebc1ce821b0a6a) (w 0x176119805d00b2 0x190c170855119c5 0x2a0c1268acd0c66 0x16410d832b053e))) (q (q (w 0x342c02e85cb0b6e 0x26d402c81ed137e 0x33e46718278873b 0x26fc18f85510ee2) (w 0x1742db8059073a 0x2ebc5e081f903da 0x24f42218dee84f3 0x14fc13c8517132e)) (q (w 0x2ebc1aa84f90bc2 0x88c68e805d0b92 0x9e611d8b2680bb 0x15d46f98cb315dd) (w 0x36fc2a88c13193e 0x4544c680590a6a 0x2ebc58c850f05d6 0x17411285b90a86)))) (q (q (q (w 0x123448641158466 0x311460985750e36 0xcac14f8dbf0aa2 0xe842dd8059022a) (w 0x1ac42a18baf131a 0x17411282e90b72 0x43426140598466 0x1eb439584891aca)) (q (w 0x1e643fe87670fe2 0x10cc54a8cb880bb 0x16e454e410d8912 0xe7640a85de822b) (w 0xe86393818d0e85 0x293a1f6c8211309 0x1f41204469894a 0x3662245c1f308fb))) (q (q (w 0xdcc22784230156 0x205443f84a306ce 0x3945ec40ab81da 0x108e5de807d12de) (w 0x271a227c8070205 0x12f2265cc450912 0x79c1fd44bd876a 0x32dc5d743fb8a82)) (q (w 0x16dc2a083fb0bba 0x1562269cb3307f7 0x1f5c27cc8f118a6 0x28dc6344543830a) (w 0x23a46ed84b11286 0x27bc2008543143e 0x79c54588a30db2 0x280c11785ed1a2a))))) (q (q (q (q (w 0x2fbc26985410ac2 0x9341aa85b707f6 0xfec5f783131496 0x275c47843fb8b6e) (w 0x22042a081e70696 0x378427c44d3830a 0x36dc03e82308a87 0x156455e871318a6)) (q (w 0x22042a081df11e2 0x8c60c281e710da 0x11a41a583750acd 0x15040f38815080a) (w 0x10161e78a5086eb 0x11a60c288810a85 0x266c2a1cccb193d 0x10141a2846907aa))) (q (q (w 0x237c1ba856119aa 0x15040f381e50462 0x25aa118c1851102 0x13e21a2c1e50626) (w 0xa45f78375845e 0x61444082310bc6 0x6b60d687ac8463 0xdd2202c4a50695)) (q (w 0x6140f387cd062e 0x6140f387cc86eb 0x8e403344698462 0x7943e880f703b6) (w 0x1564033c1e703be 0x10045f1835b16de 0x6140f285df11be 0xd6c03384248473)))) (q (q (q (w 0xe941ff88f10ab2 0x2ccc1aa84d30472 0x2fbc66a85e31406 0x2fba033c1850a82) (w 0x11a444080670bc2 0x19e0c2823106ea 0x1e1438b81a50f1d 0x15045bb8bae8463)) (q (w 0x6fc253406780ce 0x7942ee8b9d05a6 0x220425f854103be 0x1aec2ef4239862e) (w 0x79c0f285870696 0x1caa1adc5411406 0xdd63a387990fd6 0x32c4219822b0e75))) (q (q (w 0xa041268c310e0a 0x261c4c087328457 0x31a438b878d0f1e 0x32c46f5870e88d3) (w 0x934618822b0e0a 0xa04634837508d2 0x177c1ff835a8457 0x45c1158be3084a)) (q (w 0xb4c0df811f0362 0x17842dc8b9d053e 0xc5c44082390bc6 0x77c0f28281097e) (w 0x8ae03383fb0a82 0x8e635b85a31825 0x17546718c830d71 0x246c3ca435b8e36)))))) (q (q (q (q (q (w 0x11a63f087270f52 0xd6a253c5b91495 0xa0464f841d0aa2 0x129c115806707f6) (w 0x1076494846886b7 0x8ac03383fb06b6 0x8bc3c9435b8b72 0x379c6478457074a)) (q (w 0x200c15087070aa6 0x79c0ef87a908d2 0x16e4115806707f6 0xa042a0835b16ee) (w 0x379c2d3839c894f 0xd6c0f389010aa2 0x15842b184a70502 0x26f43d0435b8a82))) (q (q (w 0x285c261878e873b 0x167c2b985d7090a 0x1944329881f0d12 0x1e6440487850646) (w 0x1f6a253c5610a1e 0x232426184d389fe 0x193432986410d12 0x130c09b8c8089f3)) (q (w 0xc8c6f487a10e32 0x4dc3f244f989f2 0x23241ce8ca10546 0x22ac261868d0bf6) (w 0x121450b828109f2 0xbe466a83b5094e 0xfec648834517de 0x19c115835b175e)))) (q (q (q (w 0xd1614081e70a82 0x1e741cec9db0b3d 0x2a32253cdf30f8e 0x2fbc2b0822f0052) (w 0xd6c2a08baf1922 0x314c15788e889f3 0x2fbc66a822f16de 0x2ebc648854113de)) (q (w 0x13e41ad834507f6 0xd1436c8573094e 0x2fbc17c85610a1e 0x15041408baf1922) (w 0x19e1ad822b00ce 0xfd2115c2a30739 0x199c35383830a5e 0xa8405f86030c0e))) (q (q (w 0x99404f83dd0546 0x11cc35c8391008a 0x19340ad815914f6 0x190430a867d0d42) (w 0xbf416e86470c8a 0x32022c24d026e 0x1caa006c2bf058a 0xd1638f87170e9a)) (q (w 0x61c37a857b0df9 0x35ac22c842d068a 0xa40c7818507a2 0x94403d8a83024e) (w 0x57c6d581f518d2 0x94424e848510fe 0x61c391434582be 0x2d943c5435b8e06))))) (q (q (q (q (w 0x128c252835b068a 0x57c0c2818f04a2 0xd1607b8ac084a3 0x1e8a0d5c1ab0d65) (w 0x6ae33c81ab15e6 0x1c8a04ac07d0129 0x2521adc703033a 0x37041bb8b65030a)) (q (w 0x332c0d58dab06b6 0x128c64f835b10fe 0xddc04a435b8356 0x25643f8dc116ca) (w 0x15ea1c1c4a3030a 0x4dc0698a71021e 0x179c2e6832e821f 0x31a40148baf0b22))) (q (q (w 0x1c8c0b08601021e 0x6140f481e30e06 0x34dc03d8a83090a 0x2521c1c38306b6) (w 0x128c0c283830fba 0x66c37e4095893a 0x1b4a1c1c6db0e3e 0x2a0c63481f5021e)) (q (w 0x21fc4f1819b00f6 0xd6c242819b0dbe 0x12741c184a50052 0x1c8c24e89ec8723) (w 0x26221fac3910232 0xcb439585d30a3a 0x294a22cc29f054a 0x15bc395842d0ae6)))) (q (q (q (w 0x19cc34f8c0314c6 0x116449786370c66 0x34c38b824d175e 0x4641fa8c6903ea) (w 0x1ec54181850722 0x127404a838306b6 0x25612888e914d6 0x6141c8c315065d)) (q (w 0xe41e68d5087eb 0x1c8c0c283f51a6a 0x34dc1a0833f033e 0xd6c128809511ee) (w 0x12d40c28a1488b3 0x24410a8aa6894f 0x5fc02983f51a6a 0x1e4253865f00ea))) (q (q (w 0x67c69b8185096a 0x24bc14f8aa680a7 0x1c5c53186750c72 0x31a40fa8d6101a6) (w 0x1164451871f00a6 0x1ec541819f0e46 0xd6c128809511ee 0xe41e98cbe80a7)) (q (w 0x1e41c885aa80f3 0x1f6c24f88a30942 0x31a40fa878f021e 0x1ec5418485030a) (w 0xd6c12888f71a6e 0x25402987210fd2 0x12d41a28a1280f3 0x14c03c84b5018e))))))) (q (q (q (q (q (q (w 0x94404a88f7030a 0x1e625a8a0480a7 0x19fc19785fb19c1 0x2461ef8a7b026e) (w 0xe43448b950979 0x232469a864716ba 0x2a0c0c282f9062a 0x4b462e403980f6)) (q (w 0x1284259832f0072 0x1bd404886fd093e 0x1bac03c8c6903ea 0x61469b80530dfe) (w 0x23dc03d8a83090a 0xe61ad8251012a 0x1b7437f819b0e41 0x25401c80538b9e))) (q (q (w 0xb1415f875c8073 0xe40c283310b7e 0x30dc0d18cfa8123 0xc5c18a8539012b) (w 0x24401c8185065a 0x68c36940c791e2 0x220404a410f8e2e 0x24406382c5057e)) (q (w 0x24601c818511e2 0x29ec2c883df18d1 0x191c5d7867d0bce 0x1804126813705ba) (w 0xbe42e68d2b19f6 0xa4242832f190e 0x1ec54189451102 0x61401c8091093a)))) (q (q (q (w 0x6142df8881139a 0x50c56340c78072 0x216406281d8842b 0x128c0c281e3080a) (w 0x30dc0d08cfa83b3 0x2f4c10a4251962e 0x16e44bd81d90286 0x2440148039030a)) (q (w 0xd420ecc0c704a2 0x2d7a1a2c1e30bc2 0xfe40be43198632 0xd1418c435b81c6) (w 0x76405582cb0b0e 0x21645d4803b143a 0x9440f1840508b6 0x128c0148039030a))) (q (q (w 0x347201dc0c70122 0x10140c280291752 0x24401d84a303d2 0xd6c0ed403b8072) (w 0x1c06240ab83ca 0x31406580aa818b 0x101422d885906e6 0x61401d81e503ce)) (q (w 0x24425180290072 0x14440c288808077 0x1d3430040ab8076 0xafc5ed864b1a56) (w 0x31a40fa88db0592 0xd0c1b987410092 0x129424e8029090a 0x2a0c01c818511ce))))) (q (q (q (q (w 0x2ac01d851100f6 0x1b7a024c09109aa 0x46443f88e90312 0xd0c02489a88157) (w 0x129401d85110156 0xee01c80910052 0x1efc1ea854d1b2d 0x1d34634844b09be)) (q (w 0x21ac3ee81610c02 0x239c43381e903ce 0x127425284a3090a 0x2ec03d8a83030a) (w 0xe46d981190316 0x12601d88e90052 0xcbc440853917a1 0x179408e85b28123))) (q (q (w 0x1d4c3d8801e8157 0x1524107854d0f72 0x357c2a68b968177 0x32fc062cc690176) (w 0x12d403d84fd018f 0x12cc48281b1030a 0x4661608291095e 0x4642be83151175)) (q (w 0x12d42f1858b0582 0x351a08cc1b1095e 0x330c2d786d90a3e 0x62e278823e82c3) (w 0x58419482c70bb2 0xd544e84161897e 0x17720f1c82703b3 0x16a416381e30316)))) (q (q (q (w 0xcaa0c5c1610652 0x346c4a641e38ba2 0x178c0f185dd062e 0x1a8c55b41e38bca) (w 0x11342a28e1309c6 0x29cc28f842d1506 0x79e1df807b18d2 0x79c0f18adf0655)) (q (w 0x12fc0b085730316 0x6142f285e30232 0xd1c0b981b1036a 0x12d40fa84af0966) (w 0x2e41a7824082c3 0x5cc2c38401081e 0x12cc1a3817102da 0x7d412c84af02c2))) (q (q (w 0x2f620c5c07b096a 0x90411f81f3109a 0xd1c0b9818b0bc6 0x32e20c5c4af0966) (w 0x2e1c2658acd0c62 0xa7c0f68c131496 0x2a0c0c2832b0482 0x12cc0b9807b18d2)) (q (w 0xc5425a84af03ea 0x131a0b0c1610316 0x1e3c36986f50aea 0x1e643cd87170f12) (w 0x1a24653865a8317 0x191c12f41e38ce6 0x62c12681e30c6e 0x359438a418b98d2)))))) (q (q (q (q (q (w 0x79e67a89950eee 0x7b410d818b0eda 0x12cc0af8241047e 0x61425a807b095e) (w 0x62e0b981b1036a 0x1bcc14e83ad0219 0x1dc43bb87810e2a 0x31a40af8cf5132a)) (q (w 0x12cc2578905096a 0x1ec1d780ba83d3 0x25a43f84251920a 0x9443f989230dfe) (w 0x62c0f481e30d6a 0x31a425784b309fa 0x6d40c284b500f6 0x34720c5c1610362))) (q (q (w 0x2f6411f823316ee 0x62c08c8bb5181e 0x6c425784b50bca 0x31a0c5c16102e6) (w 0x46411f84f116ee 0x62c2168b9514e6 0x61425a807b09fa 0x58448281730362)) (q (w 0x31a08cc4b3095e 0x95c6ca40c7920a 0x2ec6c0416180f6 0x13f45ca8161041e) (w 0x46425a807b18d2 0x2ee25984af120a 0x2ea0c5c36f065d 0x12bc0298119148a)))) (q (q (q (w 0x2ee2ba86ce80a7 0x35320f1c4af170d 0x7a66a5854d02c2 0x34d46248cb71a9d) (w 0x352c0f48c0f12de 0x14e029811903c6 0x5820f1c26f0f8d 0x13f4062832f02de)) (q (w 0x241408c84b500f6 0x2e1c02984b3095e 0x29041454053895e 0x1e220b0c5391a42) (w 0x1c6c3b887c906ba 0x1e520b7c3df0aa2 0x203c393877d06ba 0x58462283df02de))) (q (q (w 0x464257890500a6 0x12cc25a807b18d2 0x2eb40d184c280a7 0x33c20b0c7f30dd2) (w 0xd420b7c7e30a9a 0xe4414541e9997a 0x4642f2888103d2 0x104a029c4b500a6)) (q (w 0x19dc44a868313e6 0xeb454b41198cf6 0xf7c08c846f074e 0x93405b872a8233) (w 0x12d408c8433114a 0x2f7208cc3df095e 0x12d42f28a2703f2 0x12bc08c87ec841f))))) (q (q (q (q (w 0x163c68e41198aa2 0x94625a85e506aa 0x12d4634820f0232 0x27f425784b3120a) (w 0x9664f886b68233 0x46625981191889 0xf7c12680b70e35 0x1eec3b887c910d2)) (q (w 0x12cc10781190f72 0x292c25a8c69095e 0x145c6fd8996816f 0x83e52c82408233) (w 0x2cac167425f83f2 0x9be02984b504be 0x8fa14ec3ff07d5 0x38c05c822502ee))) (q (q (w 0x2ba461a40b98016 0x154423440e382ee 0x5ec0c282c19506 0x5ee02984b30476) (w 0x38c0bd8b1f047d 0x23c416040e383ca 0x46c11f822500aa 0x2e4071817902e2)) (q (w 0x2b0c13a829d1782 0x794158853304d6 0x12cc25785e304de 0x331c25a829f00a6) (w 0x15c202ac0b704a2 0x1954363832305b2 0x21c434686830a5e 0xf7c65c89ad003e)))) (q (q (q (w 0x13f42428cff0866 0x1d4c25987b9053e 0x14c3ce87bb0f62 0x14cc137401f895e) (w 0x12d463487c7003e 0x1c6c2448044803f 0x7c15e877119fe 0x1ee43dd879d0df2)) (q (w 0x292c05b85bf00aa 0x7e02984b3095e 0x1f1c022c9971a39 0x1a242618cb9076a) (w 0x15610f8dbd0ca6 0x15205bc35519dd 0x1eec1898cff10d2 0x5dc47040558f3a))) (q (q (w 0x87c02a8cd905ea 0x14c25785e31852 0x1c6a02ac7970966 0x4b42198cff150e) (w 0x15416189110f8e 0x1e5c37c83df016e 0x12bc2f187b90f76 0x7c14f80530966)) (q (w 0x17945b18b108173 0x2ca41aa89111bae 0x38e25784b50bc6 0x5dc11f821f05c5) (w 0x33a208dc0e3016e 0x380468e417b868e 0xbd4259817b063a 0x14c07180b7059e))))))))) (q (q (q (q (q (q (q (q (w 0x220c08d85e3095e 0x7545ac8c248237 0x2dc071811b043e 0x46205bc4b50bca) (w 0x46e25a80e38bca 0x7e00f80b70171 0xc4c38689470be9 0x2e543858b1505f2)) (q (w 0x19e42f184cd0236 0x1be425786ff00a6 0x2e5205bc4b50966 0x1c24453842d19ca) (w 0x1bf437f870d0a9a 0x147c60e40b98df6 0x10b45d9811b94d2 0x179408d85b282f7))) (q (q (w 0x169c1aa844c8237 0x17942f1811b1176 0x161c1a081d883ab 0x1baa0ecc4b50bca) (w 0x946179812d150e 0x1c1a0ecc27103b1 0x9ae1ef887106fa 0xad40ec851b0999)) (q (w 0x94413584850bb6 0x1bfc2f181d5172a 0x1bec37e83df0e06 0x19e437c80b9016e) (w 0x12d4257801f00a6 0x18a42bb41d58966 0xd4c606881f066a 0x43406480a10d0e)))) (q (q (q (w 0x2b844d684c110e2 0x1c0c33c8b950e16 0x1bec1ef87010dde 0x17f2050c6ff0912) (w 0x16bc22686830ae6 0x5ec08d851f0982 0x1bac60e84890142 0x2dc05c81d50622)) (q (w 0x1be437e86fb07be 0x12d42f286790dfe 0x7c02984b3095e 0x1a0c336833a8143) (w 0x2de1ef84c110e2 0x339405cc3551bb9 0x2952086cd1d096a 0x1a0c2978c190d8e))) (q (q (w 0x26b42608871025a 0xc442ed84850f86 0x5ee1aa85f08237 0x46c2b984cb1645) (w 0x155c3e2817b00aa 0x1f1c1ef84330406 0x1ee43dd879d1be6 0x14c25984af0bc6)) (q (w 0x118202ac4b518d2 0x5d4090812506ee 0x9f42c08c1902da 0x79425784b5007a) (w 0x9fc2068ad8807b 0x178c2ed84af0966 0x734406411b8622 0x203c39387a90efa))))) (q (q (q (q (w 0x14c25989050aa2 0x43402a84af01d6 0x30840ee405581d6 0x15401e811b04aa) (w 0x4342f180eb042a 0xf61aa84b502f6 0x1c00481fb1641 0x282c05481208013)) (q (w 0x5dc0b98179164a 0x87c629823f072a 0xf40048b2717ea 0x17942f1835516b2) (w 0x347425a817b01d6 0x15603e88f0807b 0x1d42054cc5311e1 0x2d8c45f810d9a4a))) (q (q (w 0x2a4478807d16aa 0x85401e818506aa 0x17942f180a101d6 0xf600f8053095e) (w 0x340407080d90d25 0xeb433986a10832 0x2284323864506fe 0x2a612683df05c2)) (q (w 0x2a206cc4b31889 0x1e3c3bb84d30aa2 0x2a63ad87b30f76 0xb7c12682fd0edd) (w 0x31e433f85fb05c2 0xf7c4e38a4b026e 0x86c054821b18d2 0x12bc07584b309fa)))) (q (q (q (w 0x31a406c8053003e 0x2a625a810b007a 0x9344e240eb847e 0x46e2168a8314c6) (w 0x4865c384331825 0x2ae085801f0155 0x1e3c1188b41016d 0x7ec12140b78f12)) (q (w 0x359465f41758102 0x19a41a54177832a 0x2dc0bb890308c2 0xf7c5ad842d0812) (w 0x10cc0bb41cd98d2 0xefc02e8cbf0a4a 0x7340558129072a 0x5e4554855b11e2))) (q (q (w 0x5d4075807d02e6 0x31a406c83df0152 0x12bc085801f007a 0x179425a80530966) (w 0x358424480c480bb 0x31a41ef8177197e 0x2ae292816f0153 0x34c17e888b13f1)) (q (w 0x1bf41c6871f049a 0x31c2062c7750f42 0x35943758715177e 0x21ca062c0c507be) (w 0x196c39084d305fa 0x69c06287a30eee 0x22b44ff40c598d2 0x3666348b950a2e)))))) (q (q (q (q (q (w 0x1db436983bd1c25 0x36406287890f1e 0x69c2f284fd0156 0x333467840c598d2) (w 0x3112075cbbf15c2 0x34c0758129955e 0x31a45c381a71506 0x10d46c0829281d7)) (q (w 0x31405080eb01b2 0x12d42f2815f18d2 0x12bc02e80530966 0x3665cb87ba818b) (w 0x97a075ccd30db9 0x316062816f896a 0x5ce1da8997077d 0x2a2094c0d30251))) (q (q (w 0xf437e86f50412 0x2a0c5c38129003e 0x69c25984fd18d2 0x314232817300a6) (w 0x5bc257805d096a 0xf60d580aa803f 0x31c1888b1d03b9 0xf447a8cc5184a)) (q (w 0x12d4259815f0356 0xf603e823f095e 0x19cc34484c10cb5 0x2ae05b878c8153) (w 0x19cc05484cb0cb5 0x18a40558acd0c6e 0x2de0d58c69172a 0x2aa062cc950e7d)))) (q (q (q (w 0x57c5ca80b703ce 0x9040f68c690966 0x7c25781ab00fa 0x2ae02984b500ba) (w 0x241419180b30f5d 0x95458e8c1905f2 0x2b82059c6290356 0x197c3a5875901a6)) (q (w 0xb5411c86550166 0xd540b689d10a1e 0x23d46628c250746 0x2e5431480ab0142) (w 0xf464a803f018a 0x8fc12081ed0356 0x12cc25784fd1b6e 0x1742f28b5b00a6))) (q (q (w 0x122c03e84b518d2 0xcfc108403d803e 0x101c04983a300d2 0x122c03e8db70482) (w 0xf45768171003e 0x372201ec05d096a 0x326c01e403f915a 0x279400fc01f00fa)) (q (w 0x8ec231403d8b72 0xa2a029c13f155a 0x8540e780530622 0x7c0f981fb0b72) (w 0x954583405d807a 0x1a618885b905e6 0x3472049c0811621 0xd5461180a18be2))))) (q (q (q (q (w 0x15440508c288157 0xd5403480ab8156 0x16e410a808107e2 0xf602e8241007a) (w 0x50c57681b11165 0xfc40c1405d918a 0x2c41d74069803e 0x95c18681b9020e)) (q (w 0x7cc0fd80691a3a 0x7c02e803d0482 0x9e4177405d80f6 0x355458483611226) (w 0xcac197816b06aa 0x2faa058ca790102 0x347453c80b11aaa 0x28202ec03d00ba))) (q (q (w 0x2c1c12a828b06aa 0x2c9c2f083f105e6 0x28603f808106aa 0x2c64058c5751241) (w 0x194440f8d1d1b7e 0x61445b8cca8167 0x2dc05988fa816f 0x304c0498c9f0546)) (q (w 0xb4593858b1506 0x28417c823d06aa 0x20402e803d003e 0xbec6a3409380fa) (w 0x178428083f11632 0x8ec0f9807f0102 0xbbc12a81ce8143 0x8ec03f808107e2)))) (q (q (q (w 0x9ec6318d1c8167 0x123444940b784e6 0x2542062cdbf14ee 0x11bc0e3859f06fa) (w 0x1af43618677103e 0xf7c28780c51212 0x36fc6228d050aea 0x304c17c8c9f1a3a)) (q (w 0x9b458180b7018f 0x2845ad8bf50166 0x7cc0fc823b18d2 0x24e02e803d0126) (w 0x2863148b1b03b9 0xb9c53f839b018d 0x8fc0fd806905d2 0x31a400f82411762))) (q (q (w 0xa2c0f982408167 0xf7c2c28c44816f 0x31e2b6856b0492 0x71c2d083650415) (w 0x1b1c32a86ad0642 0x14dc29580c70d4a 0x15d468e8555193e 0x37cc3a98c131b7e)) (q (w 0x143c58c41298aa2 0x37cc094816b95de 0x36fc2ba8d1d0aa2 0x5ac60941299826) (w 0x4820b5cdbf1a3a 0x1684383842d12fe 0x5b6609857512d2 0x8b40f5862b0a79))))))) (q (q (q (q (q (q (w 0x19543638321018e 0xe5c0b686b70d5a 0x15d468e8555090a 0x10dc10540c79826) (w 0xc842d0859f045a 0x1b143618655103e 0x24a40b580c71212 0x15d4094877d0ec2)) (q (w 0x34746df8c9f0aaa 0x2dc13084fd1826 0x1c5205bc0b318d2 0x36fc64f8887060e) (w 0xd044e8850f1826 0x178413f85730b06 0x14c12a80a505a2 0x28406481cf1636))) (q (q (w 0x7b400f835500d2 0x484338405383f6 0x6cc4828c45170e 0x2bb457380c9030a) (w 0x88c46281431166 0x14e00f8c6900a6 0x1a647685511965 0x2dc05580530481)) (q (w 0x17404980b306aa 0x37745174053807a 0x347402ec58b13d6 0xf601e805306aa) (w 0x7c01e83550059 0x218c4ab87ae807b 0x24e0228c1280a7 0x1fea050c54d0f7d)))) (q (q (q (w 0x27da050c0a114f2 0x40441c40a58896 0x2de05088668167 0x1e12063c8ff1025) (w 0x182029c05310c6 0x15d4063405b80b6 0x1582030c59f0b46 0x2841a540c78b4a)) (q (w 0x4a6050887e8203 0x228a0b5c0a11045 0x28449f416d8142 0x5c6050895a82df) (w 0xf3a0bbc0a112f9 0x2844af41798142 0x3e050800e8307 0x28420d3c0a10885))) (q (q (w 0x28450741c78142 0x7560508456839b 0x2d920ecc0a10d55 0x28459c41dd8142) (w 0x7ae0508bf283cf 0x2562108c0a117d5 0x28434e42158142 0x9460508c248487)) (q (w 0x1f62135c0a117d1 0x284223426d8142 0x9c6050896284df 0x307a13ac0a10799) (w 0x2846e342798142 0x9f60508dc084f7 0x1fd213fc0a10f0d 0x284436429d8142))))) (q (q (q (q (w 0xad6050891e8563 0x35ca15ec0a10f15 0x2845fa42c18142 0xb2e050883a858f) (w 0x1ffa167c0a1066d 0x28447542d18142 0xb6605088fc85ab 0x234216fc0a11bf9)) (q (w 0x2844a542e38142 0xbd6050849a85d3 0x24ea183c0a11059 0x28422943138142) (w 0xc6605084fa862f 0x1f5a146c0a10519 0x284011431d8142 0xc8605084228047))) (q (q (w 0x2552006c0a10019 0x28400443298142 0x304c09085a28013 0x25da050c687103e) (w 0x2cac145433581a6 0x95a19bc96f0662 0x44a12bc32f061e 0xc3e1c9811107e6)) (q (w 0x7d219dc5510f61 0x143c49c433f99ba 0xcee19d87b48687 0x59a1a2c2fd176d) (w 0x28aa1a3c62118da 0xf8c080434b8376 0xd4657b8104869f 0x36521a9c98b02e1)))) (q (q (q (w 0xd6e03d81b905ea 0x1274110826d09b5 0x8862db84b10372 0x35b2016c01f0059) (w 0x12ac5c3426d803e 0x2be434586e486bb 0x153440843658a9a 0x2721b2c85706ca)) (q (w 0x1dc403d89b50baa 0x37c06b86550bd2 0x2684346806f00da 0x1f1421989791346) (w 0x1e2457b86d70f8e 0x215c1b287bd0ea6 0x12cc14784b118d2 0xcec25583bf06ba))) (q (q (w 0x1a2c255812080db 0x1d1c39586e70266 0x12cc2588c690f32 0x12cc3a1409d86ba) (w 0x1c9c68b8a4a86cb 0x7421b9c55100e2 0xdde4da80c905fa 0x1b843688ab50266)) (q (w 0x14a41b986d30d96 0x18842a8855306ca 0x12cc14784c50d1a 0x2741ae84330956) (w 0x1b421b2c4b118d2 0x1b844dc889906ee 0x1b3409985530752 0xd945df83bd0da6)))))) (q (q (q (q (q (w 0x12c4634809d0866 0xd7425584b3051e 0x345c24a8cb8813b 0x17543b485f90d12) (w 0x35c3b8807b0f3a 0x179406480df01ba 0x1d4c3de84b118d2 0x1c6c3c4846d19e2)) (q (w 0x35e19d84b315ee 0x176c2b482f905b9 0x2ebc27e85150ae6 0x121424886570d2a) (w 0x1a0c20a8ca71972 0x205c321881f112a 0x35c0b1861b0c3a 0xa3c2f183c10786))) (q (q (w 0x1ef403685550956 0x1c6c3c4846d19e2 0x10cc36b84b315ee 0x31a41ae809d0f8e) (w 0x1da2036c33b0962 0x1ec3ce80d78baa 0x1a2406480df0ee2 0x10cc03684c51342)) (q (w 0x33c43c48af70f8e 0x31a423685e5013a 0x12ac259828f0962 0xd143ce406d86ba) (w 0x1dc414c807b0492 0x17ec55a89cb0192 0x379c69f409d8c42 0x37626284c3085a)))) (q (q (q (w 0x642b98a4912e9 0x379c0b083010b8a 0x1d4c3de842d0976 0x157c0ea41618676) (w 0x13043e484851bce 0x3741da816115f6 0x1b1468e871b0bc6 0x1c6c57b809d0d1a)) (q (w 0x31a42368cf10f12 0x12ac259828f0962 0x1c9a04ec06d06ba 0x12c407140dd892e) (w 0x1b42a885531006 0x1b604e8d9d013a 0x2764cb8b6f12e1 0x32d2071c4b311d1))) (q (q (w 0x345c62141619bf2 0x23a4038c0711476 0x31a42368b3b02c2 0x12ac036828f0962) (w 0x10d426242998966 0x33c46a186ec86bb 0xd745c343658e7a 0x2f40aa437398d2)) (q (w 0xa9c0448245048e 0x186c30882fd159e 0x22619d88170c9a 0x1a0c1b983bd170d) (w 0x1b414c8cc7102e 0x12cc25584b1051e 0x22425f879c817b 0x2bec1e083c30f92))))) (q (q (q (q (w 0x1e2457b835d0776 0x2e5c37c87bd0ea6 0x12c463480bd0f76 0x1b425584b3051e) (w 0x2f614c88170d06 0x1c845df835d0dd5 0xa6440b8683017a 0x12cc14784b118d2)) (q (w 0x37a205ec06d0956 0x249a0aac7a30556 0x55403d8777049a 0x1fc409988170c9a) (w 0x1eec3c7872110b6 0xd9406780bd06ba 0x12cc255828f00da 0x5562588c6908da))) (q (q (w 0x4cc122c3a91131 0x33c3dd878f0e42 0x84199424798d2 0x1dc419a82a50472) (w 0x1e7431a862700f6 0x187431088990f9e 0x2cec3e384910112 0x1ef43a9878915ee)) (q (w 0x34cc5df83c10786 0x33c0aa8247077a 0xa3c634846d06ca 0x1b405e8b950966) (w 0x8619d84b10956 0x38a044c4971939 0x188459d816100e2 0xa3c634846d0d1a)))) (q (q (q (w 0x12c4255806d0966 0x1bfc5a586f880e3 0x2f45ca80710042 0x12ac259828f0962) (w 0x914634402180da 0x1b2c09980cf1342 0x3ac36486d30d9a 0x1b401086dd0dae)) (q (w 0x31a425584b3051e 0xea410640218962 0x215a038c61d112a 0x41205ec4c50a52) (w 0x12ac14640eb81be 0x6243f786e502ab 0x1ca43a28b6b031a 0x1f540de870882c3))) (q (q (w 0x24ca122c7ef0332 0x91e15080cd0322 0x212a10ac0e70429 0x1dfc05e80710756) (w 0xa4c0c987ab00f6 0x1d143e28709048a 0xd12038c7ef0faa 0x1ae205ecab510ea)) (q (w 0xdb421342459262 0xa3622588650fa2 0x29320dbc4af036d 0x1372147c8fb1032) (w 0xa4e01482bd094a 0xdea073c0e70849 0xcec2f742998676 0xaf619d833c854f)))))))) (q (q (q (q (q (q (w 0x1f3a17ec33b0cad 0xcec33043338676 0xd1619d8624867b 0x2fe21b2c33b0bd1) (w 0xcec34c436d8676 0xdde19d8c5886e7 0x5200cc33b0031 0xcec65240158676)) (q (w 0xe19d800286f7 0x2aaa187c33b061d 0x162c578433b80f6 0x4260af810886fb) (w 0x364a1bfca3d11ed 0xa4158438d895e 0xb8e2c582e28563 0xdfa0c9c1930379))) (q (q (w 0x2ac5d7407980f2 0x6f603d8d948157 0x272a054c4110151 0x4921c8c0df112e) (w 0xff42018791135e 0x2e7c5b68b18824b 0xc8c142876e8727 0x106433a86550c72)) (q (w 0xce619c8936850b 0x1cba199c3650665 0xa8c3af43a383f2 0xeb60d982e8874f) (w 0x27628b858b0139 0x2ebc0fe84ad041d 0xb6c02682dc83fb 0xb7626887aa809b)))) (q (q (q (w 0xd61b1808b0069 0x22e3e382a50df1 0xb4a1b1c96f0515 0xcc44b78565042e) (w 0xeee25584dc875f 0x270a1dfc07d0dad 0x1d521e1cd49033e 0xefc07243cd8cba)) (q (w 0x167a1dfc6e30aa2 0x1cac396857504b2 0x43c17c83bf0346 0x344429d832f0a1e) (w 0xafc16480951102 0x14e403d8a83053e 0x3ec0c281970b9e 0x1b9204ac1970b9e))) (q (q (w 0x6520cbc0951bee 0x23c404a81970346 0x1f456540958972 0x1e140cc8732832f) (w 0x96641785a08333 0x1ab419a89f50b45 0x105c33a866d0c72 0x34c1aa8daf069a)) (q (w 0x259452543bf854a 0x15d46df43cf925e 0xf3c44286ad0b42 0xde21e7c8cb054a) (w 0x2e1c4cf83c30112 0xd6c2f385751496 0x23a468e8dbf0066 0xf3c06685990216))))) (q (q (q (q (w 0xefc63488cb054a 0xde625a88e886b7 0xf3e33481a71279 0xf4e28b87731631) (w 0xfae33481a719c9 0xb1a1f8cbaf1a3a 0x36fc1be8cef0a82 0x1a1445485c106aa)) (q (w 0x14d42b982770986 0x265c5bb83cf076a 0x26da1f8c3f1175e 0xfc468e43f3819a) (w 0xd545508bae87e3 0xfac13b83ce87eb 0x12c426583f087d7 0xfca1f8c4ad170e))) (q (q (w 0x12b45c343f3854a 0x8a61148ac887f3 0x279a1f9c24d07e5 0xff64d1883d076a) (w 0x1ac07ac0f50481 0xaac2ab87c507fa 0x1e743e386f91a5e 0x17e406b43fd80f6)) (q (w 0x3cc07a806b107a 0x1794613879d07fa 0x10441bc83f107f2 0x12b41bc82af00f6) (w 0x12c41bc8c2d0962 0x232442788fa81af 0x210c62082e081eb 0x270a1fec6370c8e)))) (q (q (q (w 0x30b462289c90912 0x100e1fc84b106f2 0x8fc0f6821b118d 0x17e40b2806b0482) (w 0x1f1c6f9879d07fa 0xcca1fec771049a 0x12c199c3dd087a 0x101626084c30716)) (q (w 0x1a240b289d518f2 0x101e24485f90cfa 0x8f414f81ed0505 0xb8417c821b0656) (w 0x93431b86471192 0xa0c203871a8507 0xff408280db01aa 0x1ef43a987c70ee2))) (q (q (w 0x35c6168403184e 0xfc41bc84b10822 0x101423840d787f2 0x35438d848908e6) (w 0x1a240b2816301b6 0xfe41bc85f90cfa 0x1f1c3a987bd184e 0x712201c41107e2)) (q (w 0x176c10141c5861a 0x37cc13b842d074a 0xb7c2ad8123004a 0x963e38395038a) (w 0x159405a84eb084d 0xbe421683b505e6 0x1a0c0ad84c10986 0x11cc33f86770c2e)))))) (q (q (q (w 0x21400180430096 0x32437c80c3004a 0x178c0b281631b62 0xfc41bc84ad096a) (w 0x309c24482810ea6 0xa2c12a809907f2 0x104406b87890962 0xe2c1c08332804b)) (q (w 0x11cc23884c10986 0x186c40b88cf0d06 0x1f1c3a987bd004a 0x1044613848907e2) (w 0xae2012c09907f2 0xa7c6f98c4d0186 0x19ac448842d1a5e 0x88c588802501b6))) (q (q (w 0x309c1fc83f106f2 0xa0420880d70f12 0x327a012c1ed0516 0x10e17c821111f6) (w 0xe2c21e8345078d 0x233c34184730982 0x21430d881707ba 0x20c0b28c390d82)) (q (w 0x88c012824100d6 0x155450080431626 0x178c2918d1d0f86 0x1f1c3de8379096a) (w 0x194c06b878907e2 0x104461384890806 0x12c35507f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,23575307942155871548686342),(4,1040430481244676231),(6,869296444452053131),(7,98967590600851),(8,657604719695413264),(10,29233222134314316329594321042099601097795785900042),(12,309515236545769524621889232925),(15,15503974559),(16,122610244862096),(17,5050929125818863005205224775360652),(18,38385981887997267054016236139829239834),(19,36890458415883496521294012752573137040),(20,16980386015),(21,8892339555959957332059),(22,1040455773099319455),(25,14429937823),(26,1188994835135143942),(28,139103053217825),(29,139103053152289),(30,1040449174217523359),(31,616568497062355377069305020568),(34,16711999696),(36,1139534415615213601),(38,1414163272303001611),(39,12618009843415447429145),(40,15101321425),(41,138551351525437),(42,1008911880318738465),(44,16846266539),(45,1663115),(46,9298280541963484414166),(47,9224371956933029675212),(48,931007081019835672894481694776),(51,139104395567159),(52,16911966269),(54,1004423125910364304),(56,8855446079355464384624),(57,1135030262003892257),(59,11409694859),(60,8265109702514378547224),(61,1581239),(68,37783396411920545747304477),(69,1116976275706552375),(70,621511189427015803494387097747),(72,9334921783996650299422),(73,15503851640),(74,9664471073),(75,7969808679346279465096),(77,106115490029747),(78,76171514199764864186646672),(80,13024518331898813669432),(81,2028471242300489109506482273075206),(82,9076811512392851906713),(84,8701708382996231855811773403160608),(85,124259176710316),(87,94905288935630121780789279),(88,1693481561385541688),(89,1108003718316875911),(91,139103321661585),(92,1121528813870325974),(93,4612231001816558919705),(94,29318849468124207614500886),(98,16912195675),(99,1121532113076453561),(101,11611136139),(104,12953493537),(107,122609975386144),(108,1008923974476439630),(110,68726591070301),(113,14967070750),(114,106114483224718),(115,74357129233564152391475347),(116,1121523866068074662),(117,58333880795617299873914906),(119,1130530514425798827),(122,36572404390320531703070746),(124,7932924208294927843466),(125,106115221414041),(128,14228750536),(130,58332847759922129178673174),(132,119859249930267),(134,7084207325725359611937),(135,837748702038147105),(138,139105066647718),(140,1121531563320598742),(141,65590940738811861810855958),(142,2040041),(144,136354474958935),(146,527426234951974958342899630214),(147,83566574952471),(148,139103322218696),(149,614090803631881119930512515220),(165,27808651527870649867649046),(167,14020088512495348850715),(168,69823804979427492749647927),(170,123709756219537),(176,1080984317696278561),(181,119311441690777),(182,139103053766856),(183,67103316034431699526033555),(184,123709622509772),(185,1121523315841826897),(186,127005002817671),(187,1040430481446068370),(188,132506252378321),(189,132506655047849),(193,136904298930380),(197,9187586561771992162464),(199,86871620321313),(201,3579060206902305873945),(202,1966108),(203,716152614832652422),(204,7084387480703087362081),(211,136903762043084),(212,5387097863744825597983),(213,123158188458017),(214,9150593972439249518625),(219,123705729695889),(222,9298276011972557537432),(227,1085491220020125856),(230,8892344075504718610592),(231,91819019944070),(232,571983612040409045366091284506),(233,1121499123901980838),(234,136903761952921),(235,1000293334364073784938147889181),(236,98968060395688),(237,95117554827398),(238,123709286916241),(241,76171476657679745545601056),(243,132506722246868),(244,16510533801),(245,842273747646120104),(250,139102583791803),(251,1108007568822165639),(254,123710024900743),(255,1035927981128999046),(257,5111781304270628213411732624179232),(259,4612122915974116999197),(260,9187564043225508806808),(261,277330306866150144393750085666),(262,12618009843414642122777),(263,127008560038054),(264,106115557187752),(266,609133602865824977131484160147),(268,105558351028255),(270,32040223802813787805122570),(272,9335065931624144707743),(274,102266125508746),(276,127005875413142),(277,36574286156377732552253472),(280,1008911882129981473),(283,76473782548150619974631605),(284,1945691385445941304),(289,609133602865829483479890985095),(290,19647221536770239666298902),(291,4611978784842451247129),(296,98967590625448),(297,9076626847213997572243),(299,132504104689824),(300,36574286084316839711006742),(301,100067639189650),(302,9335115471767855325330),(303,127008560038071),(307,14020088496554242416693),(308,124528251687765581784162329),(309,1085494518890602715),(310,123160268890208),(311,1139534415615697111),(312,123709890977992),(314,132505379938449),(316,1139544860841803964),(317,136902151184556),(318,1139534415279677585),(319,1013430876665798801),(321,1927646747346526234),(322,31905163512812197951481212663652155414),(325,12081004712),(326,557138005189574077444217012358),(327,299607786041985620508739362830),(328,1121528813870129336),(329,1139534415212970144),(330,37389040611228483354066910387989774470),(331,136904701657257),(332,1823976541990764550),(333,74357534931311790071791766),(334,74357424422005027328680136),(339,1841990940500246534),(340,106390084357094681826557981),(343,123159932690463),(344,1139543211977146528),(346,5071159539824174481587958929670297),(347,1139513522277163178),(350,1805998431794724936),(352,1085491220087267537),(355,98967590600871),(357,8892344074405139906772),(359,76473450434699150415782092),(360,869296444452053127),(362,1085495068377948360),(364,9298280541963484373192),(366,1080969474289303585),(367,106115422748825),(369,9187564043223227007144),(370,7932852140254388469906),(372,1085491219952566425),(378,1121528813467689120),(381,1126002723327918234),(382,1824012830304206920),(387,8892344073855115559072),(388,58280626593883),(390,8892199941071967682713),(391,25577393817150391245278141298661327990851740188678),(393,75263934305763911932313745),(395,9187564039927511089312),(396,8892344075504718454937),(398,1139543211977171104),(400,869282699684290705),(402,19647258430245742634549270),(404,1013431426891849943),(410,11437526309087280939033),(411,106115355738272),(412,1135039610202046633),(413,869298644482064438),(414,1837523629186318408),(415,1139537714217492667),(417,576917841703399128648537866269),(419,1950149900264267798),(420,1445757738725859350),(421,136902150922385),(423,986406530055766216),(424,3914965614954834385880049795719190),(425,68010268698602847581249681),(426,227),(428,8560329705973458714759),(429,4990044757899924301755485633568793),(430,12986944724889504055321),(432,12953493683),(433,106114416181408),(434,1751918947952836614),(437,1108012517094400166),(438,15089589791726120427526),(439,1121531562716274869),(440,1135044011805515977),(441,33853944816845430664527916),(442,614074480365872303686606577696),(443,15053106169082507141192),(444,14967037982),(445,15052993577442018517068),(446,1121528813870399654),(447,123155906756641),(449,981868291314892833),(450,8302021236950171861131),(454,1013430876934512799),(455,37781108803955435071840278),(456,26297162157928485549760538),(457,9298244490073432490123),(461,9224371956382669422730),(462,36574286156377732552261664),(463,75264487721597473333584016),(464,86868532928545),(465,1121528813870047413),(466,16175046873),(467,931024605758134528724196319254),(470,1085491219952558233),(471,74962293083605374415929496),(476,12987052816778052313120),(477,1013430877135962272),(479,74357460847045687319650329),(481,6509830169),(482,131947905556497),(486,131951194357894),(487,1121530463808970967),(489,1135044011470151864),(498,9150593986729276547159),(501,1121528813870309557),(502,36573363742594709521121305),(504,136904164696096),(505,36572183006858804033962009),(506,16510681257),(507,16107618358),(508,14967038048),(509,1139543211574140983),(510,614076294639856274589303955482),(513,129665522369842657976647706),(515,39187861982148411100706001112457516747945458941958),(525,9298244507116600918155),(526,74961444461316536346796064),(546,9076798001594171072659),(551,55011954648223085820502150),(558,1085491220153893009),(562,1117015867454570648),(563,74961702850856956909060248),(564,65893541556449403055038496),(565,5050916748232006472816148891484312),(572,14832787611),(573,16926990841650492131688462),(574,11141374097),(577,8191340768108727459987),(581,127004935708817),(596,138553297944777),(607,139104932995265),(612,8043618185727237677083),(613,14630527069),(615,864793393640243233),(616,1080950779504238625),(624,8191322748760469225625),(626,1116950988214444119),(627,1139544861244612796),(628,106115490029721),(634,185596734851906820542770297694964792779274176856014870),(635,106692020515468872425857046),(645,574471886302310373981977960519),(646,981886983951990811),(648,105563720646689),(649,819708464737247286),(656,963870386419859479),(657,127008761372807),(658,16107651130),(659,1117020816129196200),(660,106690950599804599530684447),(662,126035128903319903525101618),(668,106114214789273),(669,106115422855328),(673,105563317993505),(679,1139544860908855483),(683,36574175444400737622622240),(684,123158188507169),(686,710606902247952746125117874198),(695,1666395639909113906),(703,9335065931624077754572),(708,138554908500148),(711,9187586566722344992982),(717,104878779373510317423648799),(725,1008905284121591904),(730,5387097863744826122273),(743,83572548182049),(746,105558351257659),(757,1666400589724663858),(758,1139547061341610189),(760,1085494518957654185),(761,15089887040847405711394),(765,3547451),(767,3285257),(772,3350805),(773,3514649),(774,3547417),(775,925724),(776,3416349),(779,3547421),(780,1035948325248360595),(783,9298280541963484332243),(784,3547423),(785,1035927981464371334),(788,1116998272919207993),(790,139104731513019),(791,5050916748228279694518374927654944),(792,2892087),(794,3449143),(796,3547447),(799,3350841),(800,3383611),(801,3416379),(804,4612231004014038671389),(805,810742502202261534),(810,3547457),(812,8302034742800446333073),(815,80273610948636),(817,1116972981198831736),(818,1108012516288807055),(820,136905372786893),(822,3383639),(832,80273610948714),(836,3514721),(839,3579060201952221806617),(843,9150593972440189042721),(852,1085491220019667089),(863,37783396389389903294038048),(867,3383667),(871,4464634531228745654297),(905,999887088878035089),(910,1130540411842420905),(927,1121528813870301384),(935,1139548710609158337),(936,864771402066083904),(938,80273610948686),(940,981864992377716826),(946,12765556774406822780959),(956,1139516820744831129),(975,103371201321342811081539606),(978,1013428127618302105),(979,15436611648),(992,9335178522162168692904),(1024,1008911880251703329),(1026,1966310),(1027,86871284777103),(1035,3383583),(1037,37783396411922746649804832),(1038,10551947470165694996502),(1039,3449209),(1042,26599578134303431016497166),(1044,36574286124865180886564896),(1045,309512515282083774287235506198),(1048,36574286124867380379582496),(1051,623997044324446744169978454216),(1052,1107987775196676231),(1055,123705729663121),(1056,609136020754371208081289920646),(1064,309514328670813196232205615135),(1065,127558852821175),(1066,1121523864993988761),(1067,16107421726),(1070,137454457438423),(1071,968361891486449817),(1072,968361891486441614),(1079,37783211994006760236449824),(1084,1134987379708313724),(1085,1008886590141939808),(1086,137451907014829),(1088,139101174341792),(1089,15503646890),(1090,3383607),(1091,36574286156372784414244886),(1092,37783396371375504784556064),(1094,8080538682834816122944),(1095,2810167),(1096,16926990787607296603275286),(1097,876572),(1098,3449175),(1101,37783396384898398025883670),(1102,10588822942266880737311),(1103,74962477695182193261224102),(1106,9150593984536427307062),(1108,3416445),(1111,16107700288),(1112,15571148983),(1113,999887088878043275),(1114,986376289995923603),(1116,106115422945453),(1120,8080642278820653785222),(1124,1414163272303042586),(1125,139104731513051),(1126,986406526632845459),(1127,3416411),(1129,1558296054712688666),(1130,623996741465752980959711903776),(1131,123708011643033),(1132,121508115685522),(1134,26599578080260235488075790),(1136,127005875323022),(1137,15436333086),(1140,1294366),(1143,309521583664748077784295014425),(1144,123158188392481),(1145,1008926169741123611),(1146,12550545547),(1148,1117025214578606248),(1149,11806461178467179749408),(1154,138553499271261),(1156,1711436585998450748),(1157,37783211921949166198521888),(1159,1135011022429954220),(1160,1126002723596443802),(1161,1112491924714332314),(1162,3121529),(1163,4464634533428104454169),(1170,1135043456143368222),(1173,8265127720761850642528),(1174,4464580488031405129753),(1175,1396148323836420118),(1177,37781330205429911982964758),(1178,1116976274834137143),(1182,1121530463808970968),(1184,8191345281055680061587),(1188,138555109056590),(1191,1085491220154286240),(1193,1139543211708735677),(1200,137455665397975),(1203,127008761233591),(1204,13872514559909296537625),(1206,1085481872359006368),(1207,12953493664),(1209,1013431976446238880),(1213,1013412731167121555),(1217,15637889193),(1222,1135044011470151851),(1224,11806479192865420607517),(1227,136905372786896),(1230,16174096465),(1232,29319698112917294823981078),(1234,137455665471710),(1235,1121528813870399702),(1237,999886538719543441),(1240,9076748446053338235030),(1241,15503655095),(1242,1499200),(1243,16926990841650492131721238),(1245,1085494518957400233),(1248,1139540462861721661),(1251,28),(1252,29319845736435318991872026),(1253,10551929453568162258970),(1255,9298276038363923882136),(1256,9076843046387410714824),(1257,11409776786),(1260,11437373169657520209951),(1262,127005942538291),(1263,9335174030110903509197),(1264,1966186),(1266,137454457438391),(1268,1013428124329910414),(1269,9187564043226314358984),(1272,1950091627960139831),(1275,9076770979996205572249),(1277,11806461196059701379097),(1280,1085494518957662409),(1283,8523395679932774531207),(1284,103916064104594),(1286,29319845686869884500394006),(1292,75566055066689026934325386),(1293,75566055071195379367837900),(1296,819734300642762767),(1297,37782916796570231252451357),(1298,9076635854412245549202),(1301,136902150979737),(1302,554644893416712428833380450318),(1304,9187586561773535764633),(1305,11806479192865622130720),(1306,11806479192865622065184),(1308,1139547609687875765),(1312,122608500039853),(1313,16175169617),(1317,1523770),(1318,10551929453568162258958),(1323,12987052816778589241376),(1325,3615971714397513334806),(1326,215426352729881618392866275342),(1327,1121523315305160857),(1329,1540281106246066198),(1331,74357129084918423297974419),(1333,1245208),(1334,2398324455051618361358),(1338,100616723685511),(1344,12214689846),(1345,1490998),(1349,135805324288170),(1351,11141259399),(1352,15503450247),(1353,135805324288142),(1356,1932094273827299398),(1358,12483657894),(1359,12953550881),(1360,1108013067185963177),(1361,37783396371375504717447200),(1362,1049465169229701254),(1364,15503540393),(1368,1130522268155568263),(1372,74357129233564151586283658),(1373,4990044759108075033841701747089430),(1375,138555177181353),(1379,1126002723394896011),(1380,127005942538390),(1382,1396148323836420134),(1385,968376734960574611),(1386,968361341193633816),(1387,986376289995858059),(1396,1269899),(1397,75566055066689030155616402),(1398,963870386017198219),(1402,12617969311018801094687),(1403,102265185222683),(1405,12987070831177165439005),(1406,26296202859679909463449614),(1410,999887088878035079),(1411,9799024774),(1416,102815814008966),(1417,137451571470506),(1420,138554640236716),(1425,36574286124867380446691360),(1427,9076838540038198575238),(1434,8264857502583775559738),(1439,138004280434854),(1447,56826413423925238221193367),(1454,136902151053472),(1456,4990022473165680938130737479221394),(1457,135255434215559),(1461,1080950782188978209),(1466,132506655137993),(1467,136905372827879),(1474,9335174027362191507637),(1475,1835104),(1480,986380138286637190),(1482,1117015867252736089),(1485,1008923974476578905),(1487,1360011),(1488,9076635854963142459558),(1492,8892344075503443116185),(1495,230),(1504,15906324646),(1515,37783396389387154447810586),(1521,74962477717695242857513110),(1526,12987593253132591366176),(1527,9335178537559492362413),(1528,37783396384898396348194841),(1533,12953518113),(1534,120409073991835),(1539,529893348768457662137108791310),(1541,127005942538418),(1544,123708011520153),(1545,2031736),(1546,1040449723772100767),(1547,9076838540038198714502),(1548,1139513522210095258),(1553,98967590600810),(1555,122601586999374),(1556,98967590600782),(1557,1085495064350826639),(1560,119857371111451),(1561,91269264130182),(1566,11437373169657520111647),(1570,1785946),(1579,1135044561225973947),(1582,999887088878043281),(1585,1121530463808970936),(1586,9187586568371209511065),(1588,1753174),(1590,1359887),(1591,1135011022429954190),(1595,128108541165738),(1603,106114214781081),(1604,1878034033922203674),(1605,14020088509750865256508),(1607,126456052400296),(1609,10403037323),(1610,132506654941329),(1611,67708037117566510790017174),(1615,1572928),(1624,26296202859679909463449626),(1627,1121528813870096557),(1628,12987052816778924843040),(1633,616568497505045712391198146712),(1635,10201194520),(1637,83572547919905),(1639,103372308143962049745707030),(1646,1139537714217672891),(1649,119852002402331),(1650,1121528813870317752),(1651,119857371897991),(1661,98967590600732),(1663,123158187851809),(1666,138554640236733),(1667,1135026959979126877),(1668,2213875032013177929754),(1671,67103131445364080509722713),(1672,1085495066498539680),(1673,837722860897443871),(1676,869262905857409130),(1678,240),(1679,106115489800337),(1681,106115221364881),(1686,86871619936289),(1687,1116976276981882958),(1706,138554640228521),(1715,1139537714217705655),(1716,76473708761173775380611253),(1717,8302034751047320739985),(1718,15436873824),(1726,963853891262038105),(1730,118208171548817),(1731,684613669787197518),(1741,16106995791),(1742,1966159),(1744,9076798002144061022343),(1747,27808651527885493341773846),(1748,58280223432731),(1749,105563720712225),(1751,4990044759108075033841701679734806),(1754,15828441442210022670414),(1758,96723289783473781921480736),(1759,2064508),(1761,72846082666532452210057249),(1764,616568497062287809880083726488),(1765,15503646777),(1766,1108012516288807057),(1769,1040455772025577638),(1779,1139547611097399374),(1784,123708011643025),(1785,1116998272918601785),(1787,9664602128),(1791,2023639),(1792,9224493565668645888173),(1793,116010692018355),(1798,26599578080275080573018134),(1799,26599578080275080573018137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e68e851b07e9 0x21f46f98dbd0f39 0x945d74085843e 0xa042018653010a) (w 0x178c1f880d70f12 0x17940218bae804b 0x10c012871a8087 0x309c09a871a804b)) (q (w 0x7ac07c40858822 0x220c0fc821f0446 0x2140128771175e 0x35c3c483790086) (w 0x10e26589c8804b 0x12b401282af06f1 0x2a7c2ac40258962 0x2162568025096a))) (q (q (w 0x342204ccd130e65 0x8f40f680991862 0xcc4145829f045e 0x14e417c82df12de) (w 0x156403d8a83030a 0x12b425883f9010a 0xfe2042c4b5004a 0x9425a80851a5a)) (q (w 0x12e403c85ce804b 0xd4a03ccb870786 0x216012827d04de 0x30e369819b0e2d) (w 0x35e372819b0e51 0x4d6374819b0e59 0x56e395819b0dcd 0x16341b88837073d)))) (q (q (q (w 0xcc01c81bd038b 0xe340c2802509be 0x1924307403980f2 0x4d419480d70706) (w 0x30c14984dd075e 0x2a0c224815b0066 0x1e401c8a6b00f6 0x3472061c025030a)) (q (w 0xe40b880c30792 0x214637403980f2 0xe46f8832f00fa 0xe60c280790066) (w 0x16b421085030479 0x35ac14e840b07fe 0x11242c680230626 0x6f40ef822f046a))) (q (q (w 0xcbc13980250636 0x183c5b540239be2 0x61c67d82171632 0x29ac01188e90a76) (w 0x61419782730072 0x4a426d40239be2 0xa4c1e583d102e2 0x63c0c280250046)) (q (w 0x8e01c837f0072 0x137c4b984a907b1 0x9422584db0092 0x37da01cc1850046) (w 0x5840ca88570312 0x340d440398072 0x17841218215052a 0x25cc29d8c11056a))))) (q (q (q (q (w 0xffc5d488e90582 0x136c26f8179081a 0x940c280230896 0x1e402485bc80f3) (w 0x136c01c84df0582 0x94011844b030a 0x21601285e680f3 0x36002800d0529)) (q (w 0x941af816f0351 0xb4407880268187 0x149c688800d0186 0x304403c80850b22) (w 0x7145d488e912e6 0x5e420683ff0092 0x112c26d84df0072 0x3601281850046))) (q (q (w 0xad459f88f5039d 0x2172013c1550a76 0x55460880270b7a 0x11144b98243053a) (w 0x10342058c650256 0x137c1ea84db03ba 0x9e01286590896 0xf5401385911009)) (q (w 0x124225802509be 0x112c006802509b6 0x16aa006c1850046 0x9e67d864b031a) (w 0x125c48489f10d89 0x220429d80730132 0xb1416480270e8e 0x1ec5418185053e)))) (q (q (q (w 0x1cf454f82f90046 0x9e5fd870f001a 0x224a01cc3a10fd9 0xe601c8b87031a) (w 0x36068800d004e 0x3a013c3570201 0x8844954049990e 0x2c14024814d0b6a)) (q (w 0x218402b80331102 0x343bc802509c2 0x3b44d581850046 0x1260118025001a) (w 0x1ec16281ff1865 0xcbc117823c80e7 0x16440ff8073001e 0x94270886100ae))) (q (q (w 0x340688331058a 0x1ce011818500f6 0x7b4684810f1669 0xbe41178d85047a) (w 0x3c569829f025a 0x2a0c0688331058a 0x138405a80a500f6 0x614011802500e6)) (q (w 0x3e0c2832f001a 0x10b464589150b41 0x94052842510f6 0x26ac092407981da) (w 0x1d6403c83ef0682 0x15d402b80ed004a 0x1e40a3890e80f3 0x198c0ed8a9f05f2)))))) (q (q (q (q (q (w 0xb24039800f10f2 0x218402b8331053e 0x9400684e1030a 0x2182007c0490046) (w 0x8c006800f0102 0x940c0400d830a 0x3e07e8081030a 0x1562011c1990f1d)) (q (w 0x3428840498896 0xdc6d54073801e 0xde007800d00e6 0x1ce007800d1b55) (w 0x25c09188d909b5 0x9403980f10896 0x1e01b8007030a 0x1c01bc00d0ab1))) (q (q (w 0x153416e4007801e 0x36ac0aa8510801f 0x5f2039c037001a 0x332c4574079804a) (w 0x137c24c830703ba 0x61401284db12e6 0x332c3a84085801a 0x5c4194827f070a)) (q (w 0x233400380850882 0x340c2807901da 0x29ac56a89aa80f3 0x197c0d0819d0022) (w 0x9403c8145111a 0x6144668007001a 0x11e40e383cc8023 0x6144668007028a)))) (q (q (q (w 0x2b540be40118022 0x1c012865f033a 0x332a03cc185119a 0x61403c885f15ae) (w 0x66c56b86d480f3 0x1c643a8885f14d6 0x2334003800d00f2 0x460088079830a)) (q (w 0x24aa03cc07900e5 0x4403c8145021a 0x340c28073119a 0x36144784011800e) (w 0x150a039c00d0356 0x29c1464079801a 0x5f402b814d016a 0x9403c80ed13d2))) (q (q (w 0x1cc0088007030a 0x61401284de8023 0x1c07b819680f3 0x1e0088073107e) (w 0x1d40128c9318b9 0x1e0088007030a 0x134442b854d0431 0x1c00684cf0023)) (q (w 0x34003851107aa 0x1e400680070ab2 0x1d60c287a480e7 0x3400380730ab1) (w 0x126003800d0092 0x1ce15589b50c51 0x3400380491b55 0x340858daa800f))))) (q (q (q (q (w 0x12403a8a6a8093 0x3c3ce4049806e 0x3401b804907aa 0x42007c00d0a22) (w 0x3c6d5844b1b86 0xcc01b8025001a 0x6943934007800e 0xc84383400d8f52)) (q (w 0xe840d1819f0dc6 0x360c2800d0e4e 0x308a007c1b10641 0x1ec3be877900ce) (w 0x27c2008c1b10a72 0x1a34393829f0602 0x1f0c1de84c501f6 0x1b8c03d877d001a))) (q (q (w 0x2784008880f001e 0x162c27287d2801f 0x2d434040118b22 0x27dc2708a0700ae) (w 0x6c4012886101da 0x10cc515880c806f 0x440d880370fa6 0x3e0078baf085a)) (q (w 0x3c3ca81b105bd 0x114408e8a30801f 0xac3f040118b1a 0x179c31685bb101e) (w 0x232c20387e0806f 0x41440780db01aa 0x93409980190506 0x347439380370f2a)))) (q (q (q (w 0x12e43fb87611bfe 0x1d0c03d877d001a 0x444068025001e 0x12602c88f88023) (w 0x7d46838da90295 0x1ec3be80df001a 0x1f841ef800f0e86 0x369a02bc0110fa6)) (q (w 0xf7c02b87950612 0x1f4c06f800d0fc2 0x1d0c03d877d0022 0x340754057801e) (w 0x3c3a180110fa6 0x1d603d877d0f2a 0x1d403cc1330e4d 0x1d63ca800f0e86))) (q (q (w 0x1c9a042c34b0dc5 0x56200cc7430032 0x814156826504c6 0x184406f8cb10512) (w 0x272c30e86350c36 0xcb40dd86e2812f 0x5640ab82f900c6 0x93c12582a7017e)) (q (w 0x1d84304863f012e 0x186c308810b063e 0xb2403d877d1396 0x348c3714063901a) (w 0x52458840a58782 0x56417c82f305e2 0x4124824b017e 0x181403180970026))))))) (q (q (q (q (q (q (w 0xbf415e837b0c7a 0x283421782c9014a 0xaa424b8431101a 0x1844341872715f6) (w 0x1fdc4e5861b102e 0x37c085831f001a 0x1d0c03d877d0fa6 0x203c02b85bb001e)) (q (w 0x6008807503ea 0x57461e86350c25 0x200c371806503de 0x297c69182ad0be6) (w 0xbe41858c230402 0x92c45c82f3017e 0xc7c3fb87610492 0x1824085807b0efa))) (q (q (w 0x4e40687270c7e 0x2214526801b0511 0x99a00dc0df102e 0xa2410282ad03ae) (w 0x212031c0df13b2 0xbf4031406580de 0x130c30e80a50c6a 0x1af40328683149a)) (q (w 0x4bc1b680130036 0x10cc218880d0e4e 0x1fdc3b0842d085e 0x1ec3be831f001a) (w 0x1f4c00787430216 0x7d440780570b76 0x4096801100ea 0x7415340138c7e)))) (q (q (q (w 0x2bd420b804707c2 0x1a0c310866d149a 0x6e06f84c10d1a 0x10cc00982c91019) (w 0x1df400687610036 0x1f4c007874300f6 0x2032009c0010022 0x3414f82c91036)) (q (w 0x1d40fa880f0fa6 0x14a43e1401b8022 0x342198cb9008f 0x3c3a1807b0efa) (w 0x1302037c0110fa6 0x1ec3be800d008e 0x3c3a180110fa6 0x5741cc85c6808f))) (q (q (w 0x92c17980bf05f2 0x180c31d80630492 0x293403283650532 0x188430b86391152) (w 0x294261868d0d0a 0x4bc023842f06f6 0x1bc40687270262 0x1fdc3b080130036)) (q (w 0x1ec3be831f001a 0x1f4c00787430216 0x7d440780570b76 0x4096801100ea) (w 0x1d40fa880f01ba 0x3dc21240018022 0x25845cd400f87d2 0x1c1c21f880d0972))))) (q (q (q (q (w 0x368412040118002 0x1d8400c40139562 0x9342db880f0fee 0x16ec03d877d0f2a) (w 0x7fc12040198022 0x15344058339013a 0x1fc45987c3036a 0x640078681028a)) (q (w 0x442db85bb0026 0x2e6c21f880d0b1a 0x1c1c03d84b9085a 0x12fc04e400f8002) (w 0x6d42a6880b175e 0x1f0c25c81451166 0x187c31183928023 0x10a42a6880b097e))) (q (q (w 0x40c3e1858d16c2 0x2c03d80050022 0x46440140118002 0x1f0c2a685531016) (w 0x4c2c58bae8027 0x16c57540118022 0x662f0800b15d2 0x642a983bf1005)) (q (w 0x4383877d0fa6 0x1ec40687c3001e 0x273c1ad8aa48037 0x1403d88cb173e) (w 0x1c1c3be80479b36 0x20343e1800f0002 0x6c6ff801100f6 0x37fc02340118022)))) (q (q (q (w 0x1df425c880d08ca 0x3c000870700f6 0x106a00dc0110f86 0x202c25f86690c46) (w 0x1403d81a70a9a 0x6c00887c30016 0x6c00c8012800b 0x9ec1954005800a)) (q (w 0xcaa005c87d0422 0x8941178233018e 0x12fc55f800b191e 0x4c2f0858b100a) (w 0x8fa005c00500f6 0x2c6468883d7011e 0x24c5008669131a 0x27842cc8baf023a))) (q (q (w 0x12e44b085b706aa 0x16441ad400b8016 0x2c406800f175e 0x1ec3be80010e0e) (w 0x1e541f987428023 0x11fc4a0812d0282 0x18e449787948027 0x15cc33a880f0a9e)) (q (w 0xa94367804f0176 0x1df4000870701a6 0x2043a1401980f6 0x4b43ca824107e6) (w 0x1d0c06e84f48037 0x6c0fa8147101e 0x4c096868103f6 0x12e400c83db08fe)))))) (q (q (q (q (q (w 0x34c1528005001a 0x17841aa80110fa6 0x3c005880d06b6 0x1ec3be80010e0e) (w 0x130427b8830800b 0x3c0068005090a 0x34c005880d054a 0x438380110fa6)) (q (w 0x122002c07b0efa 0xdc4e78c771306 0x165c03d85e71196 0x14401854b1016) (w 0x400584b90022 0xeac46e400580f6 0x2e294835d0752 0x1f4c5cd87430f86))) (q (q (w 0x12e400284b10966 0x1c1c03d877d001a 0x18c419a40058002 0x2a7426581ed0982) (w 0x23ba007c1f500ce 0x3c40789cf0a1e 0x202c3f08599054a 0x1c1c3e980050a9a)) (q (w 0x3403d877d0002 0x1e545118726801f 0x2ddc01583b50a6a 0x3c4068d190126) (w 0x154c2a688031016 0x143f0800d0972 0x1a24141400f8f86 0x1c9c26581370982)))) (q (q (q (w 0x1e543f0807b0efa 0x945d78591006e 0x1f0c2a6880b001e 0x3e25c8005001a) (w 0x12fc2f380370b79 0x3474406858d004a 0x45cd8707087e 0x625c8005001e)) (q (w 0x1eec15082070e35 0x1442b240058956 0x460128c68801f 0x9406c85511735) (w 0x1be42a88d7c8027 0x940088c130872 0x347408e800e8033 0x4e00c80130037))) (q (q (w 0x5200cc025096d 0x4ec32a86210c1a 0x561ae89a10d1a 0xae00c801f175d) (w 0x1eb43e381930e8d 0x2ebc1a68966806f 0x9a4336841706aa 0x127c13a8020808f)) (q (w 0x19544fd82f90bb6 0xd74414868d0ae6 0xaac2f18047076a 0x1ccc0c987888043) (w 0x846df888905fe 0xbca010c2ab0966 0x176c23b81e903d6 0x19544fd82f917de))))) (q (q (q (q (w 0xd74414868d0ae6 0x17942f18047076a 0x12cc01b80210556 0x1812010c02500f6) (w 0x30400b80350bfe 0x44c20a8417013e 0x19b424783270222 0x20a418186550c1a)) (q (w 0x81c35b86ad1646 0x36fc4b485751112 0x12cc01b82ab0042 0x33c474401780f6) (w 0x155c03880170043 0x12cc01b80250556 0x1ec00980110056 0x168c287850a802f))) (q (q (w 0xd1c33a86b7082e 0x35b406782ab03f2 0x5c39e87f10f76 0x4401584b3136a) (w 0x19b413440178026 0x1d1c00587c6806b 0xea44d040378f02 0x1c543b681330d1e)) (q (w 0x1dec0bd832b0676 0x1dc439883f70aa6 0x148414f82a50c52 0x31a401584b3006e) (w 0x11e0098025002e 0x1263b6800b0f11 0x741ae830f0981 0x11ec09d860b0d12)))) (q (q (q (w 0xfcc3de87530c6e 0x2c707892f049a 0xdc29080491506 0x5c634802b0966) (w 0x1260238013004a 0xd341b380350419 0xd46d78bae806b 0xd5461483111ad2)) (q (w 0x942f283fb03d2 0xd40028dbe806b 0x155c0c980710ee2 0xac25980370a42) (w 0x4c012801718d2 0x78a002c049008e 0x2a0c005879d03ea 0x31a40098049000a))) (q (q (w 0x23a40238025002e 0x165c3802b0966 0x141e1826d06fd 0x1e0c5f88714800b) (w 0x226a005c7750e62 0x304c6228dbf00e6 0xa9444d40178042 0x14840058c451b7e)) (q (w 0x94609801700f6 0x4425780290956 0x7e46364005800a 0x59c1d584c48017) (w 0x105200bc55d0a52 0x207c31a8895074e 0x1be40028cc68043 0x24446614005800a)))))))) (q (q (q (q (q (q (q (w 0x178c51c857d08ee 0x12ac00280250bca 0x140128208806b 0x660af8018806f) (w 0x1445d780450009 0x7b414340458032 0x141d18d1c808f 0xf1400e80028093)) (q (w 0x54707813b0272 0x1eec53682a11962 0x9343de87530f3a 0x1c41fb85250a9a) (w 0x5663480cf02be 0x5428b80b91b91 0x4c2f281e10092 0x9402284ab000a))) (q (q (w 0x13e012825e8093 0x540bd82cd006d 0x12ac0098049009e 0x172009c025008a) (w 0xd468e802506aa 0x38041714015800a 0x347401285e302f6 0x1140098015000a)) (q (w 0x7c4744013975e 0x2002009cbaf0026 0x1400d8013003e 0x238c0c887a6802b) (w 0x541e18d6d095e 0xdc439f40138026 0x942f284bf132e 0x2ebc00980051a3a)))) (q (q (q (w 0x17942c7400594d6 0x380458c4013804a 0x562f185171bce 0x1c6a01ac04f1505) (w 0xc8c0b18cb902a6 0x84328861d0d0e 0x37c00b87c71be6 0x48464f802518d2)) (q (w 0x940278c69006a 0x295c0438002806b 0x7409c813b064e 0x38344db86510d0e) (w 0x1f1c6f98c070042 0x31a406f80170ea6 0xd45c34003849a 0xd540098d9c802f))) (q (q (w 0x4c00a8d1c8027 0xd544f58d1c802b 0x94002801508be 0x2f438d40159496) (w 0x9463480df049a 0x13c009879d0ee2 0x23a45c38017002a 0x846674013803e)) (q (w 0x5644a879f112a 0x2ebc009801f0ab1 0x17940fe8c168027 0x7b41074017804a) (w 0x2a0c06f82a3110e 0x3c2ba850f002e 0x36fc64f8d1d1826 0xa401283550036))))) (q (q (q (q (w 0x23a45d780110026 0xd8a007c013095e 0x6fc29c805112da 0x29040074011800a) (w 0x295c1ba88a48027 0x25b405083b5098a 0xafc4e8828b0a1e 0x32540dd834b053e)) (q (w 0x142f2806d1a46 0x2e1c1aa807b18d2 0x5e012817b001e 0x5ec00b80130619) (w 0x34740078005004a 0x57c01c815f0032 0x140088d1c800b 0xaa002cbaf001e))) (q (q (w 0x215a009c00501c6 0x3c00984af0022 0x22745264005800a 0x4606481d0801f) (w 0x343a009c9c10b3d 0x10c5c340179362 0x662a88795027a 0x277200bc0f3002d)) (q (w 0x190c41580af053e 0x3d200dc81d0c36 0x7e46e6401d85fe 0xec452e401f8b26) (w 0x2a0c06f859b08ea 0x1a5c1ef813d003e 0x1c63485110046 0xc9200cc15f0032)))) (q (q (q (w 0x94c12e40138026 0x7e42c98c0b1742 0xd1c35b8012803f 0xbe45f185de8027) (w 0x20e40e88229164e 0x7c14f80130192 0xdac5e0850f0252 0x7e41aa8c1310a6)) (q (w 0x6a009c0050b26 0x4609e82ff0022 0x1e5409e80130b79 0x15442c989b50bce) (w 0x2a0a00dc0050032 0x6e00d8551083a 0x6c0c2845d0a21 0x3114002815f0032))) (q (q (w 0x1f1c00b8d2e8033 0x290c5164017800a 0x164c00b800b02be 0x20e2005c1f90f76) (w 0x2c59380ef14ea 0xd540fc89e51782 0x640af850d0b26 0x1e242868013000a)) (q (w 0x2e00c815f0f3a 0x57c3c4850d07f9 0x1dc2005c00b0032 0x1f2417f801101ea) (w 0x1e743c4850d0f8e 0x311400c800b02be 0x2c00c82188017 0x124c261400b9a3a)))))) (q (q (q (q (q (w 0xa9c1bb4011876e 0x72c06d843d09de 0x8ac485813b0272 0x7442889331112) (w 0x31a2009c2ff0aea 0x5e3e38433002e 0xeea00cc0df0041 0x6140af851107aa)) (q (w 0x760028d668037 0x36fc2ba8dcb1215 0x2c00e80531826 0x484001401d890a) (w 0x57c6348a83170e 0x36fc15186be803f 0x5b40298a831826 0xd54525801f1402))) (q (q (w 0x347400e800b090a 0x26c200ec15f0ab2 0xd3c02f401f883e 0x280400285b70bda) (w 0x8b41b9402186aa 0x170c00883b9091e 0x22a43448a351212 0x1adc35786b50caa)) (q (w 0x31a2008c57505fe 0x10cc564870701e6 0x167c2ce829f0556 0x214c28785510022) (w 0x14b2008c57506aa 0xa7c3578c0b0492 0x1f0c00b8aa30b3a 0x36fc17f85750022)))) (q (q (q (w 0x214c0fc88cb0a1e 0x292c60983550b26 0x460028d1d0aaa 0x57c63484330005) (w 0x840098dbe8007 0x2a0c12682a30006 0x304c5c38a4b0022 0x156400e800b1a3a)) (q (w 0x5e2001cc9f02be 0x3cc26c842507c6 0xe72008c0050896 0x15d40088a6b00e6) (w 0x2c9c287827105fe 0x7dc429836b1b7e 0x304c52581f91196 0x164c001800b1a3a))) (q (q (w 0x4664f800506aa 0x4e68e826b0035 0x4600880030016 0x5e001826b0015) (w 0x37c57b83b30509 0x93415180f5051e 0xbe46098a4b1506 0x31a41ed840109ce)) (q (w 0x17b4010805f1436 0x44005815f0b6e 0x5e00280170006 0x193c099852d0e4d) (w 0x93447d80f50aea 0x304c5258a831b7e 0x46008801700a6 0x347200bc3490645))))) (q (q (q (q (w 0xc0098c9f0022 0x165405940038016 0xe0018bae8017 0xf3c0d385890849) (w 0x179a008c0050cd2 0x1442e4013800a 0x10a41f180268037 0x760028591084a)) (q (w 0x57c000855115ed 0x1ec54180df020a 0x235c37540219496 0x2bda011c29f054a) (w 0x1baa012ce0d0766 0x10e417c832f037e 0x190c10d802505b6 0x24bc0358633047e))) (q (q (w 0x845c3802315fa 0x93406f81050266 0x1ec6098a4b1506 0x6fc174402182be) (w 0x966c387c68047 0x72010c02118d1 0x22438d402782d6 0x1be401385ed0f92)) (q (w 0x1dc43e380c9019a 0x57c010835100f6 0xa603d87711a3a 0xcf43aa8041054d) (w 0x281c212838907d2 0x32406a80db004e 0x143a987bd0b22 0x34bc21e843b06a2)))) (q (q (q (w 0x1dc43e38029085a 0x9e0af802100f6 0x1e22014c5510001 0xfca013c029004e) (w 0x1eec0118a6b15ee 0x347403d87710f8e 0x1c9a014c15f004e 0x9340118127071e)) (q (w 0x232c5418b871b7e 0x347403d80290aa2 0x140108591004e 0x42408240219496) (w 0x144c4e4402781be 0x1ec3b887750992 0x1be418a84e88053 0x4541f98213058e))) (q (q (w 0x4f42a880670e9e 0x311460980010b7a 0xa40138c6910ba 0x292c0028d1d0042) (w 0x1ec5414029970e 0xac01080268057 0x16f44408362804f 0x29ac42e81bf1822)) (q (w 0x311409e8c1307e6 0xa4015802718d2 0x8652580050042 0x69c00e808f089d) (w 0x344411f805d0a46 0x9ec1aa8669131a 0x1ec14889970592 0x347428b84bf02be))))))) (q (q (q (q (q (q (w 0x16f42f3401d8042 0x162c68e84bf003a 0x87200ec0050042 0x81413182270a62) (w 0x232417087650096 0x17ec4678169125e 0x19bc27686210c72 0x46c5318a5b0cea)) (q (w 0x1c63480df085a 0x8609e8a83049a 0x1caa013c1890e2d 0x344465b850f00c2) (w 0x86c554828b00ce 0x190c46482db0266 0x24bc4f886330d6e 0xcbc4b7829f05f2))) (q (q (w 0x37c0c2824d17f6 0x1c634807b1506 0x1e3a014cd1d003a 0x740af80290132) (w 0x22c01282588053 0xbd401187c71292 0x1e44644023863a 0xa7c49786330c86)) (q (w 0x1544197833105f2 0x31a40c28022804b 0x8e03d8a83000e 0x841588db50505) (w 0x9401187b90a1a 0x2a0c06f818502be 0x740038c6900f6 0x1b4a010c0291a3a)))) (q (q (q (w 0x84013894f07aa 0x740c28d1d0052 0x343f6401d800a 0x600087ec801b) (w 0x117200ec01d175d 0x22c1014021800a 0xb8a011c7c71a5e 0x2d7428b8d110316)) (q (w 0xfa407340258b16 0x744744027800a 0x192445a8c448053 0x6f438d8b071b7e) (w 0x2a4419b80cb00ce 0xa452585511826 0x34740008baf004a 0x10aa012c07b1506))) (q (q (w 0x14240402b800a 0xde0028180806b 0x5f201cc0050849 0x140bf4041800a) (w 0x11600284668087 0x18b2024c00500bd 0x144d2404b800a 0x14600281cc809f)) (q (w 0x299a029c0051571 0x141cd4057800a 0x17e002848280b7 0x325a031c0051081) (w 0x1450c4065800a 0x1be0028cdc80db 0xc5a038c0050e25 0x1418c4073800a))))) (q (q (q (q (w 0x16002833e80eb 0x18e43448bed0471 0x292c6978acd0c6e 0xb1c18a832b053e) (w 0x154454e81ed03e6 0x401280290362 0x347425f8067175e 0x304c045834280f3)) (q (w 0x1fe6df8d2f139e 0x2ddc0b985351445 0x292c6df871b00fe 0xa40d881b50aa2) (w 0x940008baf00f2 0x2f5a012cb871a3a 0x1d24362814f092e 0xbe404889f10e1e))) (q (q (w 0x6141e1832f0dda 0xb241bf4079849a 0x2fec14f80790e8e 0x9400e87330e7a) (w 0x25bc07282c680f3 0x254245807d08fa 0x940c28b8700f2 0x1ec3be8025975e)) (q (w 0x9603d80251502 0x32c1d2808d03b5 0x6fc548833712da 0x2a2c009802500ea) (w 0x2204688822f037a 0x2ebc19b832f03be 0x9401481b91a3a 0x23a40dc80728053)))) (q (q (q (w 0x2ebc25f8b7505b2 0x9400e8d1d0052 0x1c6c0d086d6803b 0x13cc276856c804b) (w 0x1d600e82308053 0x1be2038c1af00e1 0x32406980410366 0x1c6c07a8245025a)) (q (w 0x532020c2a30baa 0x20fc0db8aed015a 0x40203cc0071996 0x1143548c950932) (w 0x1c0c28ccb00f2 0x1e64478286808b 0xb8a03dc4870c5d 0x7546728a5f0586))) (q (q (w 0x3b430f803880fb 0x9a03fc58b08a2 0x11c120402788a2 0x7402a80370192) (w 0x6843934047830a 0x7464f40818dc6 0x17b41678048810b 0x23a2024c5b7093a)) (q (w 0x3d2043c01d0006 0x11a42a885d519c6 0x7400d85b70113 0x267452b408b8546) (w 0x18dc31c86890472 0x19c54e81ed159a 0x2141518a4b1a3a 0x31a2046cb870242)))))) (q (q (q (q (q (w 0x292c042808d0116 0x23c2046cc13175e 0x904017810700e2 0x15401b8043015a) (w 0x21c0468185000e 0x102003c281003a 0x22c2348c690aa2 0x3474151801d075a)) (q (w 0xa8c00e8088805f 0x1c1c0698016806f 0x10411b855105f2 0x15fc63480ab0682) (w 0x16dc24e85ed0092 0x74151802f006e 0x2ebc1aa8d1d00ce 0x2145258007010e))) (q (q (w 0xec02840179826 0xac402280b708aa 0x21c00b8185175e 0x34740428281000e) (w 0x2b3414f8c62800f 0x3a417181ed0afa 0x145c0338355052e 0x34c03c820c802f)) (q (w 0x1bf2017c78f0dea 0x5c70786371532 0x14fc0d38c69005e 0xb0c13c82d5170a) (w 0x318c2168369053e 0xb8c2be836f127a 0x141455081ed069a 0x162c033835501d2)))) (q (q (q (w 0x2ebc68e80070a2e 0x60c03e803e802f 0x2ebc2c5851713be 0x19c140801d002e) (w 0x6b2003c0071a3a 0x11c151893500e2 0x45c0084017803a 0x79c22483eb08d6)) (q (w 0x145c2c589a707a6 0x304c0588506805f 0x221440f8acd03da 0x2ebc519864d0ca2) (w 0xa8c609403786aa 0x2ebc2c880370077 0xe5c21b80a2806f 0x242455185eb10de))) (q (q (w 0xa40e48c130aea 0x22a456688c9009a 0x38444286410d8e 0x28cc499864d0c9e) (w 0x31a401d82ff049a 0x2140038dbf006e 0x1c437b40299496 0x1cd43d183c3012a)) (q (w 0xee0038dbe806f 0x10c319812d1911 0xbfc474801700aa 0x61403a80370076) (w 0xe00e80030052 0x327c04085510049 0xc00e8d1d0042 0x1da001c029030a))))) (q (q (q (q (w 0xb0c04e865f02ee 0x29ac42a8451004e 0x91c1be805d03f6 0xc28b858b06aa) (w 0x1c6df8d1d175e 0x292c00e8c9f11d2 0x1ec3178c45092e 0x36fc64f8b871496)) (q (w 0x2ebc0038d1d003a 0x1fc03240178006 0x1740fd8b9102a2 0x1ec622835506fa) (w 0x36fc64f8b871496 0xc003801d002e 0x33fa00bcd1d175e 0x7400b800d0aa2))) (q (q (w 0xb640178072801b 0xc0068b7506aa 0xa0468e8007175e 0x23041724003803a) (w 0x7e403180ff0c32 0x165400580ff144a 0xc4588a82800f 0x21c005cd1d0a2e)) (q (w 0xc541400d975e 0x15c08f82d68007 0x305400f80390452 0x374c01680ff000e) (w 0x164c0fc83551376 0x2ebc006801d0006 0x2c5d740039a3a 0x380c02d40038006)))) (q (q (q (w 0x16ec17d82f7158e 0x95400140078006 0x3618880028017 0xa00bc1490005) (w 0xbb4001401d8286 0x9609f8002803f 0xa013c2f30005 0xbdc00140298b72)) (q (w 0xbe1778002805b 0xa01bc5bb0005 0x88c0014039843e 0xfe17580028077) (w 0xa020c2e70005 0x25ec00140439226 0x11e0258002808b 0xa024cb130005))) (q (q (w 0x7ac001404b969e 0x14602f8002809b 0xa02acc190005 0x22e4001405797fa) (w 0x17e037800280bb 0xa031c71d0005 0x74c001406598ae 0x1be15b800280cf)) (q (w 0xa038c2110005 0xbec00140738536 0x1de588800280eb 0xa019c0330005) (w 0x95c001403d807a 0xe002800280f3 0x1615d81f100cd 0x17b41c389530069))))))))) (q (q (q (q (q (q (w 0x1b201ac03b006e 0xec01a838700a2 0x19a028c5ed006e 0xe411d82510566) (w 0x26c12d4005800a 0x272c51040679412 0x84288407b82ca 0x1d40ec4021830a)) (q (w 0x8a03ac02900de 0x2e1c0008a830aa2 0x24b4535400187aa 0x14c6348a831826) (w 0x7b428181c309ae 0x1dc00088070482 0xdc02c856316c6 0xd84013850f0086))) (q (q (w 0x1c458c832b09d2 0xc6aa807904a2 0xec01c8d1d175e 0x1a0c154400186aa) (w 0x205c3d787190f46 0x8aa011ca4d051e 0x304c0118735124a 0x143c280824100d6)) (q (w 0x8e17c80131a0a 0x2ebc03b852300d9 0x2352021c3550076 0x8e63482f90046) (w 0x37c2808c6d1049 0xb2c2168a830aca 0x2dd40bc801304e2 0xf9c1f48c690046)))) (q (q (q (w 0x16c01a83db0086 0x23a401d8d1d175e 0x17c412840238002 0xd601c805500be) (w 0x31146df80c51211 0x327c47d864f1152 0x8c5418c1300a7 0xd4000802705f2)) (q (w 0x8e5d78d1d06aa 0x327c013c06900a5 0xd4011803700ab 0x45d78d1d06aa) (w 0x2a0a011ca831826 0x304c013cc9f004e 0x16628c8358806b 0x32c43468cb911e5))) (q (q (w 0x37c64f82a3068e 0x4a45418c1311d2 0x121403b81fb00b2 0x14412887c10016) (w 0x2ebc02f8c690be2 0x41aa80391a3a 0x6011803f0492 0xd1c352856f1889)) (q (w 0x15d44748a8301be 0x304c0fd82491b7e 0x10c03b852318d2 0xd546aa82510016) (w 0xfc01c8baf1a3a 0x1562000c0010046 0x614005c0790042 0x668e80010043))))) (q (q (q (q (w 0x8e01480750059 0x304c17c80531505 0xdc5d78aa900e2 0x2aa4011802d005e) (w 0x201a016c001175e 0x8fc19582d31a3e 0x2aa4033807106c2 0xd2017c001175e)) (q (w 0xbc0038aa90046 0x65d78001005a 0x2007c2a3001d 0x2eba000cd1d0042) (w 0x6e000801f0036 0x1adc310816311d1 0x304c6df85750b3e 0x19414f85210a1e))) (q (q (w 0x7c096832b09d2 0x148c2f882511ad2 0x7ec02c80410072 0xd54000801700ee) (w 0x82a011cbaf1a3a 0xc9c21b859f0e22 0x23ec2ba83051322 0x207c32682a30032)) (q (w 0x2a0c6098c9f1b7e 0x23a403d861d102e 0x9441308d690046 0x1645478c690be2) (w 0x5c03b81fb0a46 0xe40968baf09fa 0x15541aa80010082 0x234c1f240179a3a)))) (q (q (q (w 0x186c30e8015119e 0x2e1c26589cb01be 0x2a4a00acc691506 0xd3405b85090106) (w 0x22441c88a6b03da 0x37c15183df07da 0x545418c13188a 0x327c63480470076)) (q (w 0x17c673812d0006 0x5c0008355175e 0x2a435a400391d2 0x7045ca8061120a) (w 0x9046738a830106 0x19414f850f0a02 0x1e4195801309d2 0x400f80410076))) (q (q (w 0x2ebc68e8d5504a2 0x6c6348c130072 0x304c01380170006 0x347401080170006) (w 0x48415182068007 0x304c64f8dbf170e 0x15c00040159506 0x2d401540178006)) (q (w 0x341454019815a 0x2aa403780290092 0x1e2006cbaf0006 0x140c02a801b9856) (w 0x8fc11e85910032 0x2aea00ccbaf13a6 0x2a2c2818521172a 0x6c0dd81c1053e)))))) (q (q (q (q (w 0x2aa403c80710656 0x6e11f8c13047a 0x6c64f800f11d1 0x201c541801918d2) (w 0x274c0f6806b1826 0x45d7823d047e 0x5c1aa8d1d0006 0x2c68e4001801a)) (q (w 0x26ca000c001030a 0xd540fc8593113e 0x2c9a001cbaf0002 0x134039803101f2) (w 0xd544dd850712ce 0xc0fc80390076 0x8f45d780010b26 0x65d7800103f2))) (q (q (w 0x274a001c029009d 0x27ac008804b015a 0xb8c4cb8cb706e2 0xc1aa898d00c6) (w 0x2e5d7858b0026 0x145c00581e51631 0x2ebc00080031a3a 0x904002823c8007)) (q (w 0x2ebc000800303f2 0xe0d882d28003 0x2ebc01c817503b5 0x160008025003a) (w 0x403c800300b9 0x34740f2800b03be 0x11400a89c68007 0x31142ba891714d6)))) (q (q (w 0x31a40038a831b7e 0xf401c8c1300de 0x240ed80030066 0x77c06580050016) (w 0xcc5d7803d03ca 0x2382001cd1d0002 0xcc01e80390cca 0xc0fc85930002)) (w 0x175e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4152,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u98 Z2151 98),Z3385⟩,⟨(R u87 Z343 87),Z1341,Z2326,Z3756⟩,⟨Z558,Z1510,Z2629,Z3932⟩,⟨(R Z775 u95 95),Z1872,Z3010,Z4048⟩⟩,⟨⟨(R u1 Z104 1),(R u87 Z1052 87),Z2217,Z3467⟩,⟨(R u1 Z417 1),Z1400,Z2363,Z3837⟩,⟨Z612,(R (R Z1628 u31 31) u64 64),Z2690,(R Z3952 u78 78)⟩,⟨Z791,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64),Z4069⟩⟩,⟨⟨Z194,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2250,Z3589⟩,⟨(R Z484 u2 2),Z1433,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z657,(R u98 Z1736 98),Z2794,Z3975⟩,⟨Z823,Z2026,(R (R Z3198 u61 61) u64 64),(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2270,Z3641⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),(R Z2487 u128 128),Z3912⟩,⟨(R Z746 u47 47),(R u34 Z1810 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4007 u117 117)⟩,⟨(R u82 Z907 82),(R u57 Z2080 57),(R u127 Z3253 127),(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u98 Z2158 98),Z3420⟩,⟨Z369,(R (R Z1367 u31 31) u59 59),Z2333,Z3762⟩,⟨Z564,Z1520,(R Z2643 u119 119),Z3936⟩,⟨Z779,Z1905,(R Z3016 u121 121),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1087 18),Z2221,Z3493⟩,⟨(R u65 Z440 65),Z1407,(R Z2380 u78 78),Z3849⟩,⟨Z616,Z1644,Z2699,(R Z3957 u78 78)⟩,⟨Z795,(R u55 Z1964 55),Z3112,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,Z2255,Z3596⟩,⟨Z512,Z1439,Z2462,Z3895⟩,⟨Z663,(R u98 Z1742 98),(R u63 (R u55 Z2808 55) 63),Z3980⟩,⟨(R u18 (R u1 Z833 1) 18),Z2051,Z3208,(R Z4113 u103 103)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u18 Z1305 18),Z2274,Z3670⟩,⟨Z543,Z1482,(R (R Z2538 u97 97) u121 121),Z3917⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),(R u57 Z2922 57),Z4014⟩,⟨(R u82 Z914 82),Z2103,Z3317,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4163,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),Z2170,Z3452⟩,⟨(R Z400 u88 88),Z1375,Z2342,Z3774⟩,⟨Z588,Z1533,Z2664,(R Z3941 u78 78)⟩,⟨Z783,(R u34 Z1912 34),(R u127 Z3061 127),Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1108 82),Z2228,Z3572⟩,⟨(R u65 Z447 65),Z1423,(R u127 Z2420 127),Z3860⟩,⟨Z620,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u55 Z2713 55),Z3964⟩,⟨Z809,(R u55 Z1974 55),(R Z3120 u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z1262,Z2259,Z3616⟩,⟨Z521,Z1443,Z2468,Z3901⟩,⟨Z675,Z1763,(R u63 (R u55 Z2820 55) 63),Z3988⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,Z3221,Z4118⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z547,(R Z1495 u95 95),(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨Z757,(R u98 Z1837 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4038 u103 103)⟩,⟨(R u87 Z948 87),Z2117,Z3327,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1012 82),(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨Z406,(R Z1390 u95 95),Z2356,Z3816⟩,⟨Z598,(R Z1547 u78 78),Z2679,(R Z3946 u78 78)⟩,⟨Z787,(R u34 Z1924 34),Z3071,Z4063⟩⟩,⟨⟨Z186,(R Z1126 u88 88),Z2233,Z3579⟩,⟨Z455,Z1427,Z2435,Z3866⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2767,Z3970⟩,⟨Z813,Z2016,(R u127 Z3154 127),(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1283 u121 121),Z2266,Z3632⟩,⟨Z528,Z1453,(R Z2482 u128 128),Z3907⟩,⟨Z694,Z1782,(R u55 Z2866 55),Z3998⟩,⟨(R u82 Z901 82),(R Z2060 u103 103),(R Z3225 u128 128),Z4123⟩⟩,⟨⟨Z331,(R u82 Z1331 82),Z2309,Z3735⟩,⟨Z554,Z1500,(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103)⟩,⟨Z768,(R u98 Z1841 98),Z2991,Z4043⟩,⟨(R u87 Z961 87),(R u34 Z2135 34),Z3337,(R Z4144 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4153 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u98 Z2152 98),Z3412⟩,⟨(R Z348 u103 103),(R (R Z1363 u31 31) u59 59),Z2328,Z3758⟩,⟨Z559,Z1513,Z2630,Z3933⟩,⟨(R Z776 u95 95),Z1875,(R Z3012 u121 121),Z4049⟩⟩,⟨⟨(R u65 Z115 65),(R u87 Z1063 87),Z2218,Z3488⟩,⟨(R u1 Z424 1),Z1401,Z2367,Z3840⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),Z2691,(R Z3954 u78 78)⟩,⟨Z792,(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2252,Z3591⟩,⟨Z488,Z1436,(R (R Z2459 u47 47) u64 64),Z3876⟩,⟨Z658,(R u98 Z1737 98),(R Z2801 u117 117),(R Z3976 u117 117)⟩,⟨(R Z825 u78 78),Z2029,(R (R Z3199 u61 61) u64 64),(R (R Z4109 u103 103) u117 117)⟩⟩,⟨⟨Z249,(R u18 Z1299 18),Z2271,Z3642⟩,⟨Z539,Z1478,Z2488,(R Z3913 u117 117)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1812 34),(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z4008 u117 117)⟩,⟨(R u82 Z909 82),Z2091,(R u127 Z3255 127),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4158 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u98 Z2160 98),Z3437⟩,⟨Z372,Z1369,Z2337,Z3763⟩,⟨Z565,Z1527,(R Z2645 u119 119),Z3938⟩,⟨Z780,(R u34 Z1906 34),(R u127 Z3049 127),Z4054⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1088 18),Z2222,Z3495⟩,⟨(R u65 Z441 65),Z1413,(R u127 Z2411 127),Z3854⟩,⟨Z617,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u55 Z2701 55),(R Z3959 u78 78)⟩,⟨Z796,(R u55 Z1968 55),Z3117,Z4075⟩⟩,⟨⟨(R u1 Z207 1),(R u57 Z1239 57),Z2256,Z3613⟩,⟨Z513,Z1440,Z2463,(R Z3896 u78 78)⟩,⟨(R Z666 u78 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2811 55) 63),Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),Z2052,Z3212,Z4114⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2275,Z3690⟩,⟨Z544,Z1491,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z3918 u78 78)⟩,⟨Z752,(R u98 Z1828 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4016⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2111 u97 97) u121 121),Z3318,Z4135⟩⟩⟩,⟨⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R u82 Z1000 82),(R (R Z2191 u47 47) u59 59),Z3454⟩,⟨(R Z403 u88 88),Z1381,Z2343,Z3794⟩,⟨Z590,Z1535,Z2665,(R Z3942 u78 78)⟩,⟨Z784,(R u34 Z1916 34),(R u127 Z3062 127),Z4059⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),Z2229,Z3574⟩,⟨(R u65 Z449 65),Z1424,(R u127 Z2424 127),Z3861⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R u55 Z2716 55),Z3965⟩,⟨Z810,(R u55 Z1977 55),(R Z3122 u128 128),Z4085⟩⟩,⟨⟨(R u65 Z225 65),Z1264,Z2261,Z3618⟩,⟨Z522,Z1444,Z2470,Z3902⟩,⟨Z681,Z1764,(R u63 (R u55 Z2823 55) 63),(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3222,(R Z4119 u117 117)⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z548,(R Z1496 u95 95),(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z759,(R u98 Z1838 98),Z2965,Z4039⟩,⟨(R u87 Z950 87),(R u34 Z2122 34),Z3328,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1023,Z2203,Z3462⟩,⟨(R u1 Z408 1),(R Z1392 u95 95),Z2357,Z3823⟩,⟨Z599,(R Z1551 u78 78),Z2680,(R (R Z3949 u78 78) u103 103)⟩,⟨Z788,(R u98 Z1936 98),Z3087,Z4064⟩⟩,⟨⟨Z187,(R u87 Z1167 87),Z2235,Z3581⟩,⟨Z459,Z1429,Z2446,Z3868⟩,⟨Z632,(R u34 Z1719 34),Z2768,Z3971⟩,⟨Z820,Z2019,(R u127 Z3166 127),(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1285 u121 121),Z2267,Z3633⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),(R Z2484 u128 128),Z3908⟩,⟨Z695,Z1792,(R u55 Z2869 55),Z3999⟩,⟨(R u82 Z902 82),Z2064,(R Z3226 u128 128),Z4124⟩⟩,⟨⟨(R u87 Z332 87),(R u82 Z1332 82),Z2323,Z3737⟩,⟨Z555,Z1501,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨(R Z771 u95 95),Z1854,Z3003,Z4044⟩,⟨(R u87 Z962 87),(R u34 Z2137 34),Z3339,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z2154 98),Z3417⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),Z2329,Z3759⟩,⟨Z560,Z1515,(R Z2641 u119 119),Z3934⟩,⟨Z777,Z1887,(R Z3013 u121 121),Z4050⟩⟩,⟨⟨(R u65 Z117 65),(R Z1074 u117 117),Z2219,Z3489⟩,⟨(R u65 Z434 65),Z1404,Z2369,Z3841⟩,⟨Z614,(R (R Z1630 u31 31) u64 64),Z2696,(R Z3955 u78 78)⟩,⟨Z793,(R u98 Z1948 98),Z3106,Z4072⟩⟩,⟨⟨(R u1 Z201 1),Z1196,Z2253,Z3593⟩,⟨(R (R Z510 u66 66) u78 78),Z1437,(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z659,(R u98 Z1739 98),(R Z2802 u117 117),Z3977⟩,⟨(R Z827 u78 78),Z2031,(R (R Z3200 u61 61) u64 64),(R Z4110 u103 103)⟩⟩,⟨⟨Z261,(R u18 Z1302 18),Z2272,Z3651⟩,⟨Z541,Z1480,(R u57 Z2499 57),Z3914⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4010⟩,⟨(R u82 Z910 82),Z2094,(R u127 Z3258 127),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4160 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z2161 98),Z3439⟩,⟨Z386,Z1370,Z2339,Z3764⟩,⟨Z581,Z1528,(R Z2646 u119 119),Z3939⟩,⟨Z781,(R u34 Z1910 34),(R u127 Z3050 127),Z4055⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1089 18),Z2223,Z3496⟩,⟨(R u65 Z443 65),Z1420,(R u127 Z2414 127),Z3858⟩,⟨Z618,(R (R Z1655 u95 95) u128 128),(R u55 Z2704 55),(R Z3960 u78 78)⟩,⟨Z797,(R u55 Z1970 55),(R Z3118 u128 128),Z4077⟩⟩,⟨⟨(R u1 Z211 1),(R u57 Z1248 57),Z2257,Z3614⟩,⟨Z518,Z1441,Z2465,Z3897⟩,⟨(R Z669 u78 78),Z1746,(R u63 (R u55 Z2814 55) 63),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,Z3213,Z4115⟩⟩,⟨⟨Z302,(R u82 Z1319 82),Z2276,Z3716⟩,⟨Z545,Z1493,(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨Z754,(R u98 Z1829 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4034⟩,⟨Z917,(R (R Z2114 u97 97) u121 121),Z3321,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1010 82),(R (R Z2193 u47 47) u59 59),Z3456⟩,⟨(R Z404 u88 88),(R Z1388 u95 95),Z2344,Z3799⟩,⟨Z592,Z1539,Z2670,(R Z3944 u78 78)⟩,⟨Z785,(R u34 Z1918 34),(R u127 Z3063 127),(R Z4060 u117 117)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1119 82),Z2230,Z3575⟩,⟨(R u65 Z450 65),Z1425,(R u127 Z2427 127),Z3863⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2753,Z3966⟩,⟨Z811,Z2011,(R Z3123 u128 128),(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1267,Z2262,Z3619⟩,⟨Z524,Z1445,Z2472,Z3903⟩,⟨Z692,Z1769,Z2859,(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2057,Z3223,Z4120⟩⟩,⟨⟨Z328,(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z550,(R Z1497 u95 95),(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z763,(R u98 Z1839 98),(R u57 Z2966 57),Z4040⟩,⟨Z952,(R u34 Z2125 34),Z3331,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1046 u23 23),Z2205,Z3463⟩,⟨(R u1 Z411 1),(R Z1393 u95 95),Z2358,Z3833⟩,⟨Z604,(R Z1552 u78 78),Z2681,(R Z3950 u78 78)⟩,⟨Z789,(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),(R Z4067 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2240,Z3586⟩,⟨Z472,Z1430,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2776,Z3972⟩,⟨Z821,Z2020,(R (R Z3175 u117 117) u121 121),(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u121 121),Z2268,Z3637⟩,⟨Z530,(R (R Z1470 u31 31) u61 61),(R Z2485 u128 128),Z3909⟩,⟨Z697,(R (R Z1794 u97 97) u103 103),Z2897,Z4000⟩,⟨(R u82 Z903 82),(R u57 Z2070 57),(R Z3227 u128 128),Z4126⟩⟩,⟨⟨(R u87 Z334 87),(R u82 Z1334 82),Z2324,Z3739⟩,⟨Z556,Z1503,Z2594,Z3930⟩,⟨(R Z773 u95 95),Z1866,Z3004,(R Z4045 u117 117)⟩,⟨Z963,(R u98 Z2145 98),Z3341,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z2157 98),Z3418⟩,⟨Z363,(R (R Z1366 u31 31) u59 59),Z2332,Z3760⟩,⟨Z562,Z1516,(R Z2642 u119 119),(R Z3935 u117 117)⟩,⟨Z778,(R (R (R Z1901 u97 97) u103 103) u117 117),(R Z3015 u121 121),Z4051⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1081 18),Z2220,Z3491⟩,⟨(R u65 Z437 65),Z1406,(R Z2377 u78 78),Z3848⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),Z2697,(R (R Z3956 u78 78) u117 117)⟩,⟨Z794,(R u55 Z1961 55),Z3111,Z4073⟩⟩,⟨⟨(R u1 Z205 1),Z1199,Z2254,Z3595⟩,⟨(R (R Z511 u66 66) u78 78),Z1438,(R Z2461 u64 64),Z3881⟩,⟨Z660,(R u98 Z1740 98),(R Z2804 u117 117),Z3979⟩,⟨(R Z829 u78 78),Z2034,(R (R Z3201 u61 61) u64 64),(R Z4112 u103 103)⟩⟩,⟨⟨Z276,(R u18 Z1303 18),Z2273,Z3661⟩,⟨Z542,Z1481,Z2511,Z3916⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),(R (R Z2911 u88 88) u128 128),Z4013⟩,⟨(R u82 Z912 82),Z2097,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4161 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u98 Z2163 98),Z3451⟩,⟨Z388,Z1371,Z2341,Z3769⟩,⟨Z584,Z1530,Z2647,(R Z3940 u78 78)⟩,⟨Z782,(R u34 Z1911 34),(R u127 Z3051 127),Z4056⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2224,Z3521⟩,⟨(R u65 Z446 65),Z1421,(R u127 Z2418 127),Z3859⟩,⟨Z619,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2712 55),Z3962⟩,⟨Z808,Z1971,(R Z3119 u128 128),Z4078⟩⟩,⟨⟨(R u1 Z212 1),(R u57 Z1251 57),Z2258,Z3615⟩,⟨Z519,Z1442,Z2466,Z3899⟩,⟨Z674,Z1751,(R u63 (R u55 Z2817 55) 63),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,Z3220,Z4117⟩⟩,⟨⟨Z305,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z546,(R Z1494 u95 95),(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨Z755,(R u98 Z1836 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4035⟩,⟨Z937,(R (R Z2115 u97 97) u121 121),Z3325,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1011 82),(R (R Z2195 u47 47) u59 59),Z3458⟩,⟨(R Z405 u88 88),(R Z1389 u95 95),Z2345,Z3813⟩,⟨Z597,Z1541,Z2678,(R Z3945 u78 78)⟩,⟨Z786,(R u34 Z1922 34),(R Z3068 u121 121),Z4061⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2231,Z3578⟩,⟨(R u65 Z452 65),Z1426,(R Z2430 u103 103),Z3864⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2762,(R Z3969 u103 103)⟩,⟨Z812,Z2013,(R u127 Z3153 127),(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1273,Z2265,Z3620⟩,⟨Z525,Z1446,Z2479,(R Z3906 u103 103)⟩,⟨Z693,Z1780,(R u55 Z2865 55),Z3996⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2059 u103 103),(R Z3224 u128 128),Z4122⟩⟩,⟨⟨(R u87 Z329 87),(R u82 Z1329 82),Z2306,Z3733⟩,⟨Z551,(R Z1499 u95 95),(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z765,(R u98 Z1840 98),(R u57 Z2968 57),Z4041⟩,⟨(R u87 Z960 87),(R u34 Z2132 34),Z3333,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u87 Z1051 87),Z2211,Z3465⟩,⟨(R u1 Z415 1),Z1394,Z2361,Z3835⟩,⟨Z610,Z1606,Z2682,(R Z3951 u78 78)⟩,⟨Z790,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2242,Z3587⟩,⟨(R Z483 u2 2),Z1432,(R Z2457 u47 47),Z3874⟩,⟨Z656,(R u98 Z1735 98),Z2793,Z3974⟩,⟨Z822,Z2021,Z3177,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1287 u121 121),Z2269,Z3639⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),(R Z2486 u128 128),Z3911⟩,⟨Z724,(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨(R u82 Z906 82),(R u57 Z2076 57),(R Z3229 u128 128),Z4127⟩⟩,⟨⟨(R u87 Z340 87),Z1337,Z2325,Z3741⟩,⟨Z557,Z1504,Z2604,Z3931⟩,⟨(R Z774 u95 95),Z1867,Z3007,Z4046⟩,⟨Z967,(R u98 Z2148 98),Z3355,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

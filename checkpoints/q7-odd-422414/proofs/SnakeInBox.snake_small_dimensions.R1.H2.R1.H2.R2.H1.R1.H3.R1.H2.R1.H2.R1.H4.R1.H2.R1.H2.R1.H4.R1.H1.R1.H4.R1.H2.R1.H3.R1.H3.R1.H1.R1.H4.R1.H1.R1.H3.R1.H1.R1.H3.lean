import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2567253 : Store4 := (node (node (node (node (node (lf 1138823) (lf 136901614297257) (lf 3375473) (lf 1138823)) (node (lf 14161240211) (lf 8781587041621250719886) (lf 13825761358) (lf 14161240211)) (node (lf 87421577519247) (lf 8265118743802991411352) (lf 87421577519247) (lf 87421577519247)) (node (lf 783720904639398026) (lf 16175177933) (lf 783720904639398026) (lf 783720904639398026))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 102264245534736) (lf 84122371432583)) (node (lf 100615582834823) (lf 132506252353737) (lf 12482773050) (lf 100615582834823)) (node (lf 6509813777) (lf 1843421) (lf 6509813777) (lf 6509813777)) (node (lf 1071953480082833550) (lf 1085498367650955440) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 918828892453707914) (lf 113812943986823) (lf 113259898847256) (lf 918828892453707914)) (node (lf 828746454143238280) (lf 14832836821) (lf 16643981376) (lf 828746454143238280)) (node (lf 1384611) (lf 1827031) (lf 1384611) (lf 1384611)) (node (lf 1466419) (lf 2039929) (lf 1466419) (lf 1466419))) (node (node (lf 113811198697607) (lf 13758980235) (lf 131951865233436) (lf 113811198697607)) (node (lf 10671579283) (lf 123709622509781) (lf 10671579283) (lf 10671579283)) (node (lf 127005875298439) (lf 127008828350631) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685058197) (lf 15839494332) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 1335435) (lf 1116994424628740264) (lf 3375481) (lf 1335435)) (node (lf 117108525703317) (lf 1712209) (lf 16107462768) (lf 117108525703317)) (node (lf 122056462254230) (lf 14832787659) (lf 122056462254230) (lf 122056462254230)) (node (lf 15906218155) (lf 16175194319) (lf 15906218155) (lf 15906218155))) (node (node (lf 110511187435657) (lf 12685107357) (lf 123154966773776) (lf 110511187435657)) (node (lf 118209782145171) (lf 1728595) (lf 126456320278586) (lf 118209782145171)) (node (lf 6509797401) (lf 1810589) (lf 6509797401) (lf 6509797401)) (node (lf 62126769446959) (lf 134706483585203) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 87420906365067) (lf 1035941177416278150) (lf 131951596797976) (lf 87420906365067)) (node (lf 972878684850651272) (lf 1761367) (lf 123159664394326) (lf 972878684850651272)) (node (lf 1482921) (lf 14967038111) (lf 1482921) (lf 1482921)) (node (lf 102816619585683) (lf 136905574121688) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 114908697059469) (lf 14832738507) (lf 100066161770526) (lf 114908697059469)) (node (lf 12550627475) (lf 136904298930391) (lf 12550627475) (lf 12550627475)) (node (lf 12416524455) (lf 1071983720075411622) (lf 12416524455) (lf 12416524455)) (node (lf 101717107859607) (lf 3482023) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 10134560903) (lf 103916399648923) (lf 3539321) (lf 10134560903)) (node (lf 47832447000599) (lf 62128917192721) (lf 113261375242286) (lf 47832447000599)) (node (lf 2080612377) (lf 14161633435) (lf 2080612377) (lf 2080612377)) (node (lf 15906349229) (lf 16040714415) (lf 15906349229) (lf 15906349229))) (node (node (lf 11476787339) (lf 1441187618913452080) (lf 133050571571216) (lf 11476787339)) (node (lf 118209782145159) (lf 14430134419) (lf 136351925076026) (lf 118209782145159)) (node (lf 4362280977) (lf 123709890863261) (lf 4362280977) (lf 4362280977)) (node (lf 132503030849709) (lf 133605831098546) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96216999387271) (lf 15638012103) (lf 95667980976156) (lf 96216999387271)) (node (lf 102815008792731) (lf 118211661586583) (lf 131956428636256) (lf 102815008792731)) (node (lf 56628540203047) (lf 123709958095064) (lf 56628540203047) (lf 56628540203047)) (node (lf 6863008549520194945170) (lf 942187) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 936845489248256136) (lf 15906513101) (lf 117658348077086) (lf 936845489248256136)) (node (lf 121506572230805) (lf 136904298930389) (lf 121506572230805) (lf 121506572230805)) (node (lf 15637815465) (lf 136904835915945) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 3522863) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208417415) (lf 103366643826842) (lf 86871082516496) (lf 11208417415)) (node (lf 118207768879251) (lf 114912858284177) (lf 102266795671606) (lf 118207768879251)) (node (lf 2080579601) (lf 120960373571738) (lf 2080579601) (lf 2080579601)) (node (lf 1360112928808026126) (lf 1657386792259289136) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 14228750536) (lf 10939990040) (lf 13624500363)) (node (lf 7896026205551489900678) (lf 14564368595) (lf 15435874368) (lf 7896026205551489900678)) (node (lf 1368227) (lf 1843423) (lf 1368227) (lf 1368227)) (node (lf 1080961229026328744) (lf 16443662517) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 96217938911371) (lf 14027399305) (lf 113260167282716) (lf 96217938911371)) (node (lf 102814874558603) (lf 999917328870719638) (lf 16107044970) (lf 102814874558603)) (node (lf 127005875314855) (lf 15436898466) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443154611) (lf 16443482301) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403111059) (lf 1504246261309063182) (lf 133051511095326) (lf 10403111059)) (node (lf 990895282651873420) (lf 123709622395033) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 58827831894059) (lf 1117024664621220008) (lf 58827831894059) (lf 58827831894059)) (node (lf 66524816023577) (lf 3457359) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 136901614297241) (lf 3441009) (lf 1204359)) (node (lf 14161436819) (lf 8781650092566125297806) (lf 14362632278) (lf 14161436819)) (node (lf 122606218076311) (lf 9150562459341049888920) (lf 122606218076311) (lf 122606218076311)) (node (lf 837764100167843978) (lf 16175177901) (lf 837764100167843978) (lf 837764100167843978))) (node (node (lf 92919001325703) (lf 12685107381) (lf 9664200720) (lf 92919001325703)) (node (lf 118207768879239) (lf 123709085524113) (lf 113262180548666) (lf 118207768879239)) (node (lf 6510092319) (lf 15101304989) (lf 6510092319) (lf 6510092319)) (node (lf 1071952929991475342) (lf 1085497268139327664) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 1171471) (lf 118211393151111) (lf 117657945423896) (lf 1171471)) (node (lf 972861642219094152) (lf 16443449557) (lf 123159127523406) (lf 972861642219094152)) (node (lf 1417379) (lf 1827023) (lf 1417379) (lf 1417379)) (node (lf 102816619602099) (lf 1693419988130136120) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113811198828687) (lf 13893197963) (lf 133051376877596) (lf 113811198828687)) (node (lf 102815008776331) (lf 136903762043093) (lf 102815008776331) (lf 102815008776331)) (node (lf 8486285992611741450374) (lf 1071984270166999206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443220149) (lf 134156258083004) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1335443) (lf 1116994424494424216) (lf 3424633) (lf 1335443)) (node (lf 954862087250813074) (lf 62128917192783) (lf 16241680498) (lf 954862087250813074)) (node (lf 122056462254222) (lf 14832787611) (lf 122056462254222) (lf 122056462254222)) (node (lf 12685025453) (lf 16175194287) (lf 12685025453) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 12685058205) (lf 126453501706256) (lf 900812294115631238)) (node (lf 100615985488007) (lf 133605092925651) (lf 12483117114) (lf 100615985488007)) (node (lf 4362313745) (lf 15101305045) (lf 4362313745) (lf 4362313745)) (node (lf 62125695688721) (lf 134156727894226) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 1035945575462789254) (lf 133051108442136) (lf 96216999387275)) (node (lf 1269787) (lf 1540279456911474758) (lf 14362165334) (lf 1269787)) (node (lf 1482925) (lf 14966972575) (lf 1482925) (lf 1482925)) (node (lf 133603213631667) (lf 136905574121656) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 114910844559501) (lf 15906480331) (lf 102265185058846) (lf 114910844559501)) (node (lf 12550627467) (lf 123709622509721) (lf 12550627467) (lf 12550627467)) (node (lf 15637749927) (lf 1908841) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135846) (lf 3547567) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 10134610055) (lf 103916399583387) (lf 3383707) (lf 10134610055)) (node (lf 47832447049751) (lf 123709085573325) (lf 123156980039726) (lf 47832447049751)) (node (lf 2080612369) (lf 122060556353738) (lf 2080612369) (lf 2080612369)) (node (lf 15906218125) (lf 1080995317645164718) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624270987) (lf 1679561) (lf 136349106503696) (lf 13624270987)) (node (lf 7895918115861830975622) (lf 133605092909203) (lf 13825065024) (lf 7895918115861830975622)) (node (lf 6509764625) (lf 15101304989) (lf 6509764625) (lf 6509764625)) (node (lf 97318524493969) (lf 2007157) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113809185431687) (lf 13490512009) (lf 100066027552796) (lf 113809185431687)) (node (lf 10671595675) (lf 999917878962176198) (lf 133055940280416) (lf 10671595675)) (node (lf 100617059377319) (lf 123709958095056) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929043885775664726162) (lf 942139) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 936845489248239752) (lf 14027432077) (lf 123155906297886) (lf 936845489248239752)) (node (lf 103914386186381) (lf 123709622493337) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524425) (lf 136905372803273) (lf 12416524425) (lf 12416524425)) (node (lf 1515577) (lf 3506487) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355901063) (lf 103366643761306) (lf 10939924496) (lf 13355901063)) (node (lf 87421443301511) (lf 132506252353741) (lf 12214337590) (lf 87421443301511)) (node (lf 4362330137) (lf 122059885199514) (lf 4362330137) (lf 4362330137)) (node (lf 97318524510351) (lf 132507057660081) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 86321394720907) (lf 1630279) (lf 100065759117336) (lf 86321394720907)) (node (lf 7896026205551422750854) (lf 14832804051) (lf 868416) (lf 7896026205551422750854)) (node (lf 1400995) (lf 15101321431) (lf 1400995) (lf 1400995)) (node (lf 1080961229026328720) (lf 16712114389) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 113810124955787) (lf 15638143177) (lf 117658213859356) (lf 113810124955787)) (node (lf 10537361547) (lf 1777753) (lf 16241279082) (lf 10537361547)) (node (lf 100617059360903) (lf 16242204834) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685090997) (lf 16376496348) (lf 12685090997) (lf 12685090997))) (node (node (lf 12013723795) (lf 1504246261309030414) (lf 12215148598) (lf 12013723795)) (node (lf 990895282651824268) (lf 136904298930329) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 102816082665643) (lf 7315742795) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107974297) (lf 3359063) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1335431) (lf 136901614280857) (lf 3457393) (lf 1335431)) (node (lf 86321931657363) (lf 8781650092566125265038) (lf 15033720928) (lf 86321931657363)) (node (lf 87421510402190) (lf 14967087315) (lf 87421510402190) (lf 87421510402190)) (node (lf 11879686315) (lf 131957301805228) (lf 11879686315) (lf 11879686315))) (node (node (lf 110511187370119) (lf 103916399599773) (lf 113259361976336) (lf 110511187370119)) (node (lf 100615985488019) (lf 132505178546321) (lf 117660227125306) (lf 100615985488019)) (node (lf 1946361873) (lf 1810645) (lf 1946361873) (lf 1946361873)) (node (lf 1450033) (lf 134706483716307) (lf 1450033) (lf 1450033))) (node (node (lf 43433863553039) (lf 127007486173319) (lf 123155503644696) (lf 43433863553039)) (node (lf 972878684850667668) (lf 16443482325) (lf 13825294414) (lf 972878684850667668)) (node (lf 1482915) (lf 1826975) (lf 1482915) (lf 1482915)) (node (lf 133602945179827) (lf 1693419987324829752) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7600770206283894702214) (lf 113263389532298) (lf 10940039198) (lf 7600770206283894702214)) (node (lf 10671579275) (lf 119311441764505) (lf 10671579275) (lf 10671579275)) (node (lf 8486322021408760414342) (lf 1044962122311188646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1499191) (lf 1958111) (lf 1499191) (lf 1499191)))) (node (node (node (lf 89070240874630) (lf 1531963) (lf 3449251) (lf 89070240874630)) (node (lf 954862087519248530) (lf 53331750412305) (lf 102266258800686) (lf 954862087519248530)) (node (lf 122056462221454) (lf 14832722075) (lf 122056462221454) (lf 122056462221454)) (node (lf 11879686285) (lf 16040911055) (lf 11879686285) (lf 11879686285))) (node (node (lf 9597722763) (lf 12684992669) (lf 9664544784) (lf 9597722763)) (node (lf 118208171532423) (lf 16309199059) (lf 131953878499386) (lf 118208171532423)) (node (lf 6509797393) (lf 123709890928797) (lf 6509797393) (lf 6509797393)) (node (lf 62126769446929) (lf 134156727894194) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 113809185431691) (lf 14027399367) (lf 86871887822876) (lf 113809185431691)) (node (lf 87421711769747) (lf 1540279456911474710) (lf 126458870415456) (lf 87421711769747)) (node (lf 98967590600866) (lf 1843297) (lf 98967590600866) (lf 98967590600866)) (node (lf 133602945163411) (lf 136905573990584) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 792713258540826760) (lf 13758980237) (lf 10603724830) (lf 792713258540826760)) (node (lf 86322065875085) (lf 136903762043081) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416589993) (lf 66528037642343) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135830) (lf 3473695) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 11208351879) (lf 102816351084699) (lf 83572547584016) (lf 11208351879)) (node (lf 87421443301523) (lf 114912858316945) (lf 11677810734) (lf 87421443301523)) (node (lf 4362330141) (lf 122060556353690) (lf 4362330141) (lf 4362330141)) (node (lf 1433647) (lf 1657386792527921232) (lf 1433647) (lf 1433647))) (node (node (lf 11476885643) (lf 1745097) (lf 85772107743256) (lf 11476885643)) (node (lf 7896026205551489900690) (lf 16309182611) (lf 14362001472) (lf 7896026205551489900690)) (node (lf 6510092313) (lf 14832803997) (lf 6510092313) (lf 6510092313)) (node (lf 132503030849705) (lf 16712114419) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96217938927759) (lf 14564335817) (lf 102265050841116) (lf 96217938927759)) (node (lf 102814874558611) (lf 999917878962176150) (lf 136354475212896) (lf 102814874558611)) (node (lf 96218610196615) (lf 123709958062288) (lf 96218610196615) (lf 96218610196615)) (node (lf 12416622771) (lf 876603) (lf 12416622771) (lf 12416622771))) (node (node (lf 10134659219) (lf 15906611405) (lf 10604068894) (lf 10134659219)) (node (lf 990878240020267148) (lf 136903762026649) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15637881001) (lf 136905372803241) (lf 15637881001) (lf 15637881001)) (node (lf 66524816023607) (lf 3522881) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13356032135) (lf 102816283967642) (lf 95667175669776) (lf 13356032135)) (node (lf 100615985504407) (lf 123709085556881) (lf 123157516910646) (lf 100615985504407)) (node (lf 6509813785) (lf 15101305045) (lf 6509813785) (lf 6509813785)) (node (lf 1071953480082866342) (lf 1085498367919587504) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 95118293082253) (lf 56630687948871) (lf 102264782405656) (lf 95118293082253)) (node (lf 1253401) (lf 16443416787) (lf 16107044928) (lf 1253401)) (node (lf 1466531) (lf 15101321423) (lf 1466531) (lf 1466531)) (node (lf 1080961229026295952) (lf 16712114357) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 96217938911367) (lf 8560262142083443769480) (lf 123155772080156) (lf 96217938911367)) (node (lf 12550643867) (lf 66526963769431) (lf 16643981418) (lf 12550643867)) (node (lf 127005875364007) (lf 128108608643271) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622741) (lf 16376496316) (lf 12416622741) (lf 12416622741))) (node (node (lf 14161207443) (lf 122609439662223) (lf 12483584058) (lf 14161207443)) (node (lf 1302559) (lf 136903761928345) (lf 1302559) (lf 1302559)) (node (lf 102815948431499) (lf 7181262891) (lf 102815948431499) (lf 102815948431499)) (node (lf 136901614297269) (lf 3490135) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204363) (lf 136901614182553) (lf 3482023) (lf 1204363)) (node (lf 99516339658901) (lf 8781650092016033906830) (lf 1335402) (lf 99516339658901)) (node (lf 999886538786652302) (lf 14967087259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992683) (lf 16175194343) (lf 12684992683) (lf 12684992683))) (node (node (lf 92919001391241) (lf 12685107373) (lf 117657408552976) (lf 92919001391241)) (node (lf 118208171532435) (lf 8855378520966094717072) (lf 123157785346106) (lf 118208171532435)) (node (lf 4362313753) (lf 1810637) (lf 4362313753) (lf 4362313753)) (node (lf 35737416622097) (lf 134706483716275) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 43433863667727) (lf 963883583378350214) (lf 10201415704) (lf 43433863667727)) (node (lf 972878684850667656) (lf 14832803989) (lf 131955220676686) (lf 972878684850667656)) (node (lf 1417385) (lf 14967038159) (lf 1417385) (lf 1417385)) (node (lf 133603213615283) (lf 136905641107641) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7600842263877932630150) (lf 14027432139) (lf 95668115193886) (lf 7600842263877932630150)) (node (lf 12550660251) (lf 123709622509769) (lf 12550660251) (lf 12550660251)) (node (lf 11879653543) (lf 1071984270166769830) (lf 11879653543) (lf 11879653543)) (node (lf 1396146124410372118) (lf 1949918) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 9597689991) (lf 103916399648939) (lf 3473785) (lf 9597689991)) (node (lf 1237015) (lf 62127843434513) (lf 11677466670) (lf 1237015)) (node (lf 999886538786652302) (lf 14967005339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15906250925) (lf 16040911023) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403045515) (lf 851282596235411612) (lf 131951059927056) (lf 10403045515)) (node (lf 118209782210711) (lf 16309215443) (lf 133053390143546) (lf 118209782210711)) (node (lf 6510092317) (lf 15101305037) (lf 6510092317) (lf 6510092317)) (node (lf 97318524526737) (lf 134156727763122) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 87420906365063) (lf 14564270279) (lf 10940022812) (lf 87420906365063)) (node (lf 87421711769739) (lf 1540278906820018198) (lf 15033253984) (lf 87421711769739)) (node (lf 1368103) (lf 1013431976714764496) (lf 1368103) (lf 1368103)) (node (lf 133603213598867) (lf 136904768684216) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936828446616682632) (lf 14832771277) (lf 113260301500446) (lf 936828446616682632)) (node (lf 103914386186389) (lf 119311441666201) (lf 103914386186389) (lf 103914386186389)) (node (lf 11879653513) (lf 136905372803303) (lf 11879653513) (lf 11879653513)) (node (lf 101167352037526) (lf 3457327) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 13355835527) (lf 103366643826858) (lf 85771570872336) (lf 13355835527)) (node (lf 100615582834835) (lf 123709085573321) (lf 133052584837166) (lf 100615582834835)) (node (lf 6509813789) (lf 122060556288154) (lf 6509813789) (lf 6509813789)) (node (lf 1360113478899384334) (lf 1657386792527921200) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 1745101) (lf 86871619387416) (lf 13624369291)) (node (lf 7896026202252887867526) (lf 1089988771796639890) (lf 15033172032) (lf 7896026202252887867526)) (node (lf 6510092305) (lf 14832738461) (lf 6510092305) (lf 6510092305)) (node (lf 132503030800529) (lf 16443662549) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113810124972175) (lf 15638077641) (lf 10469507100) (lf 113810124972175)) (node (lf 10537361555) (lf 999917878962077846) (lf 15435907174) (lf 10537361555)) (node (lf 100616656707719) (lf 123709823844560) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058227) (lf 16443613373) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403094675) (lf 1695823) (lf 131951999451166) (lf 10403094675)) (node (lf 990895282651873428) (lf 136904298930377) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8560118009301034123400) (lf 136904835670185) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 66524279136281) (lf 3359055) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 7305658333200028598407) (lf 1548349) (lf 100065222246416) (lf 7305658333200028598407)) (node (lf 118208171548823) (lf 132505178579089) (lf 12214681654) (lf 118208171548823)) (node (lf 4362330129) (lf 15101305037) (lf 4362330129) (lf 4362330129)) (node (lf 1071953480082866318) (lf 1085498367919390896) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 112710479126669) (lf 118211393167559) (lf 10201071640) (lf 112710479126669)) (node (lf 119307280507029) (lf 14295916693) (lf 16241279040) (lf 119307280507029)) (node (lf 1859747) (lf 15101321375) (lf 1859747) (lf 1859747)) (node (lf 1080961228892078224) (lf 1117027414004367540) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 113810124955783) (lf 13893214411) (lf 10469851164) (lf 113810124955783)) (node (lf 102815008776339) (lf 66526426882073) (lf 102815008776339) (lf 102815008776339)) (node (lf 127005338427527) (lf 131407143526567) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 16376365244) (lf 16443187381) (lf 16443187381))) (node (node (lf 12013756563) (lf 8191291231262545068174) (lf 1335360) (lf 12013756563)) (node (lf 1288046537603203086) (lf 9150593986187843240136) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 102816082649227) (lf 1941613) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107875993) (lf 3514795) (lf 101717107875993) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def p2567253 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a26fc2af05a5 0x108a0d6c1ab035a 0x6b60d6841d0352 0x862270c2550471) (w 0xfac1fa44e380f2 0x102c206840287eb 0x102e17782388807 0x1382206c2af0625)) (q (w 0x139e14284e584ce 0x8e2200c4130801 0xb5a14ac2950532 0x139c14340a38146) (w 0x48c08f84288533 0x4f40e7800c89cf 0x93412a82d689d3 0xf14201839689d7))) (q (q (w 0xf160ea81d0872f 0xd441a982b909c9 0x100e19c8317062a 0xf22276c2290941) (w 0x18c085437386e6 0x120e241800c89df 0x7fc06044f180b2 0xfe620383f889e7)) (q (w 0x32203c2a106a9 0x129a27ac0d701b6 0x11f427a44f78452 0x11fc00644f581ba) (w 0x1216242800c88ff 0x8e223ec47d0019 0xd54197832b052e 0xa4c1a944f986a2)))) (q (q (q (w 0xbe41798239065e 0x8e227cc33d09f2 0xc5a27dc32f0656 0x102a27ec32704be) (w 0xc8420142e585ca 0xfbe1f483ee8817 0x13fe2598391091d 0xc4a280c2930471)) (q (w 0xce4190835309ca 0xfee20983fa8a07 0x11ec00644138812 0xfae1f583f088f7) (w 0x8e21f8c15d03e1 0x1640854505864e 0x142604a81088a0f 0xed41e6450b81be))) (q (q (w 0x86401a82168a1b 0x4e409e81f08a1f 0x144e1da83ac8a23 0xd9a28ac0e10211) (w 0x68a28bc15d071e 0x1444006451982ba 0xb1c078808c8a23 0x1204006407780ee)) (q (w 0xb1e0bf819e81e3 0xe820b1c13902c5 0x10121d0c25504b6 0x27c08443e987d2) (w 0x51c0a58208880b 0xc6c13482648903 0x76c10c451b862a 0x6c142451d83aa))))) (q (q (q (q (w 0x147e0708484850b 0x432290c1850305 0x10041fb405f80be 0xc9428243f78732) (w 0x100603e8108864b 0x14161f081e307b5 0x148e0c3818b033d 0xefa292c167033d)) (q (w 0x149e1f083db03c6 0xe1215bc2bd056d 0xb8411c439b8736 0x8fe16c82d5047e) (w 0x8e2294c2af0635 0xb0411c452b863e 0xb8417382388a5b 0x14c612182d88a5f))) (q (q (w 0x82a17bc2f70471 0xb7c1e14533828e 0x6f40a381ba8a6b 0x6f614b85008377) (w 0xa5e0f6816902c5 0x42403f850183e2 0x10e40064537814a 0x14e61c783588873)) (q (w 0x8e20a0c1410019 0x12408542a18542 0x14f60e581f08a77 0xd4229fc1cb0439) (w 0xf6a2a0c35304aa 0xb9405145438586 0x151616283aa8147 0xf7a2a3c33f0a15)))) (q (q (q (w 0x5d41e645498642 0x6441c243c98792 0xc6c13483148a97 0x153e0e583b08a9b) (w 0xc54189803704c9 0x7641d483be806f 0xbe41798238877f 0xbc617882f68aa3)) (q (w 0x68a150c29b0541 0x14961c882f78a4a 0x42a2a9c1cb0759 0x48c247455581a6) (w 0x156602481048aaf 0xe522adc12f091d 0x156c22843958516 0x15761db83aa8ab7))) (q (q (w 0x157e0ab81ff03dd 0xff22abc55708cd 0x6c16a43fd87fe 0x92416943ff85a6) (w 0x15c233424987fe 0x640b1441d883a 0xf6a2b0c1eb03da 0x4dc20e4563876a)) (q (w 0xcac1ed441d8246 0x13ec1ed432b876e 0x424017810c8acb 0x4fc1ac456787ca) (w 0xd6e09f835a86b3 0x60a0e9c13d03a5 0x4ec0c041838276 0x59609c81648303)))))) (q (q (q (q (q (w 0x13f20e8c13d03a1 0x4f41e244fd8686 0x14a61a08528878b 0x14e2290c13b0a41) (w 0xd1c2984539827e 0x15a619f853a8a63 0x322afc0a10abd 0x51400641398272)) (q (w 0x4fe09f800c828b 0x3209dc13b0019 0x50c006413d827a 0x1196232800c8287) (w 0x32245c48b0019 0x113c00644898912 0x121e243800c889f 0x532006c41b0019))) (q (q (w 0x240a64005800a 0x2e005814c8013 0xe6a0a6c2bd077d 0xcec11f439b84e2) (w 0x8e4156855c847f 0x1409e43bf86b2 0xa4c1c9441b8012 0x4c05b429b8536)) (q (w 0xc03e85008abb 0x8640c381808a03 0xc5a2b6c21d0ad7 0xa6c1f3426184c2) (w 0xa6e1df831f06a6 0xefe1e184130599 0x1512209c3d50919 0xaf41d845458576)))) (q (q (q (w 0xce414d42bd875a 0x15be1c383e68537 0x8e418e8277006d 0x12441c683e6863b) (w 0x8e4156829b063a 0xc762a583de8537 0x33c085802d01e9 0xa6e19c829a805b)) (q (w 0x152e198829d06a5 0xd9a2b8c0310301 0x11422b9c36b029e 0x39c06e8467022a) (w 0xc5c24a8413091e 0xa6c18f833904ce 0xc7c19c83528827 0x7aa14dc4130536))) (q (q (w 0x15ac29f416782ce 0x2441df431f8396 0xefe00a81388123 0x432048c1f70121) (w 0xf4424a41f7809e 0x15ae19c83508827 0xeec18ec31d07b5 0x104e20984968777)) (q (w 0x20c280429b8536 0x42405f80f4892f 0x15d600b82d88a03 0xcd619a83370471) (w 0xcde29382c10a85 0xe761cf82570739 0x9921cfc3b90759 0xd142ab452784d6))))) (q (q (q (q (w 0x9b6136806e8a87 0xd8a2adc3290ab5 0x119a2bbc36904a2 0x3740738451022e) (w 0xf5424683150af3 0x89c0c0457b892a 0x150c2bd457d843a 0xf841d4857c8af7)) (q (w 0x994188826b07b6 0xc442bc83168623 0xc4624a83d5091a 0xc5c019810b0aad) (w 0xf54246831101d6 0x104c2bd8277092a 0xf7c1d482188623 0xc462a183108827))) (q (q (w 0x150e1d783d90431 0x862188c55b0621 0xe9c1ee455781ba 0x75c0e9455b8432) (w 0xf822bcc21d0436 0x71c1d642118422 0x36410d457b8772 0x15fe03f81ec8afb)) (q (w 0xf9a2c0c2a106a5 0xb841a845838672 0xa6a2c2c33b0b02 0xc4424983210a82) (w 0x16260e581ea8b0f 0xc4424983390b0d 0x32403a808c8623 0xb8c11c4075818e)))) (q (q (q (w 0xbd411c42e385da 0x9bc27042ed85fa 0x35c18a42f58582 0xef411183de89c3) (w 0x162e0e481f08b0f 0xa6a2c6c027018d 0x6441ef429b846a 0x9d413583128b1f)) (q (w 0x164e19385628b23 0xb8a2cac2650631 0x165e15783410b22 0x862137c26f0471) (w 0x165c2c945998396 0xd7c1f342e385c6 0xf40364593868a 0x166e1a2810a8b2f))) (q (q (w 0x48c228846701ba 0xe042b14451825e 0x15c08544678472 0xeee1dd823880af) (w 0xf8a20ec41d08a1 0x10742474451829a 0x14b220ec3d5091a 0x107424a426984d2)) (q (w 0x107624983110922 0xace15980a905a9 0xd9a246c2b509c1 0xf9a122c161048a) (w 0x9c411c43678686 0x125627482188927 0xd4a270c0a50211 0xcf40de859d8642))))))) (q (q (q (q (q (q (w 0xc44248841d0536 0xc4604e810c8537 0xcf600c807d0271 0x11ea20ec24305ad) (w 0x126a248c0cf019a 0x8e22cfc4530256 0x11ea2d0c331065a 0x86a2d1c00b0012)) (q (w 0x142d145a581ba 0x169e09a849a8b47 0xb0e16182b90755 0x68a2d4c0510341) (w 0xf7a0b2c52502ca 0x740d145ab83ae 0x14ae160852a803b 0x14860d085210345))) (q (q (w 0x16b618b80810625 0x16be19f80d10215 0x16c6121805304fd 0x4f22d9c3250629) (w 0x4f22dac07b0026 0xaec13745b780f6 0x1452137c31b062e 0xabc1d842bb814e)) (q (w 0xeac0ec83b08b73 0x7441d845bb855e 0x7ba2ddc2af0b76 0x4e40d145bd82ba) (w 0xae416b45bf8276 0x147a16bc2430a62 0x29c084451f81ca 0xa0c126826e814f)))) (q (q (q (w 0xca407c426f850e 0x14c60d584208507 0x17060698329062d 0x170e05580a50905) (w 0x2de0008007016d 0x7bc0f580ab0b6d 0x8e415685b28b8b 0xd5419681bc8b8f)) (q (w 0x172e127824a8b93 0x9ea2e6c3b50aa5 0x48421145cf847a 0x4222e8c4b708da) (w 0xa2c13c45d381a2 0x1756097844c84f3 0x11e259804708d9 0x175e004800508f9))) (q (q (w 0x26c2ecc05d0219 0x142607085088bb7 0x67c0ce802f077d 0x175e00585d6877f) (w 0x119202fc34b00bd 0x177600580050012 0x14004800b08fd 0x16402e847e8bbf)) (q (w 0x17c03181628bc3 0x38c23f4063821a 0x61c10c45e381be 0x15dc12345e5843a) (w 0x12e411e84b48aef 0x163e2c783da8bcf 0x86a2f4c07f03e1 0x131a291c17b0a46))))) (q (q (q (q (w 0x1212146c28d0522 0xa4625380e301be 0x29a263c5390759 0x37c05345eb819a) (w 0x16400640a78692 0x14ba2f6c05d00aa 0xc410d45ef84d6 0xd622f8c0e30216)) (q (w 0x16d410c4387870e 0xed41ee45b58216 0x16d62f885b48be7 0x146a13ac2750709) (w 0x100600383450802 0x9d61ee827507bd 0x17741eec1550b51 0x17c60bd817f0276))) (q (q (w 0x674028804b0271 0x8e22f8c5f1033e 0x68214ec29d0546 0x16922fac0130032) (w 0xc941f045a58452 0x17e61e984788bef 0x11ac2fdc3d508e9 0x17fe1e884788bfb)) (q (w 0x180621b813508d9 0x11d2301c135086d 0x8e2302c47907a2 0x37418a42a5854a) (w 0x182611583de8c0f 0x242305c25b06f1 0xf94140409185be 0xb7c21e427f84fe)))) (q (q (q (w 0x95c1bc42818962 0x2942f484e086f3 0x38407281388bd3 0xb4c12882488c1b) (w 0x676018819c8493 0x682015c2590055 0x1544203419d833a 0x5fc2db42d38466)) (q (w 0xf9a203c2190436 0x4dc239460f871e 0x100a273c4e70832 0x14bc1aa46118646) (w 0xa0e06982828c27 0x11ea295c2e70a55 0xe6a30ac0950136 0xd0426f439b831e))) (q (q (w 0x170e05785c289bf 0x1702273c4e70ba1 0x27430a45c1868a 0x15e1a580568ba3) (w 0xaea2aac3450aa9 0xd1c2d842bb8692 0x106e005841a8b63 0x7da16bc34705ad)) (q (w 0xd1428446158136 0x5961c881648a13 0x1002031c34b00c5 0xd0c137440181c2) (w 0x2d400180b884df 0x2e60c48384816b 0x14622bac0130ae9 0x3342704519871e)))))) (q (q (q (q (q (w 0x2940e681f08c2f 0x4a422b46198bc2 0x2942bf84e08c37 0x18761a283e68aff) (w 0x9862e3832504c1 0xeb2192c09d0211 0xa3c261461f86be 0x2c2df428f8852)) (q (w 0xda62bb83688b7f 0xf822bbc339062d 0x62410b46218706 0x189619083e08c47) (w 0xd92313c3310a5d 0x2c09f436b86d6 0x106a314c0050012 0x2c09c41c38386))) (q (q (w 0x18b615783fe8c57 0xb3a317c0dd062d 0x72c10b42cf87fa 0x162400c81ec87fb) (w 0x77c1d640198396 0xb64127852c8c63 0x5740f5424f85aa 0xefe07483be85ab)) (q (w 0x862296c34707cd 0xe429446338446 0x142434635806a 0x4ea31bc00b0012) (w 0x3c231cc00b000a 0x3c60058009000a 0x12aa31dc3b50795 0x12121e9c3d307a2)))) (q (q (q (w 0x2e004800b000a 0x12ae08c811d0851 0xabc2a6824f0629 0x96c26f463d8682) (w 0x95426f425184a2 0x98c124424d849a 0xebc1ae807b027a 0xb142a2862d09be)) (q (w 0x14a4128823904d2 0xd0418a854d0c7a 0x4c0844249855e 0x9a60b681b884a3) (w 0x116c162c3310aa1 0x14e40c0433185d6 0x137e0a5853286bb 0x120a299c1550341))) (q (q (w 0x4222a2c10b019e 0x18fe06885b58b6a 0x7be0b080a103dd 0x862320c0d50905) (w 0x154085464381aa 0xb1e02582c68c8b 0x191e030815b0341 0xf2a324c0cf0a75)) (q (w 0xcb414e436f86de 0xf2e1aa832d86a2 0x116c325c54b0aa2 0x47c08a84c9084e) (w 0x193608d84430246 0x193e04a80cd0209 0x132a328c2930aa1 0x1542329c4a507aa))))) (q (q (q (q (w 0xbb41e7465584e2 0xe06103838106ea 0xbb21e7c3390629 0x21407b4327864e) (w 0x42c04a84f08caf 0x176c2a244f18212 0x33424145458c9e 0x176c2a284f100b2)) (q (w 0xd4c179829c89e3 0xe2c1f3454586a2 0x19661da83de8bb7 0xd4c1a88655066d) (w 0xa7c15246558642 0x6742fa85b6853f 0xa960ae85bd03d6 0x7aa1cec39d0bed))) (q (q (w 0xd3a2fac1d703b6 0x5fc2be434f8aa2 0x6440c4821a8afb 0x196e07581388bef) (w 0xa34212828b085d 0x5ec0d7819e851b 0x18e600486388cbb 0x8161de82050799)) (q (w 0x86a1dec2270c45 0x89c0c4858f060e 0x85c2878180879b 0xf8418382188c47) (w 0xf341b885de8cbf 0x19861da81c70c76 0x12fc331c3d10975 0x86c0c2839c8ccb)))) (q (q (q (w 0xe761f282270bee 0xe7418382270c41 0x161c1938204860f 0xc6401c8180840b) (w 0x8641f0814d0bee 0xca411480dd07be 0xe429343278b4a 0xf8415b8319073b)) (q (w 0x8a406e83df0cb2 0x7aa15bc5a50652 0x72c33243198272 0x18e410e450f8a1e) (w 0xd1423545278836 0x127e1ea849e8b0f 0x13122fbc34508e5 0xf5425d44c587aa))) (q (q (w 0xf5426746218942 0x10b2334c4a70ccf 0xf5422f466b87aa 0x13761ea84dc8cdb) (w 0xade1948657056d 0x3e2320c0d90c81 0x70c3194657807a 0x89c29341c38012)) (q (w 0x8b432b42238446 0x18ce04380c08a4f 0x3de043822b01ed 0x1b2115c13d0631) (w 0x7fc2c6406d8076 0x16360e486428633 0x13dc19380dd056d 0x45422e8343041a)))))))) (q (q (q (q (q (q (q (w 0xec03742b78246 0x48c15b866889ef 0x5d40b48362856f 0xd0415b436387ca) (w 0x190e06e85d4856f 0x9d41c080090301 0x8141da85f3079a 0xe04321821a8703)) (q (w 0x190e19385d48703 0x190c23a83810bfd 0x105a1c0c2b7068a 0x161a2ffc12f026e) (w 0x197a1c0c2b70702 0x25c23243bd877a 0xd640b0813e8c87 0x89411085dc8caf))) (q (q (w 0x8a41a285d48cbf 0xe0415b8587056e 0x156606785588703 0xd141c082b70bf5) (w 0xe0415b85f68703 0xaa416783f2856f 0xed40e083ab03ce 0x45c22b41c18a26)) (q (w 0x704167c32703cf 0x12d425980930bce 0x128425f83410686 0x12ec1ac83d507a2) (w 0x123c25c815108da 0x115c114855a82a3 0x32e07f81170196 0x126c1a28151096d)))) (q (q (q (w 0xd8c33040ff856e 0xc1420985630446 0xed428983ab061e 0xf541e884a1097e) (w 0x177a0a8c2b701fe 0x8141b78307040e 0x115c27682748383 0x24c0658117079a)) (q (w 0xd6c1da8341096a 0x15cc1ca40938942 0xdf41bd823b0332 0xfbc1fc827904f6) (w 0xa2c04983ed07d2 0xf5425081c1097a 0xf940a8835b076a 0x3fc236849b096e))) (q (q (w 0xd1402384b30976 0x1282023c2b7091e 0x24e23683d5059e 0xd1425d8047096e) (w 0x1282023c343056e 0xf4425f83d50b9a 0xadc1ac84bb008e 0x12dc1a280928197)) (q (w 0x24e15b84bb0196 0x88a065c2b70cc9 0x162428780eb02b2 0x25c23f83d50942) (w 0xf5425040ff83de 0x32c07f81ed0396 0xadc25d8093008e 0x72c11383bc8127))))) (q (q (q (q (w 0x177c33283d50942 0x11c04981ff03f6 0x11fa023c2b70976 0x61431c409381b2) (w 0x3fe1ea86368197 0xf5426d41518bae 0x128a0e0c3d3095e 0x137425841ef898a)) (q (w 0x81e0f183ac840b 0x127c24c41d783ae 0x12b40bc84d88447 0x9ee29884ac84f3) (w 0xa2e091811d087d 0x10d215bc1230c05 0x1132167c11d022e 0xb3e16784370252))) (q (q (w 0x4860908133086d 0x48420c811d0829 0xb0c1bb8300823b 0x12b2090c63b0a1a) (w 0xc0626c82c387aa 0x135a182c0130a79 0xb62183c4a907aa 0xd7c1ac42d986c2)) (q (w 0x24002862a864f 0xd86131822a86b7 0x42a1b1c61f0c39 0x17121b7c04901ca) (w 0x7da1bbc22b02c2 0x39431e437b8156 0xe0607084e086fb 0x18b2087c05b021d)))) (q (q (q (w 0xd141b743958682 0xeae03d84e286df 0x86a152c38f0549 0xce432a430d861a) (w 0xf360c48638877b 0x10f21b0c361062d 0x10b21e9c44707aa 0x5e60bc82790356)) (q (w 0x121213cc57f06ed 0x2ac02f43ed8c92 0xa0614084a480bf 0xfbe1a882f30b01) (w 0xb7e26582df088d 0xfce25282dd094d 0x15821fcc11108b9 0x17e4235416782ce))) (q (q (w 0xfce1f984b0887b 0xa0410283d505bd 0xb7e0bd86388503 0x1802235c1530339) (w 0x4cc21144998516 0x127e06f84e08267 0x128e2f081370bd9 0x178c252c1350871)) (q (w 0x1264251810b01c6 0x14f224fc499093e 0x43214bc1cb052e 0x142c254c09d0946) (w 0x12be02a810c895b 0xe42a983d9062d 0x12c610c821d06b2 0x131610d82270385)))))) (q (q (q (q (q (w 0x8a42be858d08fd 0x135e256849e8997 0x1994258c1cb0961 0x178c052847f09b7) (w 0x72c31a821c89bb 0x2cc0758663097e 0x1e42b644e388fe 0x138c00384ed8392)) (q (w 0xa5c33244dd89ba 0x136a26ec4dd09c7 0x138c04b847f01d6 0x13140be81c2812f) (w 0x115c06a809282fb 0x24e2f1846d022e 0x18fa04bc09709b9 0x126421a81178452))) (q (q (w 0x70e04b812f026a 0x86c10c81c90275 0x8640e58604898b 0x70c192844d0452) (w 0x70e04b8123025e 0x136e07180d90899 0x113a26ec09d0c85 0x119206fc0df01a2)) (q (w 0x136c06f844d01aa 0x25c09781230386 0xc9429d8414812f 0x4ce099843e8387) (w 0x48c09a81c30bf9 0x70e04b8621026e 0x3fa271c0970c41 0x11f40a08143028a)))) (q (q (q (w 0x119426e810881ff 0xca4246447d8872 0x113421ec4e1087a 0x48c09a847d09c2) (w 0x25c0e184e3025e 0x274094843e8387 0xbc067810d08ae 0x79e0f3846c8253)) (q (w 0x137607085c30a21 0x138e067809d0869 0x432286c0db0899 0x138e286802f09c6) (w 0x143606980e1089d 0x143423280d70899 0x4bc091813509c6 0x25e04b81c30c42))) (q (q (w 0x8720e1c391050d 0xa1e07f813d0276 0x1f42c581530c71 0x48c22641538a9e) (w 0x11f20f3c1e7025e 0x8a4265857d0246 0x127c25680bd03ce 0x127e194831488fb)) (q (w 0x10d2256c2290989 0x4a4067812f026a 0x1192094c0070952 0x24c06a84c58246) (w 0x131423f44cb83ce 0x138428380fe898b 0x11fc25484a489c3 0x135c270812901c2))))) (q (q (q (q (w 0x188409185fc81c3 0x1882094c00708fa 0xa1c256843d0246 0x1312094c1e70252) (w 0x79c09480db01ae 0x11aa04bc09701c2 0x125c1d840d7836a 0x4f42b640e1839a)) (q (w 0x7660ec85aa8253 0xa1e16480e509b9 0x20603f80810761 0xb2609b81350829) (w 0x37a21ec1230bbd 0x24e04980e3025e 0x37e0f380d90995 0x108a235c12f089d))) (q (q (w 0x4b62ff8457025a 0x11f62c7822f07bd 0x56c03083910a41 0x125e08d844082b7) (w 0x6840d1816d05bd 0x43e072810e85bf 0xa4c0de82ab047d 0x7c404e820a847f)) (q (w 0x50409c813d0456 0x39c2da4145828a 0xaae09584148527 0xda0fbc0ad03ed) (w 0x105a11bc237055a 0x10d2252c1270262 0x4c422442ab8556 0x6340204449885e)))) (q (q (q (w 0x12a613885628083 0x232256c0e30ad1 0x132e06180c703ba 0x105a155c4a50555) (w 0x11ca20bc11f022a 0x47608e84450956 0x12ae26781230975 0x130c25981370849)) (q (w 0x135e09b842c884b 0x11b226ec4ab08e9 0x44622b843f0222 0x111a270c11b0869) (w 0x133a271c4bb026a 0x4c421444d789ae 0x1382164c2c9088a 0xa8c1aa44e1822a))) (q (q (w 0x138e27184ce8547 0x12dc22e811508e5 0x26406141e783ce 0x4cc25b450d810a) (w 0x12b420a41338592 0x143e093812b0872 0x113c26d85690949 0x136e07e850f086a)) (q (w 0x143e21b81270899 0x2b4086804f0555 0x136e053833b09b6 0x44608884e10a1d) (w 0x13860e3817b0835 0x86224ac57d0929 0x16a2270c21b09c2 0x13a42b6415f82be))))))) (q (q (q (q (q (q (w 0xec01e81808a1f 0x3441a484048a43 0x154e32484388a63 0x13a406a813b042d) (w 0x106206ac57d092a 0x11a210bc44d0256 0xff2226c49d0246 0x85a01ac599006a)) (q (w 0x67c14d4217882e 0xed41b98466833f 0x105e09184be86e7 0x2c61a380b10839) (w 0x107600080070165 0x185408480cd0915 0x118c09b84310ab2 0x11e409a844b025e))) (q (q (w 0x192424544678246 0x10c423380950136 0x4dc23c844b08c6 0x119e0918135025e) (w 0x125604d80950915 0x3ea233c467097d 0x1dc061406b80d6 0xc8c231407786a2)) (q (w 0x119c269812b01f7 0xdbc2acc431097e 0x125428a848a8ab7 0x122e2ac86150ab6) (w 0x122c23c811501f5 0x122e25f846709a6 0x125623384d30a8a 0x47c23c82730a01)))) (q (q (q (w 0x1254218812b08c6 0x134c24583510aa2 0x134c1a984bf08ce 0x118c069848b08ce) (w 0x10c408f812b08f2 0x3ea139c4bf092a 0x12fc139844b024e 0x127a07dc46709a6)) (q (w 0xd4c14e82b901a6 0x10c423183cb01f6 0x46c098812708f2 0x134c25f82730896) (w 0xfec16640fb88ce 0x1972139c4090552 0x1e410e404b8096 0xbdc00441c98392))) (q (q (w 0xf7a17bc17f0a46 0x142df43cb83b6 0x1e423f44318012 0x112e199835080f3) (w 0x120a231c33f0c95 0x11c30a86490a16 0x12b4241446388c6 0x11c419f85470c2a)) (q (w 0x194c09781150992 0x12d40938443096a 0x120c11483aa88cf 0x16bc2b485d3009e) (w 0x119c22d8653067e 0x32613480c888f3 0x11e423883390c99 0x116c32980dd096a))))) (q (q (q (q (w 0x88417b426988ce 0x193c04d8483080e 0x13c402a83e5020a 0x110c238846301a2) (w 0x9a426481350246 0x194c25a846708b6 0x132409b84b484d3 0x194a17bc269084e)) (q (w 0x26e04d810901a2 0x101e238811f0969 0x26e13484270136 0x109c04d833f080d) (w 0x12d204dc2f704d2 0x109c04d845b0256 0x4c425a409b84d2 0x9a4213809b0886))) (q (q (w 0xb4c2d083ee8137 0xcc405f802c880f 0x424241844b067e 0x11c4320833f0a16) (w 0x4ac08f844308b6 0x26c32984b50262 0xb6134842705ee 0x26e01180a109e5)) (q (w 0x9a61e381df0411 0xec217bc08501e9 0x71c0eb8219061e 0xc3e073840a83af) (w 0x151427d82f90545 0xc2c1d842a38672 0xa7c1d143318432 0xe1c1038622878f)))) (q (q (q (w 0x9ea0a5c1c70296 0x5e60cb819902f2 0x74a0cbc52b066d 0x6f20ccc2b1055e) (w 0x5040dc41d38656 0xa2c25b41418286 0x6e61ea84a68287 0xca430380dd0825)) (q (w 0x9b6133826c840f 0xd4a13dc3290c5d 0x34410d428b8666 0x6c420d421b8452) (w 0x11cc08d81428563 0x2ca0a1c499088a 0x1342195c0470682 0xd82146c28d051e))) (q (q (w 0xa3e1ec800101d6 0xcde0b4851d0c71 0x89c1fe81890c49 0xe8e1eb83a286c3) (w 0x102e1d6816d02ea 0x16240b3816b0745 0xd8431180f10816 0xeb42ed856f0296)) (q (w 0x72c1c382bd0542 0xf820b3c3e70712 0x72c11383830662 0x130a0b5c3e7070e) (w 0xe242598167026a 0x3ac258416787ce 0x11040ff855f0456 0x3840b580f102ce)))))) (q (q (q (q (q (w 0x15bc1c483870296 0xc12070c3e70bb6 0x61c1d54015802a 0x125c237414b8392) (w 0x5ae31a841c82cf 0x8ae29f8187066d 0xa861fe83ab0275 0x1f40a5835d0a9d)) (q (w 0x16620a5c0070392 0x72c0f681f10456 0x14e41af82968457 0x52c0f8822b0102) (w 0xf9a0a5c1cb0006 0x72c0f88297864e 0x77c1138004860b 0x7c40f68169075a))) (q (q (w 0xc2c1f043278396 0xc9c1fe83cd0a9e 0x77c0f881690456 0x196c0e581ed075a) (w 0x7c411583e70296 0x58a182c1cb060a 0x78c2fa84c70c3e 0x49c22041638292)) (q (w 0x2741c684b308b2 0x78e11483e7060a 0x39c29f84b10275 0xc140a580ab03c6) (w 0x45422741e387ce 0x52c23f846501ba 0xc9e1f381e301d6 0x9fc14a81bd0239)))) (q (q (q (w 0xa3a059c0b305a2 0xaf431c80b303fe 0xd641c9854f075a 0x4ec018803902fe) (w 0x89c0a583270a7e 0x58c0f180e1060a 0x125a059c1cb07ce 0x11bc0ac858903fe)) (q (w 0x2cc1c684b301e2 0xf9c11381cb02c6 0x37408840b383c6 0x3c6000831f01c3) (w 0x6541c8816709fd 0x2cc05080f1023b 0x2ce18283e703c6 0x2ac050811d07cd))) (q (q (w 0xc1405980350542 0x72c0a3862281e3 0x82c1ae8630823b 0x6242f9414789be) (w 0x3c408e81470c46 0xff415080190142 0xf9c18280b3006a 0xc9422340b38396)) (q (w 0x3c608a812708ea 0x134a07dc3e501f5 0xd1419c8605082e 0xc7207dc0fb07ce) (w 0xf1c216411d829a 0x51e0d481a709b2 0x8a422f81270cc9 0x58e07d83d10382))))) (q (q (q (q (w 0x199409783bd099d 0x111c0e0822908be 0x59e07d83d102c6 0x8a422f812f0cc9) (w 0x62607d83d10382 0xce419082fb06a1 0x111c0b38189099e 0x58e07d83d102c6)) (q (w 0x117a0b3c0e70809 0x454190840301ba 0x199414986050956 0x58c07d83d10382) (w 0xd14255860482c7 0x3ec1e881630672 0xc5c1a2832a81f7 0xeb41ec81638aee))) (q (q (w 0xd4150418986b2 0x4fc0ae84ec806b 0x3ec19e854f06b2 0xd4109817c834f) (w 0x16240ac81a701f6 0x62407d801903da 0xd4109817f0072 0x16240f681a7000e)) (q (w 0x14fa01cc0fb0032 0x7b40d3803901d6 0x6607d80190b12 0x1194227811508fd) (w 0x83407384f501d6 0x28405580e08073 0x14fc0e4803901c3 0x8a4088403981f6)))) (q (q (q (w 0x2ac0708599022b 0xf9a070c0fb0142 0x52e0bf813b0296 0x9f412382330b29) (w 0x150c16f81750a2e 0x1f405483590c52 0x52c09d83e502a6 0x640ed81e902fe)) (q (w 0x38401a81870426 0x15b2054c03901f6 0xe410980a902d6 0x2a607d80e1006a) (w 0x29409d80310b35 0x18e40ff82130152 0x38401a81db030e 0xd600c80fb0072))) (q (q (w 0x89c1fe83cd07c1 0x15ec1858139000a 0x3ac07486570a9e 0xd429e81690456) (w 0x144a00cc01901f6 0xd61a280fb052e 0xecc1d882730a69 0x18741b1835f0073)) (q (w 0x2bc1408653011e 0x2741e9862103f2 0x7ac01a820503da 0xeb2054c01901f6) (w 0x2a41ac80398072 0xd4102828103f2 0x2bc04e865307a6 0x18840f581ed011e))))))))) (q (q (q (q (q (q (q (q (w 0xe7a054c01901f6 0xd140b4820b052e 0x2f41e080a901f6 0x117c199854081c3) (w 0x18841a280f109c6 0x14ec21040e9817a 0xd1407483d50262 0x39413080e50c42)) (q (w 0x2940558345027e 0x6407d80e103e2 0x7c405786530072 0x7cc07d801901c2) (w 0x183408440398152 0xe7c1ac80a582c2 0xd140f881690416 0xe2070c0a901f6))) (q (q (w 0x38404780af0502 0xe61e08019017a 0xd42070c66707e5 0x382074c3450642) (w 0x3861e0865305ba 0xabc15983ff0a21 0xb6c07480e106fa 0x38604e834501f6)) (q (w 0x16e415782d906b1 0xec42c9835881d3 0xa5c1d640eb81f6 0xfec20483c30766) (w 0x38405481f3068a 0xe41e9809d03e2 0x292078c0fb0032 0x29604e81f1068a)))) (q (q (q (w 0xc1c11e806303dd 0xaa407882cb014a 0x384074865301d6 0xf4c0ff809d03e2) (w 0x6407d83450072 0x14ec25240398152 0xc2c19480ab027e 0xebc2c781f1056a)) (q (w 0xed401a815107a6 0x8040fe82030a26 0x18840548039040a 0xd600c80fb068a) (w 0xe61db82ad075d 0x18e0d482c3028d 0x188425581230371 0x2a63358420814b))) (q (q (w 0xa74054811f0c41 0xe405283390b3a 0x3ec00c80350bfa 0xd601c80fa8033) (w 0xe62070c1f50c41 0x5e40d5814f06d6 0xc1c307829b008a 0xfa4165823b047a)) (q (w 0x102420783eb07f6 0xe9407083c30822 0x2a401685650766 0x103415482710602) (w 0x8e42c0829d03de 0xd40de84e50a06 0x6411180fb040a 0xd4416d85410512))))) (q (q (q (q (w 0xbc2022c3210672 0xce41a880450952 0xdca022c0fb0642 0xe1411c83870742) (w 0xe42c782710736 0x3ec28983b50ac6 0x2a409b86208073 0xc74075c29f01d3)) (q (w 0x1d41e940f184e2 0xa0c3108481026a 0x51e05285fc8273 0x3ac1c281930272) (w 0x96407883b907ae 0x3ec138823904aa 0x18c14d40eb8cd2 0xb3404784af053e))) (q (q (w 0xdc11882a9034a 0x102414a83f507f6 0x4dc1e180a90822 0x2942fe862103ea) (w 0x95c126802d05ba 0x19a411180fb0472 0xf6c1d983e1043e 0x3140138208806f)) (q (w 0xfec166808f0186 0x23407083c30812 0x88c04883d30b82 0x19a416e8147040a) (w 0xbfc15480e9040a 0x103418985ad005a 0xecc01b823304ce 0x3ec075850507b6)))) (q (q (q (w 0x3fa01bc2050cd2 0xd401b406386de 0x6602280190072 0x188201ac66d08a9) (w 0xca400c4037825e 0x1143348037006a 0x641a281468033 0xce40a34019808a)) (q (w 0x15c1324039868a 0x50201fc03f0076 0x6cc0db804f0092 0x9c01f807300de) (w 0x170429380f702a2 0xd3405285fd01a6 0xd419480fb091a 0xfe0748039006e))) (q (q (w 0xfc1e981350c41 0x1142ce8668808b 0x155a00cc0190072 0x1540c040458452) (w 0x42c10e84290092 0x79c25b80e70256 0x79a02bc45d044e 0x167402280570526)) (q (w 0x4ec277840080af 0x42c01880130ae2 0x79c073821d0212 0x39c0f34073844e) (w 0x114039808d8432 0x15e00c8057069a 0xd1419c804503cd 0x11b40898422811f)))))) (q (q (q (q (q (w 0x1514048c21708ae 0x1cc190830f0222 0x124a039c08f008a 0x15042a483e1076e) (w 0x114039808d0642 0x64047805701f6 0x15e1b784868033 0x35a039c3450701)) (q (w 0xd04206408d8716 0x2a61a584ee811f 0x57a06bc343021d 0xce42ce40e1871e) (w 0x3ae1a2816681d3 0x184a078c0030a6d 0xcfc225410f8676 0xe4403085328227))) (q (q (w 0xd1406981088273 0x8e01181768283 0x15da0a5c3910a59 0x53e19081970bde) (w 0x54e16783f90889 0x19206ac22901a9 0x79a0acc003000e 0x6442b1415f81f2)) (q (w 0xf941ee41678cb2 0xee430441698366 0x5de0da82b082d7 0x3ea0bcc3910535) (w 0x55414d417d855a 0x19a401b803482ab 0x10a201ac3290642 0x4b422e84b70256)))) (q (q (q (w 0x4b601080c2806f 0xbb43348271007d 0x106c1e4856305f6 0xd40b3801903b2) (w 0x48201fc0fb076a 0xeec1ac827101d2 0x18ec12d837506e2 0x106c1e482e30ac6)) (q (w 0xd40b3801903b2 0xfe01f80fb076a 0x8041e2848d045d 0x640ec841b007e) (w 0xd407d865902ce 0x6cc2ee403f8072 0xea43034121835e 0x44419c83210a92))) (q (q (w 0x45608a80fb0032 0xf940f38229040d 0x6415181cf0be2 0x59e2fe812101f6) (w 0x59c08ac1150285 0x37430841678bfa 0x59e0a481668303 0x45608a82a303cd)) (q (w 0x3740c3c4e101f5 0x4560b381150cbe 0x152c087852f0659 0xdb41fb85ce82cf) (w 0x31c0ee80c28313 0x126c08f841e818f 0x182c1bc83548323 0x65e0ef83ca8327))))) (q (q (q (q (w 0x69626a81370865 0x69e07d81c70031 0x10d4222812f087d 0x6de093845c8357) (w 0x6e61a082af0ae9 0x70601b855509cd 0x3e20c8c19108d1 0x1c01d808b03c2)) (q (w 0xd1412885548117 0xe3412240f981a6 0x72602f8142838f 0x9dc1a180b301f5) (w 0x76e02f84e68167 0xa120eec0b3007d 0xabc07d41df8026 0xa5413685b083c3))) (q (q (w 0x14c12183470146 0x28e05082d70042 0x1aa0f1c1fb0c65 0xa5404480c30582) (w 0x165c01e818b00de 0x22412082fe807b 0x55c04d8319003e 0x79c0f1803d000a)) (q (w 0x14c01080a300be 0xf605081dd03b6 0x6ea02fc3910c8d 0xd9a029c05300c2) (w 0x157c0a8406b8712 0x3ec00c81c50396 0xb6c05882808113 0x22408d83d28143)))) (q (q (q (w 0x40ba85c50bfa 0x72c0a881570c42 0x22607d8019038a 0x640e581dd0141) (w 0x74c07440a181f6 0x2841cb837f0392 0x18840d483d303f2 0xc040ee820506da)) (q (w 0x1ac07d80190396 0x2840ff80228143 0xa6c04481c7060e 0x72c0a8815700be) (w 0x8e07d8019038a 0x28402fc5250535 0x14c0e383070abe 0x60c0a8802302e2))) (q (q (w 0x72c0e2806b0002 0x56a011c0fb0032 0x46c2fe40538002 0xf4c050830706ee) (w 0x1884001800109be 0x14c14d802303ba 0x8e07d80190396 0x96120802504b9)) (q (w 0x8e01184f90079 0x3fc01ec1cd0031 0x8e07d80230166 0x640e2814d08f9) (w 0xfc189831701b6 0x14e13183430166 0x3ec02980b30069 0x16414d40238046))))))) (q (q (q (q (q (q (w 0xd4c3288350806b 0x33c024810680a7 0x22619f861680d7 0xfba050c3490bd5) (w 0x28e19c82d309f6 0x1e2058c1d507e1 0x92420e4079805e 0x6740d8800903f6)) (q (w 0x1e6009807900ca 0x5d403c853d0c41 0x3ec30c8023071e 0x107203cc48f02ba) (w 0x7140fd83f10a52 0xcc01781b10012 0x5c032808d033a 0x18641c780790a2e))) (q (q (w 0x8c247815d01f6 0xa940e281768013 0x3ec247800905aa 0x11fc00a86208013) (w 0x123c1c7815d033a 0xff4310401581f6 0x66c0b681bf0316 0x54004848f01f6)) (q (w 0x57407d861902b2 0x1882004c023091e 0x57400480158b12 0x52004c0fb091e) (w 0x61407d81bf02da 0x57400481a10a32 0x6200ac48f071e 0x6d4032c5df038a)))) (q (q (q (w 0x68428c8185002a 0x3ec1c7815d0012 0x6cc0324009891e 0x2407d848f035e) (w 0x38401e847e802b 0x3ec0048015033a 0x26247815d071e 0xcec0a782af0b65)) (q (w 0x84200ac2e705d2 0x72c0cc80150b22 0xcec00c83d3034e 0x3ec17384fb0a5e) (w 0xf62948578802b 0xd42032c24d09f5 0x5619d8321002a 0x1e62228345056d))) (q (q (w 0x19240fb80a10871 0x1ae05b806a811b 0x2ce1bd86170aa5 0x3e421c807d093d) (w 0x42416480b300d6 0x1e422282b701a6 0x6ac03c808d0356 0x1ae22282c9056e)) (q (w 0x10fa03cc5b901f5 0x20c1e7406b80d6 0xc840ec81d100fe 0xc841e7407f8032) (w 0x2361d880fa8107 0x3ea059c0e50a0d 0xc00c80b789d2 0xa8c04840c3800e))))) (q (q (q (q (w 0x482070c1e70222 0x4860d781b3087a 0xf940d981af0861 0x106408d8414829b) (w 0x4c408f8436829f 0x884314414f829e 0x55e1d380fa82a3 0x3ea0acc3b501f5)) (q (w 0xea407d415b856a 0x5de0e580fa82eb 0x3ea0c1c1cf01f5 0x123407d41858a52) (w 0x6662dd80fa8317 0x3ea0cdc5c701f5 0xe5407d419d8a26 0x6c612680fa8357))) (q (q (w 0x3ea0dac63d01f5 0x8fc07d41bb86fa 0x20604080fa837f 0x3ea0e2c23701f5) (w 0x143c07d408f811e 0x7260eb80fa838f 0x3ea06ac0d501f5 0x6e407d416b82d6)) (q (w 0x19603280fa8373 0x126a07dc1f707d9 0xa8c20f4127824e 0x73606986108397) (w 0xccc093c12708a5 0x73e21d85a7093a 0x4bc09581cb0939 0x73e0e781cb8936)))) (q (q (q (w 0x41c037803b0ba1 0x74e226849a820f 0x73e0e7832908a5 0x11ea0e9c2a303a5) (w 0x124027849105ee 0x1242034c10b00d2 0x9a2034c0690c2a 0x4b406083df02da)) (q (w 0x124407680f30ba2 0x1c403781070076 0x1244084406980d2 0x1a4024804f0ba2) (w 0x149c07b85a280d3 0x9e01080270922 0x4140a6806d0ba1 0x168a036c05501ee))) (q (q (w 0x18ca060c14d0b2e 0x40c0b480c1032e 0x11c02a806d0922 0x73c0e9802700d2) (w 0x72c22940278546 0x49c21d4027804e 0x73424e4069804e 0x9c21d849b026a)) (q (w 0x46c24d406980d2 0x9c21d806908d2 0x1702034c191004f 0xd4c08982f309ca) (w 0x4c424e843b0672 0x73c034849b026e 0x107c2cf8027083e 0x17242b54027804e)))))) (q (q (q (q (q (w 0xf82029c053058a 0xce4114828b04e2 0x1b60d284c080d3 0x128422a812f094d) (w 0x19240fb847e8183 0x6da076c3490142 0x186c25b40f3826a 0x11ca079c06b01e6)) (q (w 0x185423f40f7859e 0x40e0ca81a9035a 0x1e4040807b0369 0x128c24240798332) (w 0x11fa02cc05900ba 0xc8c303407b88d6 0x87407f41058672 0x4c02d85b70276))) (q (q (w 0x131424240ff80fa 0x44e273804d020f 0x46e026829504fd 0x6f2029c34300a5) (w 0x97c1a7412782fa 0x2d4093827f0612 0x2ec009801b0686 0x49e273802300fa)) (q (w 0x49c096c17d0529 0x8c03e80bb03be 0xafc06441318686 0x47400c414d8572) (w 0x53411c80c905fa 0x1f405d80b50022 0x140b880248193 0x8e40648087017e)))) (q (q (q (w 0x97c020818d029a 0x9fc03780710612 0x405a8127025a 0x2ec009801b0022) (w 0x4c41c8838900fa 0x11fa008c1e10046 0x9ac18e4013823e 0x640ec81d08037)) (q (w 0x4408080fe804b 0x39c18580248083 0xd2c03e80410216 0x502008c0230022) (w 0x101c1534041813a 0xa8c27c806906a6 0x1a619983390a82 0x59a037c151030d))) (q (q (w 0x46423640718676 0x1f60a7843f0846 0xbac28681730189 0xfc414d4085810a) (w 0x2ee0618300810f 0xd4a05fc099049d 0x31619c810f065e 0x54a064c3390a81)) (q (w 0xcfc19240ff81fa 0x3de07f80f68203 0x37a07fc34903ed 0xc8418b40938126) (w 0x37e0e082630686 0x43e2e582f504fd 0xc8419484cb01ed 0x35c08d824b04a6))))) (q (q (q (q (w 0xe34008817d021e 0x614137831b062e 0x1c000834301be 0x4089401184c6) (w 0x6008805b000e 0x16c026805300f9 0x13404880010022 0x382000c01100b6)) (q (w 0x600080e501b6 0x9b2003c1e10629 0x2c42de40118042 0x2841a080fa8043) (w 0xa4429d8484809b 0x3fc1a0820d014e 0xd04175807680a7 0xdc056814080b7))) (q (q (w 0x3c02d804f809e 0x16e1a080ad0212 0x16c06382eb009d 0x1332027c00f015a) (w 0x16e25c842b026e 0xd04056804f0219 0x108c0928456809f 0x99c04740a18556)) (q (w 0x16141a084eb054e 0x4cc05681bf00ca 0x4cc06280ff009e 0x1f2027c04f01fe) (w 0x6ac175806580e2 0xb92038c04f01c2 0x1c40a184e70022 0x6e40d5804f011e)))) (q (q (q (w 0xcd417781428023 0x3840d580110c4e 0x5b40654011809e 0x1e2027c1a10346) (w 0x20c0728287027e 0x1c60f082bb0022 0x1e6069807b0a3d 0x26428680850055)) (q (w 0x32015c2eb0022 0x3d2006c4650026 0x19408840138116 0x1c403dc14300cb) (w 0x34c1948006810b 0xd0403d808501e6 0x6d40dd807880f7 0x1ec04f80110576))) (q (q (w 0x112c070407180e2 0x1ec17580710682 0x13da038c071028e 0x41c01481b10066) (w 0x6142a680bf066a 0xd0406e81e1000e 0x139c0f381430022 0xa6151800780e2)) (q (w 0x244006802b06a9 0x441a082eb0052 0xa60038065000e 0xec17086270025) (w 0x3d415f829c8027 0x4c082832306ae 0x44403e80d90076 0xa40038071017a)))))))) (q (q (q (q (q (q (w 0x4c15180148027 0x1a40484029800e 0x1c400980150052 0x29c01e4007800e) (w 0xd040388109015e 0x42c0198031000e 0x1c4003834101c6 0x1c07580708027)) (q (w 0x5410d84da802b 0x44009847f0276 0x4e0388007014e 0x27c02980930211) (w 0x441a080f3006e 0x460098071000e 0x4cc026813501d9 0x4c008853100d6))) (q (q (w 0x18a003c071000e 0x15a008c50901f2 0x117c008818301f2 0x137427184d7025e) (w 0x461a680190976 0x50a009c17b0535 0x8940c34015868a 0xce400a402980de)) (q (w 0x141ad8368802b 0x16f2015c34107ca 0xa40e44031809e 0x18a401540298292) (w 0xefc05b85e48057 0x12c32e81af00a2 0x5402383e502f6 0xac0b480d48077)))) (q (q (q (w 0xa4273803b0686 0xe41a280e101ba 0x11fa015c015008e 0x177c16381690186) (w 0x4541f281230242 0x37401484e70076 0x54023803901c2 0xd64046403d868a)) (q (w 0xb1c08380b702b6 0xf400581b302d2 0x37401d80290056 0xf9401c80e109ce) (w 0xce41a28015008e 0x57401080308017 0x2c3074015871e 0x3bc04d80048043))) (q (q (w 0x9c400683e1045a 0xa7411c830301b6 0x324225816b0c22 0xc8c0c5800701d2) (w 0xc8c0e2800b01c2 0x2c05280fd01c2 0x1fc052400d8046 0x2c2ed400d801a)) (q (w 0xca40c580248053 0xfc00640258016 0x4600884ce8057 0xe440e1801d02c9) (w 0x2c059401d8016 0xe600581088063 0x66a01dc00b0531 0x2c30a403d8016))))) (q (q (q (q (w 0x12e00585e8808f 0x185a026c00b0a35 0x2c13c404f8016 0x14e005864880a3) (w 0x25a02bc00b06f5 0x2c07840638016 0x1ae005832480cb 0x1912037c00b093d)) (q (w 0x2c03b40718016 0x1e6005819280ef 0x45a03dc00b0621 0x2c081407d8016) (w 0x22e005827a810b 0xa6a005c00b0bb1 0x17414d406180c2 0x19e0ca806680bb))) (q (q (w 0xa6a046c17f0535 0x15414d408f82ba 0x2460ca839280ab 0x4a2032c19500c9) (w 0x6540e34097832a 0x26e0ca85208133 0xa6a038c0710535 0x2a414d409f8862)) (q (w 0x86010829a814b 0xa6a053c19502c5 0x52c14d40a98272 0xa6014829a815b) (w 0xa6a02cc0590535 0x5414d400b8016 0x7600e829a802b 0xb2018c0310535)))) (q (q (q (w 0x25401c402d800e 0xe42ae859a812b 0x33404a4007800e 0x15402c8133006e) (w 0x25600685fc80ab 0x302012c1e50049 0x1fc008802507aa 0x8c111801183ca)) (q (w 0x9603d80f28047 0x4f2015c02b0bf9 0x54043805d006a 0xc407c8144802b) (w 0x2e055800a8063 0x512018c0890061 0xd6039836f00ae 0x19a02ec0910b05))) (q (q (w 0x3e401c80a70066 0xce19180d30aaa 0x40403d802f00a1 0x14628f80708073) (w 0x51402480530049 0x15c031805100ca 0x960088027012a 0x10c02a80850311)) (q (w 0x13c035807b019e 0x4cc036805b051a 0xb40118425006e 0x2540128011004e) (w 0x9c01a8094804b 0x2040a2402d8022 0x27408085830ace 0xd6401886210556)))))) (q (q (q (q (q (w 0x25400880270016 0x9402e802d004a 0x104099400b8046 0x2540088027006e) (w 0x27400a4025805a 0x24018804b0556 0x55c2c74009811e 0x1e417c836509f6)) (q (w 0x3c00281f100ee 0x7fc0fd8161002e 0x1ec01c802f00ce 0x24011809d0202) (w 0x9c04a800b004a 0xca002c02d0022 0x10fc050800f8112 0x5600880270046))) (q (q (w 0x1400a800f0555 0x2c01680250012 0x440138023012a 0x15c1b78488800b) (w 0x9c00684770176 0x50423040098022 0x1124217809d0256 0x3423b84bd0012)) (q (w 0xfc0028011004e 0xaac050843e800b 0x940e680350146 0x44013802b000a) (w 0xe742284005807e 0x22c022832900de 0x2600280dd0452 0x12005c0b70009)))) (q (q (q (w 0x39c002400d81ba 0x4610a8004801f 0x1200ac0d10009 0x5dc00240178452) (w 0x4e00980048047 0x12012c08d0009 0x89c0024027841e 0xb62d280048057)) (q (w 0x12017c30d0009 0x2640024031812e 0xd618780048067 0x1201cc0450009) (w 0x604002403f834e 0x10e06180048083 0x12022c07d0009 0x1a4002404b8126))) (q (q (w 0x5e402f809e800b 0x2e40ba83e2809f 0xe419484fd00de 0x2d201cc00d002e) (w 0x90400f803b00ea 0x5b40b7803d046a 0x2a40aa84fd015a 0x4ec31c801100c2)) (q (w 0xe4021803f0032 0x7e0bc80250026 0x9c026817504e9 0x7c00980190022) (w 0x9c13a4011804a 0xf8200fc159033a 0x67c015818f005e 0x2c030801d009e))))) (q (q (q (w 0x5e4008803f0032 0x2407040018002 0xb407040018002 0x7a000c0010013) (w 0xd6400080090026 0x2601180188003 0x162000c0290002 0x3c052859b0802)) (q (w 0x12c28f400b8002 0xf6c00d85768023 0x20c0ba83210052 0x4007800b0032) (w 0x10408840018042 0x166c02480308017 0x1242cd400f8002 0x2e00581428027))) (q (q (w 0x4c00380030065 0x40798133002a 0xd400540038016 0xb2001c0090006) (w 0x34194815f0136 0x139c0708001002e 0xc00280e08003 0x4400740018002)) (w 0x14240228037008e 0x401a80010006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2567253 : (runProg 5 (evenMask 217) (s2567253,get4 s2567253 0) p2567253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h16 h59 h61 h95 h96 h97 h109 h114 h117 h123 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u82 := Z884
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u66 := Z3894
  have good : Claims4 f s2567253 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1429,Z3826,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z2007,Z3994,(R u65 Z450 65)⟩,⟨Z761,Z2271,Z761,Z761⟩,⟨(R Z1072 u117 117),(R u126 Z2793 126),(R Z1072 u117 117),(R Z1072 u117 117)⟩⟩,⟨⟨Z172,Z1532,Z3902,Z172⟩,⟨Z546,Z2054,(R Z4050 u96 96),Z546⟩,⟨(R u16 Z786 16),(R u126 (R u109 Z2358 109) 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1180 u95 95),(R Z2910 u128 128),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1779,Z3928,(R Z298 u66 66)⟩,⟨(R Z612 u80 80),(R u98 Z2154 98),(R Z4077 u96 96),(R Z612 u80 80)⟩,⟨(R u82 Z901 82),(R u127 (R u109 Z2420 109) 127),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1235,Z3071,Z1235,Z1235⟩⟩,⟨⟨Z345,(R u109 Z1887 109),Z3957,Z345⟩,⟨(R u109 Z657 109),Z2250,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z963,Z2636,Z963,Z963⟩,⟨(R u82 Z1331 82),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1442 u96 96),Z3858,(R u65 Z29 65)⟩,⟨Z498,Z2011,Z4010,Z498⟩,⟨(R (R Z773 u80 80) u95 95),(R u109 Z2307 109),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u82 Z1109 82),(R u127 Z2840 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z185,(R u126 Z1536 126),Z3909,Z185⟩,⟨Z554,Z2064,Z4059,Z554⟩,⟨(R u16 Z790 16),(R u126 (R u109 Z2365 109) 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1191,Z2948,Z1191,Z1191⟩⟩,⟨⟨Z328,(R Z1795 u97 97),Z3936,Z328⟩,⟨(R Z617 u80 80),Z2170,Z4115,(R Z617 u80 80)⟩,⟨(R u82 Z907 82),(R u127 Z2427 127),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1273,(R (R Z3118 u123 123) u128 128),Z1273,Z1273⟩⟩,⟨⟨Z383,(R u98 Z1936 98),Z3964,Z383⟩,⟨(R u109 Z663 109),Z2255,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u82 Z998 82),(R Z2646 u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1375,Z3335,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1479,Z3864,(R u65 Z116 65)⟩,⟨Z522,Z2031,Z4022,Z522⟩,⟨(R u16 Z778 16),(R u109 Z2320 109),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u82 Z1120 82),(R u127 Z2852 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1628 u31 31) u64 64),Z3915,(R u65 Z232 65)⟩,⟨Z558,(R u109 Z2103 109),Z4063,Z558⟩,⟨(R u16 Z794 16),Z2370,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1212,(R (R Z2964 u123 123) u125 125),Z1212,Z1212⟩⟩,⟨⟨Z332,(R u98 Z1828 98),Z3943,Z332⟩,⟨Z647,Z2211,Z4137,Z647⟩,⟨Z935,(R (R Z2484 u80 80) u128 128),Z935,Z935⟩,⟨Z1282,(R u63 (R u61 Z3135 61) 63),Z1282,Z1282⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1943 98),Z3970,(R Z404 u80 80)⟩,⟨Z704,Z2261,Z704,Z704⟩,⟨(R u82 Z1009 82),Z2682,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3543,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1496 u95 95) u125 125),Z3897,(R u65 Z128 65)⟩,⟨Z542,Z2044,Z4034,Z542⟩,⟨(R u16 Z782 16),(R (R u109 Z2327 109) u125 125),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2884 u55 55) u64 64),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3921,(R u65 Z239 65)⟩,⟨Z563,(R u98 Z2145 98),(R Z4073 u96 96),Z563⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u109 Z2411 109) 127),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1230 u96 96),(R u126 Z2998 126),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z340,(R u98 Z1838 98),Z3949,Z340⟩,⟨Z652,(R Z2222 u123 123),(R Z4158 u117 117),Z652⟩,⟨Z952,(R (R (R Z2537 u97 97) u114 114) u117 117),Z952,Z952⟩,⟨(R u82 Z1323 82),(R u126 Z3222 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1982 u47 47) u55 55),Z3978,(R u65 Z443 65)⟩,⟨(R Z721 u80 80),Z2267,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1038,(R Z2699 u114 114),Z1038,Z1038⟩,⟨Z1413,Z3684,Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1430,Z3828,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z2008,Z3996,(R u65 Z452 65)⟩,⟨Z763,Z2273,Z763,Z763⟩,⟨(R Z1074 u117 117),(R u126 Z2794 126),(R Z1074 u117 117),(R Z1074 u117 117)⟩⟩,⟨⟨Z175,(R u126 Z1533 126),(R Z3903 u96 96),Z175⟩,⟨Z547,Z2055,Z4053,Z547⟩,⟨(R u16 Z787 16),(R u109 Z2359 109),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1181 u95 95),(R Z2911 u128 128),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨Z300,Z1790,Z3929,Z300⟩,⟨(R Z613 u80 80),(R u98 Z2157 98),Z4105,(R Z613 u80 80)⟩,⟨(R u82 Z902 82),(R u127 (R u109 Z2422 109) 127),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1262,(R (R Z3094 u59 59) u64 64),Z1262,Z1262⟩⟩,⟨⟨Z346,(R u109 Z1893 109),Z3958,Z346⟩,⟨Z658,Z2252,Z658,Z658⟩,⟨Z966,(R Z2642 u123 123),Z966,Z966⟩,⟨(R u82 Z1332 82),(R u126 (R Z3228 u125 125) 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1446 u96 96),Z3860,(R u65 Z31 65)⟩,⟨(R Z509 u66 66),Z2019,Z4012,(R Z509 u66 66)⟩,⟨(R (R Z774 u80 80) u95 95),(R u109 Z2309 109),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u82 Z1113 82),(R u127 Z2841 127),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u126 Z1545 126),Z3912,(R Z190 u66 66)⟩,⟨Z555,Z2093,(R Z4060 u117 117),Z555⟩,⟨(R u16 Z791 16),(R u126 Z2367 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1192,(R (R Z2959 u123 123) u125 125),Z1192,Z1192⟩⟩,⟨⟨Z329,(R Z1796 u97 97),Z3937,Z329⟩,⟨Z618,(R (R Z2191 u47 47) u59 59),(R Z4119 u117 117),Z618⟩,⟨(R u82 Z910 82),(R u127 Z2428 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1274,(R (R Z3119 u123 123) u128 128),Z1274,Z1274⟩⟩,⟨⟨Z395,(R u98 Z1937 98),Z3965,Z395⟩,⟨(R u109 Z664 109),Z2256,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u82 Z1000 82),Z2647,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3339,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1481,Z3881,(R u65 Z125 65)⟩,⟨Z531,Z2039,Z4025,Z531⟩,⟨(R u16 Z779 16),(R (R u109 Z2323 109) u125 125),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u82 Z1121 82),(R Z2855 u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z3916,(R u65 Z233 65)⟩,⟨Z560,Z2106,(R Z4067 u96 96),Z560⟩,⟨(R u16 Z795 16),(R u126 Z2371 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1214,Z2965,Z1214,Z1214⟩⟩,⟨⟨Z333,(R u98 Z1829 98),Z3944,Z333⟩,⟨(R u109 Z648 109),(R Z2217 u123 123),Z4138,(R u109 Z648 109)⟩,⟨Z948,(R (R Z2485 u80 80) u128 128),Z948,Z948⟩,⟨Z1285,(R u63 (R u61 Z3137 61) 63),Z1285,Z1285⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1944 98),Z3972,(R Z405 u80 80)⟩,⟨Z705,Z2262,Z705,Z705⟩,⟨(R u82 Z1010 82),Z2690,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1394,Z3578,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1497 u95 95) u125 125),Z3899,(R u65 Z129 65)⟩,⟨Z543,Z2051,(R Z4035 u96 96),Z543⟩,⟨(R u16 Z783 16),(R (R u109 Z2328 109) u125 125),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1158,Z2901,Z1158,Z1158⟩⟩,⟨⟨Z275,Z1746,Z3923,Z275⟩,⟨Z564,(R u98 Z2148 98),(R (R Z4074 u96 96) u117 117),Z564⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 Z2414 127),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1232 u96 96),(R u126 Z3003 126),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z341,(R u98 Z1839 98),Z3950,Z341⟩,⟨(R u109 Z653 109),Z2223,(R Z4159 u117 117),(R u109 Z653 109)⟩,⟨Z960,(R (R (R Z2539 u97 97) u114 114) u117 117),Z960,Z960⟩,⟨(R u82 Z1325 82),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1983 u47 47) u55 55),Z3984,(R u65 Z446 65)⟩,⟨(R Z723 u80 80),Z2268,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1051,(R u61 Z2708 61),Z1051,Z1051⟩,⟨Z1423,Z3716,Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1436,Z3829,(R u65 Z26 65)⟩,⟨Z486,Z2009,Z4000,Z486⟩,⟨(R (R Z771 u80 80) u95 95),(R u109 Z2303 109),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1103 82),(R (R Z2802 u114 114) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z176,Z1534,Z3906,Z176⟩,⟨Z550,Z2056,Z4054,Z550⟩,⟨(R u16 Z788 16),(R u126 (R u109 Z2361 109) 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1182,Z2946,Z1182,Z1182⟩⟩,⟨⟨Z310,Z1791,Z3931,Z310⟩,⟨(R Z614 u80 80),(R u98 Z2160 98),(R Z4109 u117 117),(R Z614 u80 80)⟩,⟨(R u82 Z903 82),(R u127 (R u109 Z2424 109) 127),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1265,(R (R Z3096 u59 59) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z348,(R (R Z1901 u97 97) u117 117),Z3962,Z348⟩,⟨(R u109 Z659 109),Z2253,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z967,(R Z2644 u123 123),Z967,Z967⟩,⟨Z1341,(R u127 Z3260 127),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1447,Z3861,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z510 u66 66),Z2020,Z4018,(R Z510 u66 66)⟩,⟨(R (R Z775 u80 80) u95 95),(R u109 Z2311 109),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u82 Z1114 82),(R u127 Z2849 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u126 Z1546 126),(R Z3913 u117 117),(R u65 Z221 65)⟩,⟨Z556,(R u109 Z2096 109),Z4061,Z556⟩,⟨(R u16 Z792 16),Z2368,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1202,(R (R Z2960 u123 123) u125 125),Z1202,Z1202⟩⟩,⟨⟨Z330,(R u98 Z1826 98),Z3940,Z330⟩,⟨Z645,(R (R Z2193 u47 47) u59 59),Z4135,Z645⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2435,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1277,(R (R Z3120 u123 123) u128 128),Z1277,Z1277⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1938 98),(R Z3966 u96 96),(R Z400 u80 80)⟩,⟨Z702,Z2257,Z702,Z702⟩,⟨(R u82 Z1007 82),Z2652,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3464,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1490,Z3895,(R u65 Z126 65)⟩,⟨Z539,Z2041,(R Z4029 u117 117),Z539⟩,⟨(R u16 Z780 16),(R (R u109 Z2325 109) u125 125),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1129,(R (R Z2880 u55 55) u64 64),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z3918,(R u65 Z237 65)⟩,⟨Z561,(R u109 Z2109 109),(R Z4068 u96 96),Z561⟩,⟨(R u16 Z796 16),(R u126 Z2374 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1215,(R u126 Z2992 126),Z1215,Z1215⟩⟩,⟨⟨Z334,(R u98 Z1836 98),Z3945,Z334⟩,⟨Z650,(R Z2219 u123 123),Z4139,Z650⟩,⟨Z949,(R (R Z2486 u80 80) u128 128),Z949,Z949⟩,⟨(R u82 Z1316 82),(R u63 (R u61 Z3139 61) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1948 98),(R Z3976 u117 117),(R u65 Z434 65)⟩,⟨(R Z719 u80 80),Z2265,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u82 Z1011 82),Z2691,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1401,Z3619,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1499 u95 95) u125 125),Z3900,(R u65 Z130 65)⟩,⟨Z544,Z2052,Z4041,Z544⟩,⟨(R u16 Z784 16),(R u109 Z2356 109),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1177 u95 95),(R Z2907 u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨Z287,Z1763,Z3924,Z287⟩,⟨Z565,(R u98 Z2151 98),(R Z4075 u96 96),Z565⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 Z2416 127),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1233 u96 96),(R u126 Z3004 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z343,Z1850,Z3952,Z343⟩,⟨(R u109 Z654 109),Z2229,(R Z4160 u117 117),(R u109 Z654 109)⟩,⟨Z961,Z2623,Z961,Z961⟩,⟨(R u82 Z1328 82),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z447 65),Z2002,Z3986,(R u65 Z447 65)⟩,⟨Z724,Z2269,Z724,Z724⟩,⟨Z1057,(R u61 Z2720 61),Z1057,Z1057⟩,⟨Z1424,Z3722,Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1440,Z3830,(R u65 Z28 65)⟩,⟨Z497,Z2010,(R Z4008 u117 117),Z497⟩,⟨(R Z772 u80 80),(R u109 Z2306 109),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u82 Z1107 82),(R u127 Z2837 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z184,(R u126 Z1535 126),Z3907,Z184⟩,⟨Z551,Z2060,Z4056,Z551⟩,⟨(R u16 Z789 16),(R u126 (R u109 Z2363 109) 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1190,Z2947,Z1190,Z1190⟩⟩,⟨⟨Z320,(R Z1794 u97 97),(R Z3935 u117 117),Z320⟩,⟨(R Z616 u80 80),(R u98 Z2161 98),Z4110,(R Z616 u80 80)⟩,⟨(R u82 Z906 82),(R u127 Z2425 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1268,Z3113,Z1268,Z1268⟩⟩,⟨⟨Z349,(R u98 Z1932 98),Z3963,Z349⟩,⟨(R u109 Z660 109),Z2254,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u82 Z997 82),(R Z2645 u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1478,Z3862,(R u65 Z115 65)⟩,⟨Z512,Z2021,(R Z4019 u96 96),Z512⟩,⟨(R Z776 u95 95),(R u109 Z2315 109),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u82 Z1115 82),(R u127 Z2850 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1547 u96 96),Z3914,(R u65 Z231 65)⟩,⟨Z557,(R u109 Z2102 109),Z4062,Z557⟩,⟨(R u16 Z793 16),(R u126 Z2369 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1211,(R (R Z2961 u123 123) u125 125),Z1211,Z1211⟩⟩,⟨⟨Z331,(R u98 Z1827 98),Z3942,Z331⟩,⟨Z646,(R (R Z2196 u47 47) u59 59),(R Z4136 u117 117),Z646⟩,⟨Z917,(R Z2482 u128 128),Z917,Z917⟩,⟨Z1280,(R (R Z3122 u123 123) u128 128),Z1280,Z1280⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1942 98),Z3969,(R Z401 u80 80)⟩,⟨Z703,Z2258,Z703,Z703⟩,⟨(R u82 Z1008 82),Z2678,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3540,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1495 u95 95) u125 125),Z3896,(R u65 Z127 65)⟩,⟨Z541,Z2042,Z4031,Z541⟩,⟨(R u16 Z781 16),(R (R u109 Z2326 109) u125 125),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2881 u55 55) u64 64),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z3919,(R u65 Z238 65)⟩,⟨Z562,(R Z2114 u97 97),(R Z4070 u96 96),Z562⟩,⟨(R u16 Z797 16),(R u126 Z2375 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1227,(R u126 Z2997 126),Z1227,Z1227⟩⟩,⟨⟨Z335,(R u98 Z1837 98),(R Z3946 u96 96),Z335⟩,⟨(R u109 Z651 109),(R Z2221 u123 123),(R Z4153 u117 117),(R u109 Z651 109)⟩,⟨Z951,(R (R Z2487 u80 80) u128 128),Z951,Z951⟩,⟨(R u82 Z1319 82),(R u126 Z3221 126),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1958,Z3977,(R u65 Z437 65)⟩,⟨(R Z720 u80 80),Z2266,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1021,Z2693,Z1021,Z1021⟩,⟨Z1404,Z3680,Z1404,Z1404⟩⟩⟩,⟨⟨⟨Z139,Z1500,Z3901,Z139⟩,⟨Z545,Z2053,(R Z4045 u117 117),Z545⟩,⟨(R u16 Z785 16),(R u109 Z2357 109),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1179 u95 95),(R Z2909 u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨Z288,Z1777,(R Z3925 u96 96),Z288⟩,⟨Z595,(R u98 Z2152 98),(R Z4076 u96 96),Z595⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 Z2418 127),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1234 u96 96),(R Z3015 u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z344,(R u109 Z1880 109),(R Z3956 u117 117),Z344⟩,⟨Z656,Z2233,Z656,Z656⟩,⟨Z962,Z2633,Z962,Z962⟩,⟨(R u82 Z1329 82),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z449 65),Z2006,(R Z3988 u96 96),(R u65 Z449 65)⟩,⟨(R (R Z750 u31 31) u47 47),Z2270,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1063,Z2753,Z1063,Z1063⟩,⟨Z1428,Z3763,Z1428,Z1428⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2567253 ok2567253)

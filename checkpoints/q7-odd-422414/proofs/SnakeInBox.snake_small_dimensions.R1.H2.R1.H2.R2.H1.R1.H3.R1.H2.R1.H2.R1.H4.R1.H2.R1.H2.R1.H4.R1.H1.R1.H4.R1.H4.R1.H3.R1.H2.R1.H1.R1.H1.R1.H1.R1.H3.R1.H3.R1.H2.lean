import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 11658900734477227884572) (lf 7986896983) (lf 548871)) (node (lf 14161207443) (lf 6241787981) (lf 3162371) (lf 14161207443)) (node (lf 1318945) (lf 549489738181656602) (lf 786467) (lf 1318945)) (node (lf 133602945163411) (lf 129758144512202) (lf 15435874382) (lf 133602945163411))) (node (node (lf 11208417415) (lf 4722659250934311747632) (lf 136905641107641) (lf 11208417415)) (node (lf 100615582834835) (lf 495439944778039310) (lf 83572547584016) (lf 100615582834835)) (node (lf 12953329809) (lf 53332555800657) (lf 138550679928886) (lf 12953329809)) (node (lf 4353710855362368127014) (lf 7584211047) (lf 15435874394) (lf 4353710855362368127014))) (node (node (lf 11476885643) (lf 1663171) (lf 2072701) (lf 11476885643)) (node (lf 7969822190145161560200) (lf 133055135768770) (lf 85772107743256) (lf 7969822190145161560200)) (node (lf 12550758539) (lf 4353927054535982596166) (lf 12885606464) (lf 12550758539)) (node (lf 66524816023577) (lf 132506789224625) (lf 136354877866086) (lf 66524816023577))) (node (node (lf 1187857) (lf 5973352521) (lf 1007727) (lf 1187857)) (node (lf 121506572230797) (lf 531473140380385302) (lf 100066027552796) (lf 121506572230797)) (node (lf 62126769446929) (lf 66528037642281) (lf 1597536) (lf 62126769446929)) (node (lf 4501284810151336165402) (lf 2007157) (lf 4501284810151336165402) (lf 4501284810151336165402)))) (node (node (node (lf 1204359) (lf 12685107357) (lf 7986667575) (lf 1204359)) (node (lf 7748434236364146507923) (lf 15906480331) (lf 3277117) (lf 7748434236364146507923)) (node (lf 35736342732817) (lf 68725987057755) (lf 12214362166) (lf 35736342732817)) (node (lf 1548467) (lf 1941613) (lf 16643981390) (lf 1548467))) (node (node (lf 84122371432583) (lf 106115557171377) (lf 136904768684216) (lf 84122371432583)) (node (lf 12282159251) (lf 62127843434513) (lf 105562780467216) (lf 12282159251)) (node (lf 864779649611399312) (lf 576514084523606048) (lf 12482887738) (lf 864779649611399312)) (node (lf 101717107957927) (lf 7449927759) (lf 16643981402) (lf 101717107957927))) (node (node (lf 86321394720907) (lf 630851) (lf 4722929499900524331068) (lf 86321394720907)) (node (lf 10537361547) (lf 14564368595) (lf 10201096216) (lf 10537361547)) (node (lf 128655344099466) (lf 128108608643271) (lf 128655746220096) (lf 128655344099466)) (node (lf 106115288719513) (lf 132506722107568) (lf 136355146301546) (lf 106115288719513))) (node (node (lf 114910844690577) (lf 13490512009) (lf 909375) (lf 114910844690577)) (node (lf 8117414157133615939724) (lf 66526963769431) (lf 10469621788) (lf 8117414157133615939724)) (node (lf 132504104607889) (lf 136904835915977) (lf 15704342595) (lf 132504104607889)) (node (lf 102816351084699) (lf 16712114419) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1597587) (lf 16980123837) (lf 66528305946681) (lf 1597587)) (node (lf 10537312403) (lf 14027432077) (lf 3342661) (lf 10537312403)) (node (lf 53328528744465) (lf 68725987057741) (lf 12214550582) (lf 53328528744465)) (node (lf 1515669) (lf 139104396091627) (lf 827478) (lf 1515669))) (node (node (lf 109961364447366) (lf 106115490054304) (lf 8389615707) (lf 109961364447366)) (node (lf 48932092846103) (lf 132505178546321) (lf 9664413712) (lf 48932092846103)) (node (lf 56628540153895) (lf 133606435250403) (lf 126456320278586) (lf 56628540153895)) (node (lf 101167352135830) (lf 4722875450107926216784) (lf 15704342624) (lf 101167352135830))) (node (node (lf 1171471) (lf 1745097) (lf 139104597409980) (lf 1171471)) (node (lf 12550627475) (lf 14832836821) (lf 10201284632) (lf 12550627475)) (node (lf 11879669903) (lf 127558852821190) (lf 138551351017536) (lf 11879669903)) (node (lf 16711688377) (lf 4501537042520552914994) (lf 138554572243056) (lf 16711688377))) (node (node (lf 7674638256168252850316) (lf 15638143177) (lf 8658067553) (lf 7674638256168252850316)) (node (lf 1319067) (lf 66526963769369) (lf 126454307012636) (lf 1319067)) (node (lf 12550856883) (lf 136355549880520) (lf 16241942642) (lf 12550856883)) (node (lf 103366643761306) (lf 16712114389) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13355786375) (lf 4362592311) (lf 4722911483303528431672) (lf 13355786375)) (node (lf 14295474325) (lf 61028331806795) (lf 3285391) (lf 14295474325)) (node (lf 10805813393) (lf 138553297895628) (lf 128655075131446) (lf 10805813393)) (node (lf 2007189) (lf 131957302051020) (lf 16241279062) (lf 2007189))) (node (node (lf 13624254603) (lf 614467) (lf 8255332411) (lf 13624254603)) (node (lf 7969714099905612644488) (lf 50033618231379) (lf 131951059927056) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 827491) (lf 136351925076026) (lf 127005875298439)) (node (lf 35737953558569) (lf 4722875449008145956912) (lf 16912449632) (lf 35737953558569))) (node (node (lf 9731956871) (lf 56630687948871) (lf 1056887) (lf 9731956871)) (node (lf 3394471143134332141588) (lf 14832803989) (lf 131951596797976) (lf 3394471143134332141588)) (node (lf 11812552846) (lf 1908841) (lf 1597526) (lf 11812552846)) (node (lf 1531963) (lf 134156727894226) (lf 1531963) (lf 1531963))) (node (node (lf 12013707411) (lf 58829979639883) (lf 8658034753) (lf 12013707411)) (node (lf 1269911) (lf 119311240331416) (lf 136349911810076) (lf 1269911)) (node (lf 16308986035) (lf 4501501009324950700074) (lf 16913031292) (lf 16308986035)) (node (lf 68723839311931) (lf 8121147495) (lf 68723839311931) (lf 68723839311931))))) (node (node (node (node (lf 548875) (lf 12953559227) (lf 7986896951) (lf 548875)) (node (lf 12013756563) (lf 5436448781) (lf 3350935) (lf 12013756563)) (node (lf 18143888220177) (lf 549489738181591066) (lf 15435874339) (lf 18143888220177)) (node (lf 133603213598867) (lf 129758144512170) (lf 15704342606) (lf 133603213598867))) (node (node (lf 13355901063) (lf 4722659250934311747616) (lf 136905574121688) (lf 13355901063)) (node (lf 10268893319) (lf 1712209) (lf 85771570872336) (lf 10268893319)) (node (lf 88521223381137) (lf 576514084792107088) (lf 105565599039546) (lf 88521223381137)) (node (lf 4353710855362368126998) (lf 7584211023) (lf 15704342618) (lf 4353710855362368126998))) (node (node (lf 13624369291) (lf 1728707) (lf 4722929499901061333084) (lf 13624369291)) (node (lf 1269787) (lf 116562394103954) (lf 100065759117336) (lf 1269787)) (node (lf 15772115115) (lf 4353927054535982596134) (lf 12885639232) (lf 15772115115)) (node (lf 12953526455) (lf 132506990739664) (lf 138553901154406) (lf 12953526455))) (node (node (lf 97316510998665) (lf 14027399367) (lf 1007679) (lf 97316510998665)) (node (lf 6936696433977169445004) (lf 531472590289027094) (lf 102265050841116) (lf 6936696433977169445004)) (node (lf 12953460881) (lf 108807456308923179341512744) (lf 827459) (lf 12953460881)) (node (lf 4501284809600976371738) (lf 68727597867123) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 1597575) (lf 16980091067) (lf 2039929) (lf 1597575)) (node (lf 86321931657363) (lf 13758980237) (lf 3178821) (lf 86321931657363)) (node (lf 53328528777233) (lf 53332555816989) (lf 13087719478) (lf 53328528777233)) (node (lf 1466517) (lf 68727060930667) (lf 16912449614) (lf 1466517))) (node (node (lf 110510650499207) (lf 106115557105825) (lf 1121530463204868280) (lf 110510650499207)) (node (lf 12282159239) (lf 62128917192781) (lf 13087408144) (lf 12282159239)) (node (lf 811043) (lf 1859683) (lf 12482953274) (lf 811043)) (node (lf 101717107859607) (lf 1974385) (lf 16912449626) (lf 101717107859607))) (node (node (lf 112710479126669) (lf 11953940565911115726914) (lf 139104664527069) (lf 112710479126669)) (node (lf 12550643867) (lf 14832804051) (lf 13087473688) (lf 12550643867)) (node (lf 3288702989) (lf 128108608643239) (lf 131954281152576) (lf 3288702989)) (node (lf 136902151184567) (lf 1990771) (lf 138554169589866) (lf 136902151184567))) (node (node (lf 6493974569610265067656) (lf 14564335817) (lf 576527830432464958) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 53332287348761) (lf 10469687324) (lf 8117414157133615890572)) (node (lf 131954281685136) (lf 136905372803273) (lf 15705071722) (lf 131954281685136)) (node (lf 846779546229620890) (lf 16980549875) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 106662426919046) (lf 139101174472861) (lf 66527500640313) (lf 106662426919046)) (node (lf 10537345173) (lf 15906611405) (lf 3318163) (lf 10537345173)) (node (lf 53330676293657) (lf 68725987057693) (lf 12214599734) (lf 53330676293657)) (node (lf 2007225) (lf 132507057873101) (lf 15435874390) (lf 2007225))) (node (node (lf 109961364504713) (lf 106115489988768) (lf 8389615675) (lf 109961364504713)) (node (lf 119307280507029) (lf 131955422757064) (lf 9664462864) (lf 119307280507029)) (node (lf 12282290311) (lf 128658297348290) (lf 128655343566906) (lf 12282290311)) (node (lf 101167352037526) (lf 4722875450107926216752) (lf 16107044960) (lf 101167352037526))) (node (node (lf 9731956875) (lf 1745101) (lf 139104597278908) (lf 9731956875)) (node (lf 12550627467) (lf 16443449557) (lf 10201333784) (lf 12550627467)) (node (lf 11879637135) (lf 127558852821158) (lf 639043) (lf 11879637135)) (node (lf 16711622809) (lf 4501537041969656250418) (lf 136355683172466) (lf 16711622809))) (node (node (lf 7674638256168252850312) (lf 14564270217) (lf 8658067521) (lf 7674638256168252850312)) (node (lf 10805764239) (lf 136903762026649) (lf 128653330300956) (lf 10805764239)) (node (lf 12282388627) (lf 1925227) (lf 16643981379) (lf 12282388627)) (node (lf 102816283967642) (lf 16980549845) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 10134610055) (lf 4228341815) (lf 4722911483302723125304) (lf 10134610055)) (node (lf 1237015) (lf 61028197556295) (lf 3309941) (lf 1237015)) (node (lf 12953329821) (lf 121510263619740) (lf 131953610063926) (lf 12953329821)) (node (lf 1098981675520901268) (lf 138554371817676) (lf 16643981398) (lf 1098981675520901268))) (node (node (lf 10403045515) (lf 680003) (lf 8255266907) (lf 10403045515)) (node (lf 7969822190145161576596) (lf 63228026216531) (lf 133050571571216) (lf 7969822190145161576596)) (node (lf 126456052375686) (lf 860261) (lf 138550948364346) (lf 126456052375686)) (node (lf 35737953558553) (lf 132507057856721) (lf 128658296356966) (lf 35737953558553))) (node (node (lf 1187983) (lf 126457260597442) (lf 1056879) (lf 1187983)) (node (lf 3394471143134332141580) (lf 65426915254343) (lf 133051108442136) (lf 3394471143134332141580)) (node (lf 11812520078) (lf 66528037642343) (lf 737347) (lf 11812520078)) (node (lf 33539064422427) (lf 134156727894194) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 14161191059) (lf 112163810721930) (lf 8657969249) (lf 14161191059)) (node (lf 1269903) (lf 136354006204568) (lf 138548935098396) (lf 1269903)) (node (lf 16308920467) (lf 4501501009324950503466) (lf 704590) (lf 16308920467)) (node (lf 68723570860061) (lf 8121147479) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115557187741) (lf 7986798679) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 14027432139) (lf 3260709) (lf 14161240211)) (node (lf 35736342732825) (lf 549489187821797402) (lf 102266795671606) (lf 35736342732825)) (node (lf 1089973376620322962) (lf 129758144315562) (lf 16107044942) (lf 1089973376620322962))) (node (node (lf 13356032135) (lf 4722659250934311682080) (lf 136905574121656) (lf 13356032135)) (node (lf 12282175639) (lf 62128917192783) (lf 100065222246416) (lf 12282175639)) (node (lf 106113677893785) (lf 576514084792107040) (lf 12482797626) (lf 106113677893785)) (node (lf 4353710855362368028694) (lf 7449960551) (lf 16107044954) (lf 4353710855362368028694))) (node (node (lf 13624500363) (lf 1859779) (lf 4722929499901061333052) (lf 13624500363)) (node (lf 50031738724379) (lf 7852466261) (lf 102264782405656) (lf 50031738724379)) (node (lf 15771984011) (lf 4353927054535982366758) (lf 12885688384) (lf 15771984011)) (node (lf 12416639129) (lf 132506990739632) (lf 131957099724906) (lf 12416639129))) (node (node (lf 114910844559501) (lf 14564270279) (lf 974959) (lf 114910844559501)) (node (lf 8117288054694580748428) (lf 1777753) (lf 105563585773596) (lf 8117288054694580748428)) (node (lf 16174817457) (lf 136905372803303) (lf 15435874371) (lf 16174817457)) (node (lf 103916399648939) (lf 13724918087124272316500) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1204363) (lf 139100906021021) (lf 66528306077785) (lf 1204363)) (node (lf 10268876947) (lf 14832771277) (lf 3195205) (lf 10268876947)) (node (lf 53330676293661) (lf 68725718605853) (lf 12214452278) (lf 53330676293661)) (node (lf 2007219) (lf 68727060930637) (lf 737366) (lf 2007219))) (node (node (lf 110511187435657) (lf 869298094524989600) (lf 8389615731) (lf 110511187435657)) (node (lf 819738705199775878) (lf 62128917192721) (lf 9664315408) (lf 819738705199775878)) (node (lf 1315106069726691362) (lf 63229100089443) (lf 12482986042) (lf 1315106069726691362)) (node (lf 100617327796375) (lf 62129856946225) (lf 827488) (lf 100617327796375))) (node (node (lf 112159850864778) (lf 1646787) (lf 139104127525053) (lf 112159850864778)) (node (lf 102814874558611) (lf 16443416787) (lf 10201186328) (lf 102814874558611)) (node (lf 7315365933) (lf 128108608413863) (lf 133053792796736) (lf 7315365933)) (node (lf 136901614297241) (lf 4501537042520553046098) (lf 133057014022256) (lf 136901614297241))) (node (node (lf 7674566190327676371080) (lf 15638077641) (lf 8658067577) (lf 7674566190327676371080)) (node (lf 10805797015) (lf 66526426882121) (lf 10469720092) (lf 10805797015)) (node (lf 1466419) (lf 131957033582792) (lf 16107044931) (lf 1466419)) (node (lf 103366643826858) (lf 139104933028053) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 9597689991) (lf 16980091037) (lf 4722911483303528562776) (lf 9597689991)) (node (lf 117108525703317) (lf 14832738445) (lf 3309923) (lf 117108525703317)) (node (lf 53330676293649) (lf 139103053717661) (lf 12214640694) (lf 53330676293649)) (node (lf 1548437) (lf 139104127639757) (lf 15704342614) (lf 1548437))) (node (node (lf 10403029131) (lf 106115221553312) (lf 8255332459) (lf 10403029131)) (node (lf 101715094462601) (lf 114912656949392) (lf 126453501706256) (lf 101715094462601)) (node (lf 15503646887) (lf 133056343859394) (lf 131953878499386) (lf 15503646887)) (node (lf 100617260679318) (lf 4722875450107926020144) (lf 16241279072) (lf 100617260679318))) (node (node (lf 9731956875) (lf 116561924391106) (lf 139104060407996) (lf 9731956875)) (node (lf 837755303000948874) (lf 14564368533) (lf 126454038577176) (lf 837755303000948874)) (node (lf 11476983951) (lf 127558852591782) (lf 1597518) (lf 11476983951)) (node (lf 136902151184537) (lf 134706483585203) (lf 138554706460786) (lf 136902151184537))) (node (node (lf 10134659219) (lf 15638012041) (lf 8658034801) (lf 10134659219)) (node (lf 1319063) (lf 136903761928345) (lf 131951865233436) (lf 1319063)) (node (lf 16308953267) (lf 59930565173323) (lf 16644595832) (lf 16308953267)) (node (lf 1548349) (lf 1135043461982863572) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 1581121) (lf 136905641238745) (lf 11208351879)) (node (lf 47832447000599) (lf 495439944778072134) (lf 3187075) (lf 47832447000599)) (node (lf 10805780625) (lf 138553297895580) (lf 133053121708086) (lf 10805780625)) (node (lf 1499191) (lf 138554573168844) (lf 16912449622) (lf 1499191))) (node (node (lf 11476787339) (lf 811075) (lf 8255266875) (lf 11476787339)) (node (lf 7969822186296669536392) (lf 50033618214931) (lf 136349106503696) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 958565) (lf 13087801408) (lf 7046897705)) (node (lf 66524816023607) (lf 132507057856689) (lf 131956831289446) (lf 66524816023607))) (node (node (lf 1171595) (lf 109964519030918) (lf 1056831) (lf 1171595)) (node (lf 121506840682651) (lf 531473140380483654) (lf 136349643374616) (lf 121506840682651)) (node (lf 11409866894) (lf 66527500754985) (lf 1597530) (lf 11409866894)) (node (lf 4501284810151336230954) (lf 134156727763122) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 10403111059) (lf 1679437) (lf 8657969217) (lf 10403111059)) (node (lf 1237135) (lf 136354006106264) (lf 548899) (lf 1237135)) (node (lf 102816619585683) (lf 4501501008774590709802) (lf 737358) (lf 102816619585683)) (node (lf 68723839311917) (lf 8121147447) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1138823) (lf 139101174472891) (lf 7986798647) (lf 1138823)) (node (lf 14161436819) (lf 14832738507) (lf 3326245) (lf 14161436819)) (node (lf 53328528777241) (lf 1810525) (lf 105565330604086) (lf 53328528777241)) (node (lf 1515699) (lf 129207784521898) (lf 16241279054) (lf 1515699))) (node (node (lf 7305658333200028598407) (lf 4722659250934043246624) (lf 136905573990584) (lf 7305658333200028598407)) (node (lf 100615582834823) (lf 53331750412305) (lf 102264245534736) (lf 100615582834823)) (node (lf 106113677893777) (lf 576514084792041504) (lf 13087752250) (lf 106113677893777)) (node (lf 4353710854812276670486) (lf 7449960527) (lf 16241279066) (lf 4353710854812276670486))) (node (node (lf 7453250302387237781643) (lf 598083) (lf 4722929499901061201980) (lf 7453250302387237781643)) (node (lf 10537361555) (lf 5973385237) (lf 105563317338136) (lf 10537361555)) (node (lf 129205167022219) (lf 4353927053985891008550) (lf 126456722931776) (lf 129205167022219)) (node (lf 16711622839) (lf 132506990543024) (lf 133056611369066) (lf 16711622839))) (node (node (lf 114910844559497) (lf 15638012103) (lf 974911) (lf 114910844559497)) (node (lf 8117414157133615939732) (lf 66526426882133) (lf 13087506460) (lf 8117414157133615939732)) (node (lf 16174686353) (lf 132506789404873) (lf 15436636262) (lf 16174686353)) (node (lf 103916399583387) (lf 139104933028083) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1597579) (lf 12953559197) (lf 66528306077753) (lf 1597579)) (node (lf 117108257235091) (lf 15906513101) (lf 3293509) (lf 117108257235091)) (node (lf 35736342700049) (lf 68725987057749) (lf 12214517814) (lf 35736342700049)) (node (lf 1548473) (lf 68727060930605) (lf 786518) (lf 1548473))) (node (node (lf 109960827576454) (lf 106115490054320) (lf 8389615723) (lf 109960827576454)) (node (lf 1253401) (lf 132505178579089) (lf 9664380944) (lf 1253401)) (node (lf 1368103) (lf 106994141370980030466244642) (lf 12483035194) (lf 1368103)) (node (lf 101167352135846) (lf 62129856716849) (lf 15435874400) (lf 101167352135846))) (node (node (lf 112160656171146) (lf 1679561) (lf 139104597410012) (lf 112160656171146)) (node (lf 102814874558603) (lf 14295916693) (lf 10201251864) (lf 102814874558603)) (node (lf 11879669927) (lf 127008828350631) (lf 136352327729216) (lf 11879669927)) (node (lf 12953526425) (lf 4501537042520553046066) (lf 136355548954736) (lf 12953526425))) (node (node (lf 7674638247921714299016) (lf 14027399305) (lf 8658067569) (lf 7674638247921714299016)) (node (lf 10805797007) (lf 66526426882073) (lf 10469769244) (lf 10805797007)) (node (lf 63225878470707) (lf 136355080093896) (lf 16107724912) (lf 63225878470707)) (node (lf 103366643826842) (lf 16980582645) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11208302727) (lf 4362592315) (lf 4722911483303528562744) (lf 11208302727)) (node (lf 14295441557) (lf 15906480269) (lf 3211625) (lf 14295441557)) (node (lf 10805813401) (lf 139103053652125) (lf 126456051843126) (lf 10805813401)) (node (lf 2007229) (lf 139104396091597) (lf 16107044950) (lf 2007229))) (node (node (lf 11476770955) (lf 581699) (lf 8255332443) (lf 11476770955)) (node (lf 6789122479188201341064) (lf 1728595) (lf 128652524994576) (lf 6789122479188201341064)) (node (lf 15503515783) (lf 133056612294850) (lf 133053390143546) (lf 15503515783)) (node (lf 1515577) (lf 4722875450107657584688) (lf 16643981408) (lf 1515577))) (node (node (lf 9731956871) (lf 1630279) (lf 1056891) (lf 9731956871)) (node (lf 1286173) (lf 16443482325) (lf 128653061865496) (lf 1286173)) (node (lf 11812552870) (lf 127008761233574) (lf 704579) (lf 11812552870)) (node (lf 1116998273120780440) (lf 133605898215603) (lf 138555109113976) (lf 1116998273120780440))) (node (node (lf 10403094675) (lf 1663051) (lf 8658034785) (lf 10403094675)) (node (lf 1319055) (lf 136354006204616) (lf 133051376877596) (lf 1319055)) (node (lf 12550824083) (lf 4501501009324950700106) (lf 16912449603) (lf 12550824083)) (node (lf 35738222026781) (lf 8121147507) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 13355835527) (lf 35738222010417) (lf 136905641238713) (lf 13355835527)) (node (lf 10268893331) (lf 495439944778072078) (lf 3219847) (lf 10268893331)) (node (lf 12953329817) (lf 138553297830044) (lf 136351656640566) (lf 12953329817)) (node (lf 34638441930775) (lf 7584211051) (lf 786522) (lf 34638441930775))) (node (node (lf 13624270987) (lf 1630403) (lf 8255135803) (lf 13624270987)) (node (lf 7969822190145161576584) (lf 133604958691475) (lf 138548129792016) (lf 7969822190145161576584)) (node (lf 1400875) (lf 1892455) (lf 12885540928) (lf 1400875)) (node (lf 66524279136281) (lf 132507057660081) (lf 133056342933606) (lf 66524279136281))) (node (node (lf 1171591) (lf 1646665) (lf 1007735) (lf 1171591)) (node (lf 121506572230805) (lf 531473140380483606) (lf 138548666662936) (lf 121506572230805)) (node (lf 1450033) (lf 66528037642313) (lf 786499) (lf 1450033)) (node (lf 4501284810151336230938) (lf 133605831098546) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 12013723795) (lf 6241755211) (lf 8657838145) (lf 12013723795)) (node (lf 87971266216078) (lf 549489738181656650) (lf 704547) (lf 87971266216078)) (node (lf 133603213631667) (lf 130307900334251) (lf 786510) (lf 133603213631667)) (node (lf 68723839311901) (lf 7986896999) (lf 68723839311901) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x176615283a30539 0x176e1d083a30b01 0xd022eec26b04a9 0xd6c2db45df87f2) (w 0x177c2db45e18b5e 0xcc41a845e38b5e 0x179e21f846a8bcb 0x17a62de82ad0969)) (q (w 0x17ae10c81bd0341 0x17b612082450701 0xca22f7c3fd082d 0xe842f145f1822a) (w 0x5722f1c5af0bc2 0xa8c19445f38286 0x17de0bf81ec8beb 0x17e62d2830b09e9))) (q (q (w 0xab42fdc1110651 0x10ec21e852c8bfb 0x85c10c85048bff 0xfe41fd85928c03) (w 0xe7c1d285bc8c07 0x1704202859a8c0b 0x102428f46078c06 0xff4287460987f6)) (q (w 0xca2305c6090b36 0x104c1db460d85d2 0x4a209c2270652 0x7e4110460f8306) (w 0x184e00b80308c23 0xe1230ac35b0835 0xf0a30bc159007e 0x4d41a946198722)))) (q (q (q (w 0x152c283854706ca 0xf9c1ee461b8a9e 0x187e1c883808c3b 0x18862a882050a75) (w 0x1884109820d0a45 0x188e2ac80128c43 0x142c312c05d0025 0x18962bc86248c4f)) (q (w 0x14ea314c2170449 0x14ba315c52d0862 0x16e2316c52308fe 0x1574009462f88e6) (w 0x18ce2bc80128c63 0x4a31ac53d0025 0x149c00946378ac2 0x18ee06380c90c73))) (q (q (w 0x121c12584830921 0x18fe0b681de8c7b 0x19062ce83fb0bad 0x141a321c16f034d) (w 0x4a322c5410812 0x6f42cd46478a16 0x1482324c5410a1e 0x4d40da464b8812)) (q (w 0x143c174851e8c9b 0x6f42db464f8a26 0x16da328c5130a8a 0x6c2329c58f07f6) (w 0x80c2824655839a 0x1966101852a8caf 0x14e232dc42d088d 0x121a32ec52b07f6))))) (q (q (q (q (w 0x109a241c12d0906 0x81c0f7448787ce 0x7bc02081ec8cbf 0x198e10382308cc3) (w 0x18c2332c1410c6d 0x1432333c0d301a2 0xe12334c53f0432 0x864289466b8286)) (q (w 0xfdc2a6466d8a8a 0xff42a7466f8a9e 0xff42db46718a0e 0x10042a646738a26) (w 0x59411746758a82 0x19e619883828cef 0x174233dc33107bd 0xc0233ec5c306ca))) (q (q (w 0xf9c211467f8576 0x165c1b285928d03 0x11c423685b68d07 0x11d423d85b68d0b) (w 0x151423b854e8d0f 0x11fc23c85b68d13 0x11dc28f46898d12 0x6240d7468b8a26)) (q (w 0x14cc21f85a28d1b 0x4d434645ff8bfe 0x1a3e09a83548d1b 0x1682348c13502b9) (w 0x13ea349c5bf0576 0x11aa34ac1f903ee 0x7dc29b4697885a 0xaec2a6469989ee)))) (q (q (q (w 0x9141ab469b8a86 0xea42c9469d847e 0x1554009469f8af6 0x1a8e0a081588d43) (w 0xf1c1e2826d06dd 0xe941d085c48d4b 0x10141ff85988d4f 0x16cc23b85ce8d53)) (q (w 0x5f40d846878d0e 0x9ac13883c88d57 0x16e4186859e8d5b 0xa3c1ce46af89de) (w 0x1ace0b781de8d63 0x1ad601b803d00d5 0x1ade0c3818f03dd 0x105a240c49d0901))) (q (q (w 0x9cc017449d86b2 0x1aee05b80bb0d73 0xf4235ec38b0891 0x57c11246bf87c6) (w 0x1b0e09781a48d83 0x1372362c15f044d 0x1062363c1bb037a 0x10c1c346c9837e)) (q (w 0x9b415a40438082 0xe1a365c3c5078e 0x89a01fc03d007e 0xe441c146cd837a) (w 0x1b460fb82228d9f 0x114a369c16f0341 0xeda36ac3e103ea 0xe4422746d7855a)))))) (q (q (q (q (q (w 0x14f40de85748db3 0x1b760b783d28db7 0x114a36fc3890769 0x65c22746e187c2) (w 0x47c26746e388aa 0x1b960ce8649037e 0x892373c3670785 0xe241e146e983ea)) (q (w 0x1bb61f1858a8dd7 0x114a377c3590835 0xbbc20d46f1840e 0x1bd60df854e8de7) (w 0xed237bc09b034d 0x7ec27246f98716 0x1bf616882548df7 0xdea37fc36f0785))) (q (q (w 0xf8c1e647018712 0x108c0c984288e07 0x1c1e0f785228e0b 0x10a2384c16f07a1) (w 0xd6c1d9470b86b2 0x1c3e1b684228e1b 0x4a388c14502b9 0x63c11947138996)) (q (w 0x12042454715846a 0x6d2002c24b000a 0xd6c1db448182fe 0x1c5e1ac84248917) (w 0x4b238cc17f03e5 0xaa41da463d8c7a 0x1c76169844e8e37 0x13aa38fc3e7089d)))) (q (q (q (w 0x1542390c58d018a 0x972391c47108fe 0x94c18f472584ca 0xab4194431d863a) (w 0x1c9e16b83d8863f 0xc92394c1f70c51 0x5fc1ef472b85d6 0x1cbe0b981b08e5b)) (q (w 0x11aa398c3f708d5 0x10fc33f473388e2 0x9b413183548e6b 0x1ce623c82228e6f) (w 0x143a39dc2930735 0xdda39ec5110576 0x1cfe217839f0716 0x1d0600c82690061))) (q (q (w 0x123a1c3650791 0xf22002c2bd0572 0x89c20d815f06b2 0x9e41be42bd8382) (w 0x6340cb81ec8e8b 0x1d2615383288e8f 0x1d2e1ad82f10835 0x3fa3a6c09d05c1)) (q (w 0x14e029874f823a 0xc923a8c09b05c1 0x51c38c47538616 0x1d5e18483248eab) (w 0xb823acc2130461 0xc4c192475b84b2 0x1246248824a8ebb 0xd4a3afc43308d5))))) (q (q (q (q (w 0xd6c2ef4761804a 0x1d9608982228ec7 0xa8c193476783f2 0x1dae218846a8ed3) (w 0xd023b6c3090645 0x96414e476f8656 0x7ec06281de8ee3 0x1dd60e684268ee7)) (q (w 0x1b223bbc1b7082d 0x13c03846c985de 0x1dee0fc84488ef3 0x1df601280230365) (w 0xc8a3bfc25905b9 0x2040d84781854a 0xfa40ba83da8f07 0xd4c012825c8f0b))) (q (q (w 0xdc41a8478786a2 0x1e2e1b284228f13 0xc9a3c6c30905fd 0x5d41ee478f8612) (w 0x123c125479187d2 0xf640c683de891f 0x1e5615783c68f27 0xd023cbc2590bb1)) (q (w 0x314181479984b2 0x4fc0ee479b887e 0x1e7e08583248f3b 0x1e86065820503dd) (w 0x89a3d1c3650785 0x840d747a58376 0x72c21347a78362 0xcd612283348f53)))) (q (q (q (w 0x96a161c2430585 0x8fc12e425b847e 0x9ee120827a84bb 0x1c92160c2430581) (w 0xcec1b14725847e 0xf9619e83e486c7 0x1c42095c12b065d 0x11ec2fe432f80ba)) (q (w 0x184610b86108bfb 0xc7a372c6e50b35 0x8a4346431f88f6 0x1a3621887328453) (w 0xbfa388c21b034d 0x11fc19247ab8862 0x1611d80048f5b 0x1a5a1d8c47b0761))) (q (q (w 0x11dc3a5469788e6 0x1ebe175874c8e97 0x1d9a3d8c40908d5 0x11e42094767842e) (w 0x4b6242812c8827 0x92e24f848d0495 0x123a096c4990259 0x8f409544858926)) (q (w 0x914199412b8672 0x123612280128673 0x4a247c5670025 0x15bc00944938ae2) (w 0x127e27380128933 0x4a3d9c5750025 0x12ac00947b58ad6 0x184623986108957))))))) (q (q (q (q (q (q (w 0x1d5a2f5c3fd0bd5 0xfe43a547b788e2 0x1ee620487ae8e97 0x1eee17682e70909) (w 0x1dc61d282790ee1 0xf64161808707b5 0x1efe21d846a8f7b 0xf1a3e0c27905fd)) (q (w 0x98431e47c38526 0x1f1e0fc86288f8b 0xb7a3e4c2790609 0xb2c39347cb813a) (w 0xf6c16683de8e4f 0x1efe1d387be859b 0x88a3e6c3a708d5 0x32c0f747cf8382))) (q (q (w 0x7f60fe84828fa3 0x120e05580a90919 0xf1a3e9c0810585 0xadc1ee47d58d8a) (w 0x1f6600480d48faf 0x6043edc0a90361 0x10941a581ae8fbb 0xd9436083c88fbf)) (q (w 0x1eae13c87aa8fc3 0x1f8e2248389078d 0xbfc1e683750885 0x1f96062830086eb) (w 0x11aa3f3c01d0025 0x1b5420c47e98746 0xaec3bf46d58446 0xe9c13c829c8eff)))) (q (q (q (w 0xe3c1c6863c8fd7 0xe3e1b28786871b 0xbfa31ec19708a9 0xa1c1c047ed886e) (w 0x1fc608687ac8fdf 0x11ac17f82990645 0x4f609e83628fe7 0xd8e18a831704a9)) (q (w 0x1c723fac2b705fd 0xd64375471d85a2 0x1fde0c681ee8dd7 0xf123fcc2b70601) (w 0x6c23fdc3c704da 0xcc43c947fd838a 0x200619883808fff 0xf6a314c15f0c51))) (q (q (w 0x20160ba880387d6 0x9fe140827f0539 0x125c20a813d0831 0x99c1a9413d8496) (w 0xa94194424b86ae 0xa0610381f084cf 0x7c220ac1b70445 0x201e0f984978312)) (q (w 0x202613582710c31 0x1d2a405c2770bb1 0x5e41ed480d837e 0x33c0f8480f87d6) (w 0x18fe061863e819f 0x111a408c2590e99 0x5fc0d744118822 0x205613c829e9027))))) (q (q (q (q (w 0x1f8240bc313064d 0xa9419347e18ed2 0x206e0e5822e9033 0x6ca40ec397089d) (w 0x4e440fc1b5030e 0x6dc21241398156 0xd4413287869043 0xbd417982549047)) (q (w 0x209e0ea8234904b 0x1776168828d0bb9 0x1092414c36b0e09 0x114a415c3ef038e) (w 0x20be1f7882d8416 0x109a418c17d0369 0x5c40f74833838e 0x45419348358412))) (q (q (w 0xd261a48380906f 0x1c9241cc2a30791 0x30c07f483b8046 0x1dfe1ff877e907b) (w 0xec241fc3e91065 0x1f821d8c2a50716 0xe24228484183f2 0x21160bf81ee9087)) (q (w 0x211e1f4817907b9 0xb72424c39304a9 0xbac3e5484b8576 0xab40858326909b) (w 0x202438e82f6909f 0xf8c32d48518722 0x214e128831a8cb7 0x4c61ae81310685)))) (q (q (q (w 0xf921aec20703d9 0x1bf21f2c4850936 0xb141f24485850e 0xb2417c42c58886) (w 0x202438e825487cb 0x94c17b449b8722 0x9c417b471d849e 0x215608d82329013)) (q (w 0x7ca42bc0a50361 0x95c17048598306 0x21760b683d290b7 0xb7a42fc3e107a1) (w 0x181c23548618576 0x2196200884a90c7 0x109a433c44b0845 0xfbc229486987de))) (q (q (w 0x21b61f7845090d7 0x1cd2437c30b0605 0xfac2294735818a 0x21ce15d87ec90e3) (w 0x21d612a82930785 0xe5c227841d0785 0x21e60cb842490ef 0xc9243dc27106e1)) (q (w 0xd641db487d88ba 0x2206198878890ff 0x220e01080810025 0x50c0ad81370665) (w 0x148410684e08667 0x1432442c3090616 0x7c2443c519074e 0x31c32348898282)))))) (q (q (q (q (q (w 0x22361ee851c9117 0x147a447c3130f59 0x42c27048918382 0x225618583269127) (w 0x144a44bc14303e5 0xbc43db48998652 0x227618485109137 0xd7e1af83610719)) (q (w 0x222a1b0c39f0df1 0xbac194438d8192 0x222e0a381f28df3 0x7ca35ec42f0d79) (w 0xa9c252489f8312 0xb9435681670646 0xe8c28d851308b6 0x129408987489143))) (q (q (w 0x1ab40b281670a0e 0x142c41284c30a26 0x146c127845b05ca 0xc3c09e48a38746) (w 0xea4232845b0622 0x145428485130746 0xf8c450825f05ca 0x186429088a30a3e)) (q (w 0x147413583a30a36 0x145c1d385190bca 0x4f613882650752 0x143212fc2c307b9) (w 0xc2c180413d827a 0x1cf43f9850c861f 0x1184234845b0612 0x1474172851308ca)))) (q (q (q (w 0x1fbc36c43118a22 0x21441b2841d066a 0x148430c83910936 0xc46443850b0622) (w 0xf6220ec3a90a19 0x145a24dc2d30592 0x53c33c441d883a 0x126c12a8393078e)) (q (w 0xc4420e833106ae 0xc46443813d0a16 0xc4428d83a30a19 0x145602c815a8623) (w 0xf123f9c45b0ed9 0xbda450c355029e 0xa141c288a106ca 0xc4409e8253051e))) (q (q (w 0xe8c28d83a90a2e 0x116c44e83229143 0x1b6428985210546 0x146c18885dd05ca) (w 0x228412a82d30746 0x562188c50b027a 0x50c0f8489d82ce 0xc46188850c9143)) (q (w 0xf061a583c102b5 0xb0a188c311110d 0x62422948a38592 0x229e0a4815c914b) (w 0x56a454c21508a5 0xa9c2f848ab82ce 0x59c28384a50be3 0xb941e488ad82ca))))) (q (q (q (q (w 0x14341d1851b08b6 0x56c1a78786915f 0x22bc15a816700b6 0x145c188813d0a16) (w 0x14341d1851b0752 0x56c00f8724827b 0xb9409e88ad069a 0xea428b831108b6)) (q (w 0x4f628683a30a36 0xe8c28d8393078d 0x116c45683a70a32 0xf12457c3a30a36) (w 0x22bc14288ad0692 0x146c09e83930622 0x14641d485170746 0xb9422d850d074e))) (q (q (w 0xb243e9413d8a26 0xd260bc81ec8623 0x116e06980d10c8d 0xe1c1c1828904f5) (w 0xbec12882fc915b 0xbf60e7823085f7 0x60c0f748af841e 0x22ce10782309163)) (q (w 0xf6a3a0c74100d9 0x8d245ac17907d2 0x20c0f648b78242 0xa9c28948b983e2) (w 0x100443048bb894a 0x146c15484a490c3 0xc0e13c8302917b 0x1c1245fc32b06f9)))) (q (q (q (w 0x5841db48c186da 0x1b7e36f83849187 0xeda361c6c306ad 0x6ec11148c58bc2) (w 0x232603f8012918f 0x229a465c32d068d 0x201a466c15d0082 0x4d40d948cf8282)) (q (w 0x4a60b2812891a3 0x1ca2469c11309a1 0x7cc29448d58212 0xd5246bc16d02de) (w 0xab425748d984e2 0x2376324822691b7 0x114c22882930635 0x10a41ac83b291bf))) (q (q (w 0x238e0c6845091c3 0x7e00e801f06ad 0x239605580a90c45 0x239e003800d0159) (w 0x2322394c72909d5 0x23a60d981af0156 0x2122475c3dd0b69 0x7a40da48498d5a)) (q (w 0xcb41e748ed82ba 0xf0e1b583c291df 0x23c624d83e70f79 0x23c4479c187084d) (w 0xe1a478c3e707b6 0x230a144c3830512 0x230e1d1847d0552 0x23d62c587b70af9)))))))) (q (q (q (q (q (q (q (w 0xeda150c2590541 0x1edc2a148f78552 0x23ee23d826691f3 0x1ef2426c4091099) (w 0x10242c648fd8936 0x23cc1ed48ff8a22 0xe1a47ec8fd11e7 0x118c437480b9016)) (q (w 0x12ec0b1854c90df 0x14b410d85109203 0x50402e81589207 0x241e22e8326920b) (w 0x5640ab803b0fcd 0x242607d81588fcf 0x7c2437c27910dd 0x22e43f3490b81a6))) (q (q (w 0xf42487c1f1121b 0xaa41b049118576 0xf6a48ac45d1227 0x17c31a49178326) (w 0x246e147839a9233 0xf6a48ec3c50792 0x9e42a1491f83ca 0x1514437853e9243)) (q (w 0x17402f80129247 0x246602e8918924b 0x249e2a082e90a89 0x245a494c2a7064d) (w 0x1dfc2a6492b830e 0xd1a496c53f0a86 0x24be234846704b2 0x18d2491c92309c9)))) (q (q (q (w 0x1c1a498c0d101a6 0x141c10d8187031e 0x86c49885228e0f 0x24ce09a8507026e) (w 0x24d623482a71029 0xd5c0da8181066d 0x14f410d85071232 0x24e6125825c926f)) (q (w 0x150249dc33106ad 0xd4a49ec54704b2 0x714283493f8662 0x73c0a185230436) (w 0x250e12c853e9283 0x63c0f649458a82 0x86c2918947830e 0x7144a081cf0a0e))) (q (q (w 0x252612b83569283 0x19fa4a5c3df0a99 0x24d4334494d88c6 0x3c40f7494f80a2) (w 0xb0a4a8c187031e 0x25561ee89538596 0x1c1c06180cb1245 0x148c4a085490a86)) (q (w 0x73c0e285070436 0x14bc17485f08e0f 0x17c610b845d0a56 0x1412491c30b1251) (w 0x1c1c10b82190d6e 0x251c2824941838a 0x255e3838219042e 0x255c0a183030a31))))) (q (q (q (q (w 0x118c336850d0616 0x138428880c3039e 0x250410b85050196 0x16124abc7070432) (w 0x13ea4acc2a7055a 0x14b24adc3090616 0x14cc29484e310de 0x257e06180d312bb)) (q (w 0x257606180d112b9 0x127c31c886f0ccd 0x257c4ae87b50d42 0xc2c4a6495d8186) (w 0x257e0e28956929b 0xc3a4b0c74b0a95 0x258e15b854508c6 0x259627c82f10981))) (q (q (w 0x259e2d482f109a1 0x6d24b4c45d0e91 0x25b6099896b830e 0x1804291821b0a0d) (w 0x14bc18584e292df 0x25ce17885fc92e3 0x4ea4bac3910789 0x25de0ac815700be)) (q (w 0x12aa4bcc1e70465 0x25ee02f805b00ba 0x1d4a4bec15503e5 0xa9c483497f88ba) (w 0x152410c8518920f 0x13043a584f89303 0x16a24c1c4ef09e2 0x16842d281d10e96)))) (q (q (q (w 0x26160db84d10b3e 0x16140e8874b0b11 0x6dc266857f0b02 0x21bc4b28328930f) (w 0x14824b2c45d054e 0x86431349898612 0x16aa4c5c05f1232 0x26364ad84ed0626)) (q (w 0x162427c886f0b91 0x1bb63768586931f 0x2646233845d0831 0x145a4c9c3e708a1) (w 0xa440274995865a 0xeda148c06b00e6 0x8c24cbc46908ba 0x266e0e789998406))) (q (q (w 0x12a24cec16509b2 0x26742a581670f3e 0x1e0429f499d88ba 0x1e04266499f88ba) (w 0x11744ce899f1336 0x13044cd84e4933b 0x1dfc4a5499d933a 0x151c38380bf1146)) (q (w 0x150c29f84c70a82 0x3fc0f481e70466 0xccc00b8021026e 0x2c004815902b6) (w 0x2662199c99d00be 0x2634199494b83a2 0xba426743338432 0x8d24cec99b09ba)))))) (q (q (q (q (q (w 0x252c4ce499f83a2 0x153c0cc8426933b 0x28c38380bb124e 0xccc172899d098e) (w 0x266c26943338432 0xcce10c83330a8a 0x50c4cec2930731 0x251c4d0c45308a2)) (q (w 0x21bc26b49a38326 0x134426084d3099a 0xc0a4d2c23112be 0x150c29f85490616) (w 0x2694231854509ca 0x2696061814303ce 0x269e118818703d9 0x82c0f649a9840e))) (q (q (w 0x1c1c05b818b1357 0x57400b89a9098e 0xccc02f80f9134a 0x61c0f747078432) (w 0x131c10389a58462 0xccc38380ff0146 0x8c2199c05f0432 0x65405b46578cae)) (q (w 0x255c0f3815d002e 0x1c1e02f80a301fe 0x53c05b818b03d9 0x26040a1815d002e) (w 0x3fc061895710de 0x144c27085110a1a 0x26b6383805f0146 0x228c0cc877f1119)))) (q (q (q (w 0x2fc05b851705ca 0x56c0f48017026e 0x195c38389ad121a 0x3fc28685110a1e) (w 0xccc26180a312ae 0x2c00481d900be 0x144c4a785108667 0x250432b805b094a)) (q (w 0x191a383c1d908b6 0x3fc04f81590282 0x1e435d488d88b6 0x26040a1807983e6) (w 0x16c3138707013e 0x116c4a08657111a 0x227c45c465783b2 0x189e22d81510c4e))) (q (q (w 0x3fc04f88cf0c8d 0x116c26186570c4e 0x34c46746278666 0x195c4cc86348caf) (w 0x34404f80fe8e0f 0x1c1e4ab8707111b 0x1ed448a86630c49 0x5940a88499115a)) (q (w 0x1234350823502be 0x1744ab898b12f6 0x1e60a880788c4b 0x14fc254810b1245) (w 0x8d427285450a86 0x1894068809f00f2 0x11744ab870700b6 0x80c0bb81ea80f3))))) (q (q (q (q (w 0x24d426941eb82a2 0x7cc0a184d709a2 0x128406884cd00a2 0x7ac11a818700b6) (w 0x131c02e871301a2 0xccc313821900f2 0x1fc10181ee83d7 0x1c4a312c0d101fe)) (q (w 0x189c10c80790cae 0x131c0f586250666 0xccc313821900f2 0x7ae10289a480f3) (w 0x86426383338196 0x1dc2313c0790986 0x22c35d4663854e 0x1e43138957013e))) (q (q (w 0x262a383c05b00be 0x189c4ab87071332 0x39c14a804c8e0f 0x86429e490d81c6) (w 0x28c32380131332 0x32c44680ff0cae 0x1e431389570e0e 0x5e4430854c80f3)) (q (w 0x150c175820903de 0x21f2313c0cb0a82 0x7bc0c580e7060e 0x1e417580cb0412) (w 0x189c10c81130a1e 0x262c07f866d0136 0x7c2313c0cb00f2 0x189a383c23302a2)))) (q (q (q (w 0x22b20f5c0cb03d6 0x80c4d246278286 0x151c10c85169247 0x255e175887c9283) (w 0x255c287498b8a82 0x255e336898b0432 0x262e270821909c9 0x150c4abc30b12ad)) (q (w 0x255c28849998cda 0x262c08389990432 0x1e449189578cda 0xbac3a9492383d6) (w 0x255c03c4999820e 0x80c4d349a583d6 0xe1e0a18386934f 0x16c44d6c143134d))) (q (q (w 0x26c64d684f2935f 0x168a4d9c9ad0b29 0x26c44d98999135a 0xf843eb4999935e) (w 0x1e422e89988faf 0x16e24ccc9a503d6 0x15fc2d984b31226 0x11442d5491388ba)) (q (w 0xaa41da83890716 0x26b625885a50afa 0x1c6e234845d0e35 0x16ca4c7c2f1131d) (w 0x26be27a858510de 0x15fc22883890e35 0x21bc4c3471b9226 0x6dc0b280af1306))))))) (q (q (q (q (q (q (w 0x261605789849307 0x26144898983135d 0x9d41cc835508a2 0x2bc0138033049e) (w 0x5940b1815f06e6 0x14343a6857a8067 0x119c0888965131e 0x1d32489c373015e)) (q (w 0x12f4257896585de 0x244e2338913094a 0x244c2d9871b0965 0x53c0198257135a) (w 0x7440c980f9134e 0x11a422e82030462 0x248c06181eb00f2 0x58c0af805f1332))) (q (q (w 0x1f9a019c9a502ca 0x2694491803312f2 0x21bc2aa40338016 0x266406180130ac2) (w 0xcc31881eb093e 0x150a019c92301a6 0xca0f5c5110432 0x189603c89570c4a)) (q (w 0x1c6e2a882190a41 0x244e25282190951 0x1fc0f782090c49 0x189601980d101fe) (w 0x1c6a491c3dd0a99 0xa9c0f5845d0f1e 0x16c48981110cd2 0x83444a898a92af)))) (q (q (q (w 0x7ac22e814303e2 0x22544a78980912b 0x7ac153811112ae 0x1e433489130cda) (w 0x189402d803301a2 0x19a6068870680f3 0x19a2357c98d0d5d 0x1e431280330406)) (q (w 0x22c404283dc8067 0x11444ce845280f3 0x80c4d182308c4b 0x7c09b815a8cd3) (w 0x9b41dd82b28e0f 0x840ad43bb851e 0x253e46488958036 0xc6a4abc1b3035e))) (q (q (w 0xb5e16b8363051a 0x109c4bcc27106d9 0xad24c2c4251307 0xf40a442b584a6) (w 0xb405c498782b6 0x2666103822e931f 0x18f61c8863d0db1 0xb5e22882d708a9)) (q (w 0x1f924cec3650789 0x82c22847e5887e 0x11fc3b249a387de 0x26961c884508ecb) (w 0x1e924d3c2bb07a5 0xac412a47a588fe 0x26be1838454935b 0x1a142dc84770bad))))) (q (q (q (q (w 0x1c8c31785448d0b 0x1c8e08987a48c5f 0x13123d2c95f0175 0x143a4d8c53905de) (w 0x130c10d851305d6 0x72c21449b38436 0x109c0cb8230936b 0x134a4dcc1cb136f)) (q (w 0x16da4ddc2e905de 0x26f64dd84dd05d6 0x26fe2c782f1099d 0x26e44e0c9bd0b36) (w 0x15124e1c9b305ca 0x271e2a089c585d6 0x270e10b89c3098e 0x15124e4c2590689))) (q (q (w 0x131c2a082eb042e 0x72c4e049cb842e 0x273e18587e4939b 0x15ea4e8c4f90b6e) (w 0x6ba4e9c4cd05d6 0xbac26b49d5831a 0xbac2da49d78b62 0x6340d849d989b6)) (q (w 0x1ea44eec0f513b7 0x26cc17289cd1382 0x55a4d9c9cb1386 0x249c2a7403d807a) (w 0x4cc01782750852 0x270e05282e50366 0x4744e1818b0179 0x270e05281b105ca)))) (q (q (q (w 0x6c44e1818b0f49 0x257c172896f014a 0x272e0c581b09387 0x47c17280a50f4a) (w 0x109c32747a592be 0x8c417287a5032e 0x7644e1895f023e 0x1e964d9821b042e)) (q (w 0x56a30bc1450c2d 0xa5c026403d807a 0x39c0758455006a 0x109416988489367) (w 0x1aaa424c429123a 0x5dc0f746ab8152 0x22224efc0d11387 0x53c0f849e181a6))) (q (q (w 0x189c4ae49e3845e 0x18dc24689e30196 0x76410189df13c2 0xb9421489c092bb) (w 0x3fc115890493c7 0x25724f0c0d313c2 0x212c2b849e592a2 0x1a8412c824307be)) (q (w 0x123c009848d0c46 0x6a44e6866701a2 0x279401980ff026a 0x119c4f0895d12be) (w 0x257c4e580ba8353 0xb9417584cb12bb 0x90c39685711096 0x123431186a104b2)))))) (q (q (q (q (q (w 0x34424780130c6e 0x3fc09a80d30cce 0x6c24e5c4670066 0x14f410c864702e2) (w 0x96446549cd8022 0x27960bb801293c3 0x82404486af0fe9 0x14fc13c820b032a)) (q (w 0x26040f781eb08c6 0x279e35581f30286 0x118c0ca87f50111 0x864442850d04f2) (w 0x7bc0f5866d13ce 0x1aac0f981431302 0x6a44e6801313ca 0x3c446789cb01e2))) (q (q (w 0x118c3e447f59396 0x2214313856a910b 0x116c39685710576 0x188c10c82430aaa) (w 0x3444988013091a 0x116e06180d30cce 0x6a422d86b70fe9 0x7c40a088c88353)) (q (w 0x8642a047f583de 0x50c3a348c98a1e 0xe601c804e919f 0x3024c0c60b08d5) (w 0xfcc12a49cb8126 0x7dc0868224939b 0x20940e989ca93cb 0x27c051864693cf)))) (q (q (q (w 0x93c12982f893d3 0xcde122833693d7 0x22ba441c2431105 0x26ec4df4125824a) (w 0x12161208484915f 0x1f1a4dfc0a513d1 0x11bc1b049e988e6 0x196e236865a86c3)) (q (w 0x1dca35ec46f0d79 0xff409847738862 0x206623d88188263 0x1d9a47bc3a311ed) (w 0x434447476788e2 0x1b2620486c8911f 0x1fa2398c46d0e61 0x11cc22349ed88f6))) (q (q (w 0x1f3e23b87ce93df 0xd7a4f8c43b06f9 0x85c3af433b8676 0x1d7e23b832886bf) (w 0x1f52391c2190e45 0x11e415e47d588f2 0x1b0e1fe86c2857b 0x9ea420c2171081)) (q (w 0x1161c08383008a 0xec203cc18300f1 0x10b439843b1874e 0x27ce1d387448e63) (w 0x1f1a40bc471102d 0x44c3e747c788fe 0xd7e239835e8f9f 0x1f82420c47f1081))))) (q (q (q (q (w 0x11ec3c047e188fe 0x207e099881e8f03 0x1d8a4fac1ff13dd 0x40444c47638742) (w 0x226610d87a508ba 0x2622421c8430769 0x58c11985110426 0x44408384a509c2)) (q (w 0x129410788929313 0x257c11a823102c6 0xc8c19489890986 0x1e9422e88990a26) (w 0x224e10d81d912de 0x1794198876104b9 0xc2c062867e8bcb 0x1f6600387d88ec3))) (q (q (w 0x22660b181651179 0x226438a81211175 0x224c10d81d912de 0x941a6813a9127) (w 0x86c449850c804b 0xd3622e875c8437 0x224e0e18211045d 0x22662c582a7097d)) (q (w 0x22ee25182a709d1 0x22f63d28899069a 0x94c1b782f90f51 0x18da3d4c39b049e) (w 0x6243d481450fb6 0x4cc0e1822f032e 0x86c0ad8159026a 0xf1c44988bd01ee)))) (q (q (q (w 0x47c090811b0792 0x1c5408082a30436 0x1f6e4c381568f53 0xe6a45ec1c3045d) (w 0x4431a4987849e 0x4743094989801e 0xdc037807104ea 0x12a402d81590292)) (q (w 0x1f6c29f8545054e 0x1ea415182170792 0xa9c2a249f783b2 0x1bc08c804e93f3) (w 0x5141b7827500e6 0x16c0ad8159026a 0x14fc1c982a70952 0x86c10b83c70a8a))) (q (q (w 0x1be4fb87a90546 0x18d24fdc0a90e5d 0x56c0ac8133028a 0x71c4fd49fd9232) (w 0x27dc4fe883900de 0x1be10d82170f52 0x23a23d4c8650a85 0x2a4006801112d6)) (q (w 0xc8a4fec21b13ef 0x107c35249ff88ba 0x15441c886d912ea 0x150c4ff83070612) (w 0x4d403787a50a8a 0x9ea20fc2170436 0x107c3974975850a 0x107e10d80a913fa))))))))) (q (q (q (q (q (q (q (q (w 0x7644fec14902b1 0x151a500c41f001a 0x14403784690542 0x280e10b8a010a7e) (w 0x9740c083370495 0x280c09a8937036a 0x2a400482171402 0x85c2a0841f0436)) (q (w 0x4041948544883f 0x85c3d2845d01fe 0x1e9423382590ea2 0x150409a854700de) (w 0x56c09986350082 0x107c48c821b02b2 0x1be10b853f042e 0x8d220fc46705c1))) (q (q (w 0x56c03781ab01ea 0x6240d849378436 0x24dc0e1822f1403 0xca249bc06f0436) (w 0x2802501c45d0f4a 0x70c38a822f01e6 0x1be03789370436 0x24de2c582590b85)) (q (w 0xdba502c0f30365 0xa842a0436f930e 0xc2c3c042a18a8e 0x85427247818f4a) (w 0x1514037854b0f02 0x1e0610b85430a7e 0x150c152845d0ed9 0x151429f82170f4a)))) (q (q (q (w 0x85c2a587810aa2 0x4d44c2476d80de 0x1e04502815a8f03 0x65c3b681cb046a) (w 0x1e023b6c21b00de 0x1f7448c815b07d2 0x281604283de930f 0x60605481810369)) (q (w 0x71c4c34a079232 0x86c3b6881b00de 0x4d4150476d842e 0x2a40288469036a) (w 0x12a4154821b1232 0x5cc10b853f00b6 0x86c48c806f0a96 0x1ea42a042a1842e))) (q (q (w 0x56c09a8547128a 0x85c3d2854d0542 0x2802150c76d0436 0x8d440d821b01ea) (w 0x72e150821b0396 0x1502150c7810365 0x18d23b6c09b0eb6 0x56c0ac81330082)) (q (w 0x151a3d4c0831232 0x6c449981b70c2a 0x1e94233845d036a 0x1bc2a587a90a9e) (w 0x185610b821b0396 0x1f9a3d4c10709c9 0x262431a881b8082 0x86c30a80ab0152))))) (q (q (q (q (w 0x250c20f4615842e 0x24640ad81350a8e 0x1e9404d80a90a82 0x1512499c2170436) (w 0x117407f810104ce 0x14fc037854b0f4a 0x99e10b86151266 0x4d42a3835b1391)) (q (w 0x85c2348467025e 0x4444b446158436 0x18544ab895f098e 0x86c3d285410a8a) (w 0x4402e81cb0a9e 0x99c02d84a91232 0x1bc10b854b0a7e 0xd4c125837084cf))) (q (q (w 0x24ce05480128c2b 0x86a4a1c175035d 0x8b24a2c2670386 0x6cc0d7818901e6) (w 0x56c133821b128a 0x1d6e233875a81e7 0x25162e1835b0bad 0x3fa4abc23504cd)) (q (w 0x261e02e81590082 0x99c10d81c312ad 0x12cc154857e92af 0x255c13381211413) (w 0xa9415684ac9417 0x255c13381211416 0x16cc4ac84b89417 0x99c090806f1416)))) (q (q (q (w 0xc2c4ff426792ae 0xca42d94a0b8f4a 0x40422e87a500de 0x163a037c26712ae) (w 0x17842d7857f1392 0x1174194846908ce 0x4d409781cb0f4a 0x255c080821b01e6)) (q (w 0x167a037c06f04ce 0x1c9c3de40f38efe 0x99e18686bc8397 0xd822f0c11b0eb1) (w 0x46c459472782be 0x255e1b284248eb3 0x265e037815f132d 0x283647481330025))) (q (q (w 0x25b610d80ab12d9 0x283e05480ab0025 0x12b2508c2170a7d 0xab41528a1102c6) (w 0x28565048a1380de 0x85c50a81630a89 0xc12509ca1300de 0x285e2318a158576)) (q (w 0x109250cc173035d 0x1e040d749db93b6 0x231250dc17507d2 0x1bc0af846908ba) (w 0x284c50148c59426 0xe0c144839c9407 0x265e5098996943b 0x151a50fc31f0b5d)))))) (q (q (q (q (q (w 0x24e41ab4a218386 0x288e50987709273 0x85c0e181c70a9d 0x2ac4c44a258436) (w 0x53c0a281b311d2 0x202c50d8334944f 0x152451382590756 0x1bc19f85411446)) (q (w 0x28442a282170436 0x24e2405c2170a86 0x11a42318279117e 0x85c2a4821b026a) (w 0xcbc348853f027e 0x234447480ab00ba 0x202c2a381350d3a 0x153c10d82170a86))) (q (q (w 0x12d2405ca25042e 0xbe245fc7a5143e 0x2944da842505a6 0x167c430858e936b) (w 0x26d2511c5b5143f 0x57c234845d10fe 0x202c512806f1426 0x404501487f8436)) (q (w 0x286c04d87a51446 0x26d6512821b0756 0x26e4118827110f1 0x289410d887f136a) (w 0x17f42db487f9016 0x29443f84bd09ba 0x202c0b1821b0f4a 0xaec2cd45fd80de)))) (q (q (q (w 0x174c2d4811b13a2 0x17f40d8880b02ea 0x6241188a250436 0x86c2fe81b11016) (w 0x6343c0480b944a 0x17f40d981b11016 0x17f61d5821b144a 0xca42fe840b1189)) (q (w 0x6c40c482310202 0x1e9422e81c311a2 0x151a3c0ca130436 0x11a422e88d10916) (w 0x1bc0af821b042e 0x202e2fe87811426 0xd6c0da81350a8d 0x1e044058997030e))) (q (q (w 0x1e062fe821b042e 0xd6c2a3885b0d1d 0x1e94233899706b2 0x1e042a085fd0136) (w 0x8c2405c2170436 0x168243fc21101ea 0x140c2b2833b0572 0x21fc4a242b986b6)) (q (w 0xed416f840b0572 0x11a4233845d076e 0x17f4509815f0f4a 0x1bc09a880b0136) (w 0x6ae3c0821b0356 0x4d40d5848b0b25 0x284c0af846908ba 0x6ae037821b0bfa))))) (q (q (q (q (w 0xae62cc83e30b39 0x58c1188101117d 0x28840d7880b0312 0x86c0d5821700de) (w 0xcee2fe899706b6 0xcbc0e18943066d 0x6ac19d8615091a 0x1e0405480ab1016)) (q (w 0x86c1d585fd0816 0xcee19b89388357 0xcbc0e181af02ea 0x23a2245c135000e) (w 0x4d434e848b0386 0x6d44b689328917 0x140e10d88e9030e 0x15043d2846710b5))) (q (q (w 0x1bbc34745fd842e 0x1e94233845d0bfa 0x26c0e3854f036e 0x122c09a8187036a) (w 0x5d40d7821b042e 0x1c1978939066e 0x86c09a869d0a06 0x9643d2841e8917)) (q (w 0x1d242a2441f8a82 0x117407f853f0202 0x152c0b384a90f4a 0x17f610b806f0356) (w 0x151c2fe809b083d 0x85c29f82170916 0x1e94233884a883f 0x1f740c983dc8bfb)))) (q (q (q (w 0x150c12c85fd0a9a 0x4c0b980850a82 0x262424585470436 0x5ce508841f042e) (w 0x86c0ba896307b9 0x5d40d88193042e 0x1d2610b84e50436 0x15342a082590bf9)) (q (w 0x5cc06485430e92 0x30c10b848b0a8e 0x28443b68a11083e 0x122c2a387a508ce) (w 0x54c4fb4173842e 0x1bc10d81731232 0x4cc2814173842e 0x86c0b980070016))) (q (q (w 0x13d41538a0a82e7 0x70c3ac85a50b66 0x16140b184b90436 0x6ac037817302ca) (w 0x22416480bc80df 0xbc44c8408f811e 0x6ae13c837a82e7 0x7ba10bc2750061)) (q (w 0xba443e407d80fa 0x107e1bf83c48437 0x245a245c6ef0791 0xcb41e9450382fe) (w 0x17441f185cc8bfb 0x1db60a7822e8e93 0x109a096c12d0911 0x50c48744898e8e))))))) (q (q (q (q (q (q (w 0x1e9618486bc8f03 0x213a405c3131031 0x1640ae484b88ba 0x216e0938232909f) (w 0x6c243fc1f50d79 0x22fe0bf88130042 0x2316233845d0ddd 0x109a499c2590ec5)) (q (w 0x10a21f6c3ed05a2 0xd32135c26d04d6 0xdbc48e426d820e 0x250e09a81ae86df) (w 0x1f5e18087d7088d 0x7ba223c431088d 0xcc26249458416 0xf8c4fa496380de))) (q (q (w 0x2a4055871292db 0x26461d184cc9313 0x7824cbc18f0361 0x84433b41e180de) (w 0x26e63bf8530936b 0x167a4fac3e70849 0x1aca4fbc57f04f2 0x7444da46b38872)) (q (w 0x280e09d803c936b 0x282e0b784030345 0x1282508c47708d5 0x1b4a509c10b020e) (w 0x27f2510c06f0806 0x8c2512c007003a 0x4841194a278422 0x28ae03781de9453)))) (q (q (q (w 0x1a22516c2970739 0xfd2517c62f07de 0x12c18c43f585a6 0x1c22518c0e701c6) (w 0x10242cc47098576 0x58c1194a338806 0x9141218792946b 0x1bc0198528946f)) (q (w 0x28ee02d889c9473 0x10ec29c81430b91 0x27942754a3d887e 0x290635e8596947f) (w 0x88a521c3090b19 0x4d430a4a458c92 0x29261988592948f 0x1662525c4071466))) (q (q (w 0x166c30383f70662 0x293e0a28158949b 0x1543514a51807e 0x7e00f89388d47) (w 0x81435e831309d5 0x10441924a5383ea 0x257c42b44118446 0x2956099862290af)) (q (w 0x88a52bc06f1489 0x7e42398a5980de 0x2976037846a94b7 0x11cc1114a5f8866) (w 0x163c18489ee94c3 0xcc41ed858d07c2 0x15040fc84330d3e 0xc243f0859694c7))))) (q (q (q (q (w 0x15ec2c6858f0746 0x11cc0378a590c92 0x28ea532c54103f2 0x4542cb84af0f3a) (w 0x1bc2bd858f0746 0x16640b781f90866 0x1654531869f14ca 0x15ea531c5410a1e)) (q (w 0x298e5318a65874e 0x101c2c6868d0b1d 0x298c287806f0b26 0x31c07f4a678a56) (w 0xb341614a69813e 0x22742cb4a6b87be 0x9e41be873f027e 0x29ac19583310b2a))) (q (q (w 0x12bc275805b14d2 0x45408684cf0e7f 0x1bc53081010226 0x163c2bd81f90866) (w 0x20642cb4a618b1a 0xc240fc806f0fc2 0x454086873e94db 0x6ec2678a6d0202)) (q (w 0x15ec2c78a610c92 0x10cc2878a670b1a 0x1cfe2958a630a82 0x143c519835f0a81) (w 0x30c5154a618a56 0x29be1af852a94cf 0x14ac531873f14c1 0x29861d1857a8e7f)))) (q (q (q (w 0x1a7c3f08a638b2e 0x7e4037858d0612 0x1fe63fc83de8fc3 0x297a520c1651481) (w 0x1ccc2c74a5f88de 0x1bc3ce815894e3 0x29ce09f81e08f3b 0x29042ca8a4b07b5)) (q (w 0x11bc2c7831308d6 0x143c03781650b2e 0x7ec2cb8a610866 0x594295812509d6) (w 0x47c0e78231032e 0x27043af4a418e7e 0xf9253ac58f0b36 0x109c21283dd04e2))) (q (q (w 0xab453a83e903a2 0x165c0b184af0b1e 0xf96520873f02ca 0x29061f481d1084d) (w 0x29de39f816514c5 0x165a53cc7211455 0x28cc39f816514be 0x29dc295850f07ca)) (q (w 0x297e186858c87cb 0xcc42c687210ff1 0x15ec34f83a70b2a 0x46c2c784eb0626) (w 0x1cfc29584330e2a 0x7ec07b879c8ff3 0x5bc219811b09d6 0x14ac3fc85990e2a)))))) (q (q (q (q (q (w 0x1fe61f2873f0a1e 0x10cc2c687210fad 0x13ac0fd831308e2 0x29de08d87d78b1e) (w 0x29d62c782a714e9 0x29dc3eb820f0465 0xf9639f83e50a56 0x14ac219806f14e1)) (q (w 0x143c3fc83e51466 0x13ac085858e87cb 0x58c25783e5024a 0x4442c747d78e7e) (w 0x12bc1f287d7099e 0x40438a873f02c6 0x99a1f2c73f07ca 0x1f84522426783f6))) (q (q (w 0x15040fc847300de 0x1f5e46384ce8e7f 0x1e7239fc73f0b1d 0x454257805b02ce) (w 0x15040fc816d0866 0xf9439f8a610b2e 0x15ea39fc58f0a56 0x101c2c9858d14da)) (q (w 0x1504287835f0c16 0x1e7639f852b0b1e 0x1e4c1d88a4b0b29 0x109445183590d06) (w 0xd7c3058407084e 0x29a40c3818d0af6 0x13ac26784af00b6 0x14ac0868113022a)))) (q (q (q (w 0x1cfc2a083e50a1e 0xec62c7879d0202 0x143c1d88a3314dd 0x216a1d8c73f0a82) (w 0x61c118473f82c6 0x1f8653a84ae8f3b 0xf9408d820f0f39 0x10cc53c43b18762)) (q (w 0x13ac0fd83e502da 0x61c33b43e58a56 0xec41f247f98312 0x9d413783c88763) (w 0x216e21f858c87cb 0x2ec05b80170d71 0x89235cc18f032a 0x231e037858f08fe))) (q (q (w 0x21c22f3c06f0bcd 0x29242ca4a45842a 0x295a524c39f0742 0x11fc4f24a4b83ee) (w 0x10e45198a5c93cb 0xe942c94a578b32 0x2996532859494db 0x295c2874a6f8722)) (q (w 0xe8c537859694af 0xf9c4544a6f88aa 0xec4522859c9153 0x14ac287816f0b32) (w 0x1674454860a94e3 0x22c07348a98762 0x17c02e8623042a 0x774061813f02b2))))) (q (q (q (q (w 0x10fc08b806f03be 0x29c4314859d0b1a 0x1f5c29583b10a82 0x1504287852b00de) (w 0x18a623f858e83bf 0x39a3ebc1150b1d 0x88253ac09314ce 0x5bc53a84cf0376)) (q (w 0x29142cc82150872 0x404314806f02be 0x4fc53881dc94eb 0x163421f806f02b2) (w 0x29d43eb84af00b6 0x143c2a0862903be 0x77e1d8859d0a56 0x18a403788a908d5))) (q (q (w 0x1634295843f0a82 0x15ec0ef81f514de 0x29bc52b83b10b3a 0x18a41d8859d0af6) (w 0x150429581df03ea 0x18a403786c483bf 0x1ace03786b28d8b 0x150429581df0e51)) (q (w 0x18a62a0862902be 0x18a4394c10d0b1d 0x18a60ef84eb0a82 0x292a454c3e708a5) (w 0x292e2a0810d08fe 0x28940c789570275 0x1b661f386d90fb6 0x1664515c16f1455)))) (q (q (q (w 0x143c52586d914af 0x13ac0fb83b10b3a 0x10fc0ef87210c52 0x15042c7852b0b1a) (w 0x18a44548a568c53 0x43440c85971496 0x1c842c7843f0616 0x13ac0fb857b0b1a)) (q (w 0x1674287852b03be 0x89a0efc5410762 0x165a314c47f0fae 0x12bc0b386d993da) (w 0x295e2c7815f0c52 0x1fec1c887cd0b29 0x1b64295843f00de 0x1bc2ac836314ae))) (q (q (w 0x163c23f852b087e 0x1b6452584ea8db3 0xec42ce860b0c92 0x163c2bd81df0a82) (w 0x18a236cc52b0b1a 0x59c25783ef1042 0x210a314c15f06d6 0x57c10a882187de)) (q (w 0x165c1d182a50b2e 0x11fc2ac83630c52 0x11fc037815f147e 0x1ab443387fa8c53) (w 0xb44f3484386d6 0x1f5c08984af099e 0x165c40c85590202 0x15641b183171086)))))))) (q (q (q (q (q (q (q (w 0x52c3e24843860e 0xc940dc82c70506 0x89406c80db064e 0x1c840fb810d0446) (w 0x1b64314884309d6 0xc1c2bd858f08fe 0x16442ab854103be 0x143c295806f09fe)) (q (w 0x114a06cc3b10b3a 0x236c19340db8326 0x163421f89ec8297 0x182c037858f0af6) (w 0x1f820efc1650b2e 0x8cc5148101023e 0x3640ef857b0422 0x77e29583b10b3a))) (q (q (w 0x298a141c21110d5 0xa0c0ef42c7936a 0xa0e1d8859d01b2 0x58c25782ad1041) (w 0x26d42cb847b02be 0x28a4080814a8c53 0x11ec10886290466 0xb1c4da85970b1e)) (q (w 0x3640ef8283060e 0x105206cc3b10b3a 0xa4c12a414b80de 0x7720efc3c70d5a) (w 0xa0e0b781dd80de 0x2972163c43303c1 0x10562c783b188fe 0x1b9a314c33111e1)))) (q (q (q (w 0x297429546d98e6e 0x1f161c883c68e43 0x56a0efc2d103bd 0x16c534861714aa) (w 0x112425784eb0712 0x57c08087d7021a 0x10cc23f86110822 0x7e403787cf099e)) (q (w 0x185e06c858f0a56 0x185c2ca83a70d19 0xc242bd852b00de 0x25ac46846178b1e) (w 0x29430b8607026a 0x1bc2c687cf099e 0x166c29581f90b1e 0x15c311461781b2))) (q (q (w 0x16723ebc0ff00a6 0xc2432d46178c2e 0x24e23f0c5990b1a 0x299c3eb48218662) (w 0x10440808115095e 0x6c40b6858d0612 0x36403787dd014a 0x7e4219858f08fe)) (q (w 0x133c0db852b0b3a 0x1f842cd86170382 0x16740fc858f0b36 0xabc4d644118a56) (w 0x163c23f814a8c2f 0x52e295859d03f2 0x57c3f1847f0ed1 0x11fc2c683090f8e))))) (q (q (q (q (w 0x16740fc84330b1e 0x5d40d847698a56 0x44c26781cd014a 0x364208858f0ed2) (w 0x88c0db8a1a8fc3 0x14ac0fc847f00de 0x163c06c84110fc2 0x32450647e18b3a)) (q (w 0x6c431f87d68fc7 0x12bc0e680a50fba 0x4040898115099e 0x10cc2c7806f0fc2) (w 0x1044295859d03f2 0x7e4463463f81b2 0x11223ebc52b0b3a 0x11aa1d6c3ad1486))) (q (q (w 0x11fc03787e18d52 0x188a421c4330b1e 0x234401e8a19112a 0xeb44218593026a) (w 0x11fc0a587d702be 0x16740fc84330b1e 0x165c06c863f0a56 0xf44a7414b8ed2)) (q (w 0xeb609a88d1035e 0x3fa0a5c14b0a81 0x29402d8a690fc6 0x1da60c689848c7f) (w 0x133c25781cd0c7d 0x434089811509d6 0x1564208814b0202 0x52e2c7854101b2)))) (q (q (q (w 0x10460c9818f08a1 0x17d415e47d78722 0x11fc2cd84cf1382 0xb2c3e942bd8b1e) (w 0x5d41f583dd0362 0x200c4a183388beb 0x6dc36247d382ea 0x4d419c46c58a56)) (q (w 0x1f5c0c388030fb6 0x71415e47e381b2 0x1b143f1859907ee 0x14ac06c859b00de) (w 0x4d419a86ce8fc7 0x28342fa832f028a 0x17d62ac89fb0c7a 0x89c194815f1071))) (q (q (w 0xf3c1ac840f081a 0x4bc2c9832d0686 0x6c40d988d102da 0x16641fb82bd014a) (w 0x16543e98a65087a 0x11fc295806f0bea 0x1f8c2cd80d90b1e 0xaf62cb814b0a82)) (q (w 0x13aa1a1c1c701b1 0xc1c1b182e50fe2 0xfbc31e836b084e 0xf3e06c85591056) (w 0xf3a207c30b0b19 0x1e143f043cf8686 0x1a0c1b283a50672 0x165c23f806f1056)))))) (q (q (q (q (q (w 0x14ac2ca843d01b2 0x163c15e8597079e 0x166215ec14b0a82 0x181c50843cf87ee) (w 0x58420945f58b36 0x4d40ad805b095e 0xe8c152843f0bea 0x14ac037857b0b1a)) (q (w 0x166c36280d90b1e 0xec2209c2bd0a82 0x17d6303852b10b6 0x29342cc84390829) (w 0x29842fa8a470662 0xeac06c858f0a56 0x11fc0378862882b 0xe7c295843d0b1e))) (q (q (w 0x291c3e983368beb 0x16542fa80d90756 0x52c2a08413082a 0x11fc3904413857a) (w 0x25e44fa441594c2 0x10e420a45f5890e 0x14ac2fa85990d52 0x10561a185930756)) (q (w 0xe541f683630635 0x6241b4845108a6 0x10544a1882b07de 0x3642c785590686) (w 0x20ac1f7898287db 0x189220ac3ab01b2 0x4d40d783ef0312 0x104c1f68343082a)))) (q (q (q (w 0x150406c82bd0756 0xcc4402414b8296 0xd9c15883c8857b 0xd9e1f786248687) (w 0x12bc2ac81c50c7d 0x44c08a84eb099e 0x3640a58101021a 0x6ba0a5c5410b1e)) (q (w 0xb1a1f6c189031e 0x21241e2441383f2 0x3640e1814a882b 0x16ea2fac14b1166) (w 0x161a302c6050d4e 0x168a341c5c7074e 0x1542362c42f0862 0x6f4270472191f2))) (q (q (w 0x1f8649485888fa7 0x169a3f1c32505d2 0x10042e9482b885a 0x504067483987f6) (w 0x8dc11d82e2819f 0x4b609682009087 0x20aa100c309088d 0xcc42e544478862)) (q (w 0x20ae1d483a70b86 0x213a424c143100d 0xf5c47e484f8286 0xc4c27643d587aa) (w 0x10dc2d543d792b6 0xba425e485b8baa 0x16123f1c7e3064a 0x1832431c3a7073e))))) (q (q (q (q (w 0x1832433c4f91176 0x219c18985d71132 0x9d4017460d8fc6 0x12b415284b884eb) (w 0x111c42d47e392b2 0x216e21785b0888f 0x131a433c46f0b65 0x101428b489585d6)) (q (w 0xa9c2be48c78812 0xb4413882f891b7 0x130a478c427084a 0x131a448c6c71122) (w 0x1342363c6c70dea 0xd9421446f58f6e 0xfbc0e9842691f3 0xaec21b83d0929f))) (q (q (w 0x10dc21d85c692f3 0x9541cb84549307 0x10ec2d849ad86c6 0x12fc18484b09433) (w 0x1fde10487f69437 0x244251fc42d0b31 0x16aa521c46508c2 0x8fc1a84a478866)) (q (w 0x12345354a4b848a 0x169a526c17f117e 0x260e4c185a3086a 0x251252ac2e90f6d) (w 0x24c05b4a5782e2 0x24c10a80e694c3 0x291e21f8a4694c7 0x167a533c2e510c1)))) (q (q (q (w 0x28c3504a6f887e 0x29d6051862294e3 0x29de08681150945 0x1144229837f0395) (w 0x20e41e7859a94f3 0x74c1f48426879f 0x1e561c987949073 0x29ee2e8842f0b89)) (q (w 0x1b142d5843b0b95 0x6f4174841a8d8b 0xb6405c4a7d88fe 0x15c07f42d985a2) (w 0x10043df4a7f8146 0x160c1c585849503 0x1f4e3e984f89507 0x2a1628681bd0b11))) (q (q (w 0x143a325c64b0b39 0x2a1e4638593080e 0x2a2616e82590a61 0x1aa42c984010b7d) (w 0xbcc04a80ba8d53 0x2a2e08684e8812b 0x16924d3c16f134d 0xc242d14a8d93da)) (q (w 0x61c1ed4a8f8b96 0x2a4e1f489569523 0x13922fec4010bf9 0x10ec2a146218c42) (w 0x29ac04281ee952b 0x19c423543df87be 0x2a5e1f484248ce3 0x220254cc4370a85))))))) (q (q (q (q (q (q (w 0x4bc4a44881849e 0x2a6e43085429293 0x145a54ec30b09c9 0x165254fc40307fe) (w 0xb82550c599086a 0x16a2551c25905d2 0x10ec2d44aa58f7e 0x8405c4aa78b92)) (q (w 0x6240cb83da9553 0x11ec23885d09557 0xbf610882fc955b 0xd82557c11f0469) (w 0x291c3154ab1854a 0x291e21885a08c57 0x1892559c3fb0b11 0x23c42294ab587d6))) (q (q (w 0x10dc21f8536956f 0x14b421c85a69573 0x10fc2624ab99572 0x32c35b4abb89a2) (w 0x134421b84da957b 0x144421f8504957f 0x133417885889583 0xc0e21d83029587)) (q (w 0x1282562c2f10a71 0x2b0c15384bd05e2 0x21a2563c325064e 0x4442574ac9838e) (w 0x4442514acb899e 0x175a509ca130982 0x1312178c4df05e2 0xc4c2c54ac5958a)))) (q (q (q (w 0xc2444c4acd89d2 0xbc2567c329064a 0x1672178cac70612 0x2b3a563c4df05d6) (w 0x1abc32d42f185e2 0x2ace559857a959f 0x1632568c2eb09a9 0x162a569c5a907f6)) (q (w 0x41c2744ad59506 0x41c27a4ad7899a 0x32c0f84ad989b2 0x20d6065883495b7) (w 0x16fa2fac1270be9 0x174a56ec3f707f2 0xffe56e85c107fe 0x2b762cb88fb0af5))) (q (q (w 0x2b7e294843f0af9 0x13324b8c9710a59 0x2843974ae1854a 0x12e41c5870c8e5f) (w 0x23ba25fc4bf096e 0x1d262e685c50e92 0x27b22f4c5e906c1 0xbac2cb48ef8802)) (q (w 0x275c2ca4ae389b2 0x13c420284ea93af 0x1314175852a95cb 0x130417584ea95cf) (w 0x196e189865a95d3 0x1ac038826f0061 0x9be151848a80d7 0x52a245c0a51311))))) (q (q (q (q (w 0x1bc0f145f58bea 0x1dce037877283c7 0xf5a4c4c11714d1 0x10ec4f943d78882) (w 0x276e0e389da93e7 0x1c3203ec07f00f9 0xff453e470d88ea 0x1c2621b870894d3)) (q (w 0x10624d3c437134d 0x11b420b4a7d88ee 0x1b3610c86cc95d7 0x80231fc11d0c7d) (w 0xfe420d420188e2 0x17f621a85fc95db 0x1d2225fc6a7097d 0x1bc50546a787f2))) (q (q (w 0x1c361d0870c8e93 0x269a384c4090e11 0x1bc4f249a78812 0x1b3623c86cc93cb) (w 0xad2353ca7b0d4d 0x1a9c2de42b584a2 0x44426246a78b9e 0x70c5134a0b894e)) (q (w 0x2bbe1c585b094f7 0xdd2079c0f30afd 0x10f42624375885a 0x90c1ec4af189ae) (w 0x26c64d8852a87b3 0x2bce296830d09c5 0x16dc2da8acf0b71 0x210e4218556959f)))) (q (q (q (w 0x2bd627880c50b41 0x14ba57bc0f30b5d 0x1612295c52b05d2 0x176e2ed85bd0752) (w 0xeb609a869d0759 0x2be62e383a50b7d 0x1a92536ca6d0b29 0xea42bf436f86de)) (q (w 0xea42c54afb8b5e 0xf961f2802e95fb 0x167257fc1650e29 0x1c32580c5b905d2) (w 0xc242d04b0382be 0x22ce0e188b2960b 0x1602583c1c90469 0x2bf42e14b09874e))) (q (q (w 0x14c421f85a095fb 0x165c17485b29617 0x10e429c4b0d8b9e 0x14ac29c4b0f8ba6) (w 0x14bc21e85b08a57 0x2c4e0a781ec9623 0x6ba58ac171035e 0x2c6609a8b1782e2)) (q (w 0x12fe1ad86d7097d 0x12fc2e185e90b75 0x15602a8a4e897f 0x12a22f4c35b15d9) (w 0x4544bd46d78222 0x7e4100497b9232 0x148c08984c48403 0x7f60fe84909637)))))) (q (q (q (q (q (w 0x1392248c2a50fd5 0x5f400947eb929a 0x15f258ec1ef129b 0x127a58fc587086e) (w 0x2c8606980d10196 0x18c236bc6d7098d 0x150a591c639087e 0x10fc2d24b25887e)) (q (w 0x13944e78542964f 0x48c0714b298a46 0xca41d782269657 0x2c965928522875f) (w 0x11aa54eca9d0a85 0x1f2429f43af875e 0x14d23e4c5490a86 0xb40364b27964e))) (q (q (w 0x14e421f85a8965b 0x34406987b2965f 0x22264448b1c9663 0x2c7629883a90a51) (w 0x2292043c0870f05 0x7dc0f04783831a 0x24f649e853e914b 0x1672584cb090b75)) (q (w 0xea42c14a3f947e 0x12c2584cb09074a 0x20c50248db91b6 0x45408984a08107) (w 0x150c15d8b28940b 0x43424f4b298a9a 0x2cd616482549667 0x29dc272810b0951)))) (q (q (q (w 0x2cde4e0886094ef 0x146a59cc7b70bad 0x2cee28684a51186 0x1d2259ec3651045) (w 0xe440224b3f813a 0x131408284e29683 0x2d1636385069687 0x2d1e43183a30b89)) (q (w 0x150c2a482670aa1 0x12b2133c54b09ca 0x2d262bf853f022a 0x2d2e25881150a85) (w 0x20da5a6c115096d 0x4142764837854e 0x21fc1184b4f89a2 0x234e469854290ff))) (q (q (w 0x2d462a4811309ad 0x1b0a5a9c1d10eb1 0x1bc3b54b55837e 0x93c128831896af) (w 0x2d365a685b096b3 0x12ca5adc3e90f15 0x43e50284d3021e 0x281629f83a70a91)) (q (w 0x2d762d183a70af9 0x151a3e1c28d0f85 0x16c25afc53f0752 0x1bfa5b0c57f0606) (w 0x160a5b1c28d0526 0x16ca431c863168e 0xa942d24aef95de 0x2d442d84b478afa))))) (q (q (q (q (w 0x2d964e784e896a3 0x2d9e2bf83a70b61 0x1fea1a1c1670685 0x7dc52c4b698722) (w 0x214e127885294b3 0x2dae2a1810d09d9 0x2db623d847f0a95 0x1b5e08786d70a89)) (q (w 0x2dbe2d484770b3d 0x13d2545ca8b0a7d 0x2a2c4f6854b021a 0x27b427a4b71864a) (w 0x29cc1c24b7389d2 0xe2c237844294e7 0x129c494852e88df 0x16c433987be96eb))) (q (q (w 0x5e40f74b778afe 0x145609b851496f3 0x16e25bdc9290951 0x1f8c1934b7d95de) (w 0x57c0fa890e96ff 0xa1c3354b818446 0x219c2dc466b8526 0x2a9c2354867955a)) (q (w 0x2e065c08226955b 0x16ca545ca8b0afd 0x18925c1c4f5021a 0x10ec2684b85840e) (w 0x73c33b4b8789ae 0x1f025c5c2071713 0x1042fb4b8d8876 0x50c1ae4b8f908a)))) (q (q (q (w 0x1bb637685889723 0x2e4e1fe84030ba5 0x2e4c28e83f70a3d 0x16241d385c89727) (w 0x162c1d385ca972b 0x5c44a381b0972f 0x17344da85d49733 0xf625cdc47b08e2)) (q (w 0x116416f43d9848a 0x9e4186879a88b3 0x96415d82e2973b 0xc1c13b82fe973f) (w 0x2e361868b8c9743 0x16744ccc1d11331 0x2e9602480e49747 0x1aa25d3c3091251))) (q (q (w 0x2ea6519851d11a2 0x124c09a832f0675 0x2ea405480ab0d52 0x14740e38a330a3a) (w 0x255a19dc3cf1466 0x23c25d4c1c713aa 0x3a407181c70332 0x2eb619d846a9757)) (q (w 0xc541b186171659 0x28c04f8492965b 0x2ec60e78234975f 0x14da070c0e100d9) (w 0x222a5d9c06f0066 0x3440d488b81a6 0x12406480e49037 0x118c22b86d4976b)))))))))) (q (q (q (q (q (w 0xc613980308dab 0x11aa5d6c06f1759 0xcec0db895715f2 0x1bc105853695f3) (w 0x2edc57c8764976f 0xbcc2da84db08fe 0xb4c168845303ea 0x11dc5cd85d28ecb)) (q (w 0x30c06587ea95f3 0x2e6e3b8853e8fd7 0x7bc019817f1259 0x1394061820d0232) (w 0xc2418583050aa2 0x1bc29184630642 0xbfc5cd854504f2 0x1512182c27908c6))) (q (q (w 0xc1425443218cc6 0x22542a243058642 0x150c4308541014a 0x24c431a87550a9a) (w 0x26c05480ab0a82 0x198e0a18b988643 0x150c2a282eb12fd 0x47426347558202)) (q (w 0xaec18247558eaa 0x6c4099894c912b 0x189c2a4492d8366 0x1bc29182bb060a) (w 0xbac13643058a7e 0x9b627284c70a8a 0xca4a6c3090a89 0x148c0548b9b81ea)))) (q (q (q (w 0x2e6c2914bb780de 0x59c2a54b9b80de 0x27144304bb98952 0x294263809b0a86) (w 0x2ac49887190a9a 0x271603785231736 0x295c2a8894d0f55 0xc842a485430576)) (q (w 0x148c5cd80ab1262 0x1d125ddc53f00de 0x118c53587458656 0x14fc09f854908d2) (w 0x27145dd854d02fe 0x148c5db8b9b0642 0xa7a190c54300de 0x148a14fc9f908d2))) (q (q (w 0x201a331c06f0cc6 0x198c019814301e2 0xa7c13c85490642 0xa7e03785230a86) (w 0x9e450b805b1079 0x150c19086630a92 0x26ec3a984e48cc7 0x40408e81190a8a)) (q (w 0xca3a9c54308ba 0x1bc29187530cc6 0x15240d4832e8cc7 0xcd444a8305000e) (w 0xc8403785230a8e 0x6a23a9c3cb0a86 0x249c16e483d826e 0x17cc19b835704ae))))) (q (q (q (w 0xa7c0288753107a 0x148c23386630952 0xaec1e5832100de 0x148a14fc53f0a86) (w 0x15142a1806f0fd6 0x1d4c02e83048cc7 0xf2c2a18547066a 0x24d42a443058a7e)) (q (w 0x150c03785230c4e 0x16c254805d00a2 0x217444b47538a7e 0x118c3a9832b066e) (w 0xf2c037852308ce 0x198c2a285430576 0x206408c83d68ea7 0x20bc2a5816b0aa2))) (q (q (w 0x56c19b835306ca 0x3fc41e81010be6 0x198c29f83050ea6 0xc8403785230a8a) (w 0xa7e14f854f0796 0x1204182c1330351 0xc2c3aa8b7a87af 0x148c22e80cb09ca)) (q (w 0x198e080854300de 0x5e455588970671 0x20f4331875396f2 0x148c19083d70066) (w 0x66380de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028466291749516060052333485178886),(15,127008760971407),(18,128106460790951),(24,119307213283462),(25,102816552321087),(28,112163810410637),(30,11812520075),(31,129207784038539),(33,129207784136843),(34,129758144512204),(41,693638465322098827),(42,129204428611723),(53,53198639705774138227523718),(55,516155),(60,1099011912359174291),(62,103366643605651),(65,133605830647955),(67,116010826260627),(71,527418073891008798754985894024),(74,75263491412736369298186390),(103,103366643654795),(108,12483739734),(109,139102986404025),(112,547232367410423296172934414472),(121,517970588439609431),(135,83572547919905),(146,12953297049),(148,8892127869183204720784),(149,194621209395299),(150,307039355139028683867243692060),(152,4464607518428148195369),(156,15503646855),(158,119309226336310),(165,12886425686),(185,4464634536725028732953),(192,133602945056915),(212,6899834467178045816895),(213,36876296268389995665547306),(229,134156727894237),(238,549472143847866410),(239,8892326058356624605360),(240,549472143847800858),(241,549471593488007194),(245,105565330817087),(254,20771215883096574528309364107185029154),(256,4612208489316584267835),(267,128103306305670),(269,4464548965584940294176),(276,1040437629479739569),(293,127008761258150),(301,15436677319),(302,13423403142),(303,1099011913969713298),(307,76171182126824894981734459),(309,136903225057464),(310,58034195410269066442047551),(311,596740296394527819486714273848),(314,128102769434758),(317,13691871370),(319,495447091603677254),(320,1139516821147566234),(321,4501523500931586908202),(324,129207784546474),(328,53198639723788536736989320),(335,8117432146788415438911),(336,9187577558970179969174),(346,14295900304),(348,1135040155125456982),(350,1139544312159985847),(352,16242082003),(353,14228807826),(354,1427417854162581457445396562946634865632149570),(355,562982942729912346),(358,133605831123122),(363,9335115465721481019580),(364,8154420235271450837128),(376,623996738809106552687289917472),(381,16644776088),(382,139101174235289),(385,481935743771074586),(386,6899906534118469517375),(391,4501442453182267760666),(392,14564352151),(398,16913244316),(399,508960090112655377),(400,864774147422027839),(407,15771943051),(409,106115422748829),(410,16242229475),(411,16242262243),(412,15705358563),(413,16241320050),(417,132506654941329),(420,133603280773290),(422,4612122915973982584861),(430,1139516821147631786),(431,563014831989858363),(432,563012083009585200),(433,1139532215182966941),(435,1139547611030438076),(439,9298276038364058402992),(442,2596457949944827000563421409927250),(451,129207784521915),(454,819741454247182390),(455,9187564043226314244290),(470,127005942538416),(471,21270122678718304475071195484671901728),(472,4501537039220809932859),(477,15906709713),(480,8892380109250009637006),(481,1121528814205796553),(487,16644980855),(490,136905506840755),(491,8965959893568541802559),(492,16376553667),(495,1094498966882967730),(498,1085464276884332678),(502,12685074598),(506,1135043461982863577),(511,136355684073591),(519,53332555776029),(520,16980476089),(521,562985691508981786),(522,76171514199765411928932528),(526,126456051916854),(527,8892389116999019921579),(547,16913416315),(556,581012736281559062),(557,864793943195303999),(567,4612235521361185693788),(576,1094477526070509718),(577,124806851911818),(578,121510599155912),(579,1139547611231617208),(580,1121515067021918378),(581,100615448510488),(582,124804368777350),(583,1035908187906162790),(584,4169446099150908809286),(585,1089951383434608754),(587,102816351076506),(588,1080944184179867760),(589,133605831155925),(590,8596759265629327753272),(591,702641815480746012),(597,657604719695413264),(607,343044507442832861845883290240345801760816),(641,1094498966815842487),(650,127005405356167),(661,136351924822074),(748,508960089509019718),(749,16108011631),(750,121510599205058),(751,4464607518978239905862),(752,139101174431901),(753,9150620950603217240134),(754,1094503917638443208),(755,576525630872182843),(756,4722911480553876947000),(757,544971292731129894),(758,15839617219),(759,4722911482203211235383),(760,6862733774409936920593),(761,129205166981262),(762,102265118662742),(763,1094478076094898346),(764,1080949679992873053),(765,4722803380417380687889),(766,4243233078744013488178),(767,15704998011),(768,102266795728959),(769,15436030071),(770,131957100691567),(771,16644882551),(772,136351656632407),(773,16644489335),(774,623996738956680505276966297632),(775,8965991420966902775942),(776,562985691509096496),(777,109962371203209),(778,1117024664487215270),(779,1085484072456175761),(780,1139543212648366288),(781,68311392898444387619962934),(782,1139547611231568050),(783,1139543212648317130),(784,7084400972808057208860),(785,80273610948694),(786,1139544862251368636),(787,129207784398986),(788,1139547611231772903),(789,16912957563),(790,105565599572026),(791,16913006721),(792,80273610948698),(793,1134987379708313724),(794,864771402066083904),(795,80273610948704),(796,837749804301860922),(797,837755852756664378),(798,139104396075228),(799,7158165463546593484945),(800,138555109113975),(801,35667554709024130031992854),(802,105565331054656),(803,819735405792378934),(804,1116998272918667321),(805,138550679928951),(806,127005875388566),(807,136351656386614),(808,1116998272918749241),(809,16643973216),(810,1121496924475826326),(811,1532043),(812,106115556360250),(813,4612231017210728382493),(814,136351925067834),(815,1139516821147631770),(816,103366643826827),(817,4929100953140333780169442795716671),(818,842267148361449568),(819,102814740168794),(820,1139542660073611424),(821,129207449002171),(822,105565330866239),(823,1117025761380720704),(824,614076294640081489210523516990),(825,136351656632416),(826,133053792837696),(827,132504104698040),(828,1094504467595583658),(829,1094503917571162290),(830,9298280537558256320614),(831,4501523518525920698394),(832,1139547611231748312),(833,133056611369071),(834,16913465473),(835,16644964481),(836,16644571265),(837,136351656714294),(838,4612217503663067455550),(839,127558852591799),(840,127005875323022),(841,1089997560506671187),(842,1134992872366907451),(843,4612217506412718727230),(844,8929061886975671803965),(845,1089976668779077696),(846,15503745190),(847,15435948118),(848,80273610948686),(849,102816149545099),(850,1117025214578606256),(851,623996742129952889802278699058),(852,16242229367),(853,102816686727315),(854,132505715417264),(855,16912711773),(856,138554573168849),(857,517946946456313882),(858,6494024117452704669832),(859,12550873242),(860,6973621448971180490896),(861,55616491349509745386061958),(862,563012083009683516),(863,37783433413511580656222258),(864,6530723898583773839392),(865,571996609764109536384279568406),(866,16913350779),(867,1116998270905163831),(868,4722911482202070376473),(869,1085497266260017296),(870,544971292731113504),(871,1139543212648317098),(872,38688024583653332080656413),(873,35667554709024130099240998),(874,5131994360520091781268433927602208),(875,105563317993505),(876,1085497268072161446),(877,1116999922856960055),(878,36876591447815424003498039),(879,581892875490488775919251619888),(880,139102986403957),(881,16980476124),(882,1116981224045748279),(883,1085497268072218825),(884,6973445756352802979872),(885,132505110683753),(886,1135043461780512846),(887,8596759265629327523896),(888,1139544860908855483),(889,38690090871215907775381529),(890,5608373201693344792600),(891,5571448169104866164774),(892,4722803379867624931353),(893,7084252354570109820987),(894,995414828352340162),(895,9150670557827942711496),(896,8744306190573187448874),(897,37783433413511580656353362),(898,16712007896),(899,127008761053319),(900,4280162589091381600311),(901,136903694680169),(902,544997684567400496),(903,9187577558973267247304),(904,4353697344013394558998),(905,684627416971264024),(906,12953452704),(907,136905573728361),(908,1094477526070542490),(909,1135012671428460607),(910,16644776141),(911,1139547611231781084),(912,9298023757610289201184),(913,436884901674221593),(914,14564253830),(915,797205861105492048),(916,47283362340893),(917,4722803382616873762841),(918,1094498968359362743),(919,101167351931027),(920,563016481593212990),(921,4612235522460495913022),(922,4243165518152532975645),(923,127007620407462),(924,4464404833902378024992),(925,138554371817693),(926,100063276326966),(927,106115489833105),(928,62871485144761566481203340),(929,1121528813870252208),(930,68611041764138979785564202),(931,16443203754),(932,517946396499173398),(933,4464621029226963206169),(934,4353827965996116664345),(935,693638465322098830),(936,680108420825276486),(937,133606099345562),(939,4722929486155488100384),(940,12953518237),(941,3800425643785434161174),(942,4722929486155286315037),(943,544988887132012576),(944,36876480686282340498366493),(945,544997684231815238),(946,42041886285925099175327920327274414145),(947,4612122903329330626585),(948,1121528264047132851),(949,4722929497701635285054),(950,869298094524948647),(951,8375353294700285845574),(952,3948067152569081397327),(953,562999985160208413),(954,1121530462130856089),(955,6825871834553210798184),(956,515044718053493116103726055562),(957,38690238463185095320150075),(958,109413756493959),(959,4243215057748501389391),(960,1058452577677959344),(961,16980345011),(962,136905506963639),(963,1044962122311205058),(964,9150666051479267770566),(965,1121530463808970968),(966,4612235510914348630090),(967,4722929486155488034848),(968,136905506832567),(969,16309305554),(970,1085496716571312273),(971,4169428084752130891850),(972,35667370430758769427931215),(973,414381198463688733),(974,106115490013344),(975,4722803382616940847121),(976,106115422896285),(977,1121528814205984976),(978,4612194984015663161404),(979,101167352135815),(980,7084252339176946802713),(981,4612167954171159003215),(982,436899747295928352),(983,4353868498392762998809),(984,4722915982503162921015),(985,1116972981198831736),(986,1053922586415644778),(987,563003285842886688),(988,436896997308817433),(989,122408203798455938494070850),(990,134156727894228),(991,4722897966455654572094),(992,4501487489728901693519),(993,132505983885488),(994,1139543212648169648),(995,4612122903329330561056),(996,8633940984700238037018),(997,4353827965996921970713),(998,4722915986902551748670),(999,4464548950739855573017),(1000,103366643826845),(1001,9150404801458388541468),(1002,596758433233301061579059953696),(1003,139104396075193),(1004,102265051635847),(1005,128655344140454),(1006,133603012305043),(1007,75264635322574957228515506),(1008,74958123723075166249680913),(1009,131951059804241),(1010,414381199000559645),(1011,873795096142897298),(1012,4722915986902954401854),(1014,517964540790063178),(1015,1062978719844114637),(1016,436899747295928349),(1017,4612185971318447603792),(1018,7158183480143924879494),(1019,134702725046426),(1020,16174817459),(1021,132506990485680),(1022,100617260572822),(1023,133606435250386),(1024,1094504467595583690),(1025,139104530219186),(1026,139104530219191),(1027,12550750362),(1028,136355079987412),(1029,4612194978516896579613),(1030,4464621029226963197977),(1031,139104530219195),(1032,35667112104275346087927833),(1033,1094477526137757862),(1034,4058765631409378418702),(1035,563003285104230429),(1036,508960090381475872),(1037,106664440324235),(1038,1139544862318362829),(1039,12282151047),(1040,1094503917570801798),(1041,1044962122311344322),(1042,1121515617918664857),(1043,1121502421899804825),(1044,136905372664009),(1045,9298253512661957206095),(1046,139104597278907),(1047,139104932823227),(1048,842273746773524627),(1049,136905573990583),(1050,12550856861),(1051,4722803382616337162257),(1052,136905506881689),(1053,14564253847),(1054,8523238027003419541567),(1055,136905506881719),(1056,5050916748228279694518374927654944),(1057,7919394838),(1058,1094478076094898330),(1059,136905506832571),(1060,15772115098),(1061,4169401060403976577041),(1062,436896998114123801),(1063,1058448727910523015),(1064,1139547061341741273),(1065,14832705692),(1066,106115489988765),(1067,100617260572735),(1068,1094477525197996179),(1069,128651250065504),(1070,6604483882421463040082),(1071,9039454100151123722290),(1072,517963990832963606),(1073,16108044399),(1074,517963990832963654),(1075,16913399937),(1076,139104932790456),(1077,139104932823228),(1078,139104932954300),(1079,32342344752912631104512026),(1080,139104530170044),(1081,517964540790104138),(1082,72846340916443688849703106),(1083,76473745654662473696542925),(1084,136904768463032),(1085,136355549880537),(1086,436899747295911968),(1087,58337459918869650234761308),(1088,74962367014719950362878150),(1089,116009685147786),(1090,3948013104425213616154),(1091,128655075172406),(1092,7158183480145871061126),(1093,129205167079563),(1094,842261101517365390),(1095,563003285641371677),(1096,1116992773347090489),(1097,139101174423728),(1099,129205167079578),(1100,1134986279256858705),(1101,4612231007314720849945),(1102,132502560841870),(1103,103916399575194),(1104,129205234262170),(1105,14564352146),(1106,4501298320399321505818),(1107,1053944578527314058),(1108,1139547611231649980),(1109,132502292406414),(1110,129207784259722),(1111,10201538649),(1112,1094478076094660755),(1113,106115154313373),(1114,136905506963643),(1115,106115221553297),(1116,103366643761299),(1117,702640713217220636),(1118,106115490046128),(1119,1094477526137757831),(1120,1121528264047395016),(1121,508963937799643153),(1122,1049405239536902200),(1123,126456051982423),(1124,105565330784319),(1125,35667554925223303646330918),(1126,1053944578527420558),(1127,16443596987),(1128,127005942538390),(1129,864774697849143329),(1130,4722659249284238778385),(1131,6272586602631016144947),(1132,1040450824424702118),(1133,79171347497041),(1134,5030513005691547397458282919886880),(1135,1139544860371943580),(1136,616559428347356908882406244400),(1137,139104060145843),(1138,100615448510550),(1139,100065759912075),(1140,873799495061913738),(1141,1098993769745629280),(1142,6899906533569049313422),(1143,36876480758343233071341630),(1144,1121530462466408600),(1145,1121530463943147736),(1146,1134960438317531168),(1147,4722875446807444717585),(1148,1121528813870317752),(1149,508960090113040416),(1150,136905574211810),(1151,12214788186),(1152,1089968424253653008),(1153,102266795933759),(1154,12550799499),(1155,3579082724900308516881),(1156,11812552859),(1157,103366643761291),(1158,56825417187140972093505674),(1159,873801694353686698),(1160,36876591452328370083913778),(1161,864791193677455376),(1162,37783101309046415134425105),(1163,133605830893746),(1164,105562915332160),(1165,138554371817681),(1166,1135039612953886896),(1167,9003105606937211265195),(1168,864749957629435968),(1169,9002956969457071571008),(1170,13020315791),(1172,4722803382616336891921),(1173,16309305529),(1174,7158178974896976216202),(1175,3800470679781707866150),(1176,864793943195304000),(1177,4464621029227030569039),(1178,32342344752912631104413710),(1179,1135033558256771143),(1180,127008760971398),(1181,1094503917571063974),(1182,126456722677824),(1183,1094503917638443174),(1184,1035933479626129471),(1185,127005942538418),(1186,139100771729562),(1187,12550873258),(1188,127008760193063),(1189,136902151200928),(1190,864759854173741120),(1191,139104932790425),(1192,12550873249),(1193,14832787602),(1194,1099011914573693074),(1195,1121530463808970936),(1196,131947905556497),(1197,1134992874514653275),(1198,7969817686545534206015),(1199,12416393279),(1200,594269251760900024081905549337),(1201,819743103312715800),(1202,4464643538427195088921),(1203,1116976276981891161),(1204,3579064710501799034897),(1205,101717107851414),(1206,37783433413509929845137437),(1207,105565600006207),(1208,102265051127866),(1209,544997683828563985),(1210,14027415690),(1211,126456052449450),(1212,4353954082180255375410),(1213,864771402401325089),(1214,842270998061596815),(1215,3579078226248483471389),(1216,9150404786069051392062),(1217,16242262139),(1218,1121530463741853880),(1219,96767761891467),(1220,86321931640974),(1221,864791194482761756),(1222,138548934877277),(1223,65289410570967669760229521),(1224,83570467921944),(1225,1139547611231781052),(1226,8486321992267675230262),(1227,103916131205270),(1228,1139547607875936432),(1229,106115422748825),(1230,1121528814205984944),(1231,136902151110816),(1232,9335151511560124850347),(1233,139104932954299),(1234,1139544862318485692),(1235,4243192539750297198647),(1236,1139516821147566240),(1237,139100771729578),(1238,76473450376141908490027165),(1239,139104060145757),(1240,1116994972370542650),(1241,76472675504782428916056208),(1242,139104932995265),(1243,1121515067424571552),(1244,569508637365048019613859307578),(1246,136349643120727),(1247,84122774093878),(1248,16644243545),(1249,103366643630227),(1251,105559089479705),(1252,35667370430758768689668134),(1253,7969822190145430036616),(1254,1139545409590984898),(1255,436899197137412125),(1256,9150287688078612643899),(1257,83569393999950),(1258,134702523932838),(1259,128653061865561),(1260,1089954680358510679),(1261,136904768413846),(1262,134702523932833),(1263,12617998483),(1264,292188609947429303471884066854),(1265,127555698098265),(1266,436884901942657053),(1267,75263159416379038799962248),(1268,562985691509030944),(1269,14564303000),(1270,4501537040870077489214),(1271,4612235521359776063548),(1272,4058765635258407272490),(1273,481939042305957930),(1274,1139547611231748280),(1275,7181434955),(1277,12349530259),(1278,1053944579198402698),(1279,436899747296051263),(1280,103916198355094),(1281,1035927981665640582),(1282,128655746261056),(1283,8965982411567752405056),(1284,79172421288017),(1285,6862873421734660751393),(1286,873799495061749898),(1287,106664910053514),(1288,4501550554418611232830),(1289,702645114417979425),(1290,4501523517975896342554),(1292,128651115626587),(1293,1134986277444886544),(1294,1135039063265132714),(1295,63228361768982),(1296,517946396499173414),(1297,133047350132758),(1298,1053944579198607495),(1299,139101174431904),(1300,106115489988753),(1301,4501523500931586908186),(1302,138554573168781),(1303,16443244673),(1304,623985859804967667872587481233),(1305,16241319991),(1306,106115489857681),(1307,1990851),(1308,100066296184895),(1309,16174629009),(1310,1116986724087431259),(1311,138554706452566),(1312,136905506881729),(1313,4280162600086766542898),(1314,139104530170013),(1315,126452226809958),(1316,1094499511604994134),(1317,15571148995),(1318,8965959894120512241802),(1319,129204428587147),(1320,129207784308875),(1321,477901983808778872989948846166),(1322,4612231007314721300512),(1323,139100771770522),(1324,4722659249284775673885),(1325,562985691509096480),(1326,576527830432464955),(1327,68725718564893),(1328,6789122481387425939592),(1329,9335043381186522202265),(1330,15704383574),(1331,977344347165614102),(1332,4464580493531110973495),(1333,133605830836370),(1334,128658296397910),(1335,8255176763),(1336,689133765914607694),(1337,71335294236771963762073626),(1338,689133765914607702),(1339,864776900026572833),(1340,9335151513212546416811),(1341,139101174423712),(1342,4464643554371925901368),(1343,720660613043462279),(1344,38689869460740280534294590),(1345,1080992561818869838),(1346,1116992768381034553),(1347,15436529783),(1348,569508637475714972707143147578),(1349,105563585888289),(1350,72540050713909823997075518),(1351,1135035756072149085),(1352,134156727894201),(1353,1121529914053157048),(1354,105561371533376),(1355,136905507012792),(1356,105561371598912),(1357,7084067686645966045206),(1358,864776896872423488),(1359,126456051982451),(1360,133056611442774),(1361,36574359938868021761269782),(1362,74958123723086712128790590),(1363,136355146326136),(1364,65288156192370657376403591),(1365,16309305533),(1366,74962034468860235822776382),(1367,106115221553305),(1368,4612194984015663063088),(1369,16643973198),(1370,1139544312495554748),(1371,9335174031757284933784),(1372,16241868923),(1373,102264782938136),(1374,12550873245),(1375,133051108515864),(1376,102266796204086),(1377,1116976276981882958),(1378,9150422813660022513722),(1379,1134990677303369817),(1380,139104932790455),(1381,684626314707779617),(1382,1134992874514653262),(1383,9298276038908578627644),(1384,8486186877131357364311),(1385,16643973210),(1386,1135039063197065294),(1387,702645111263707169),(1388,8855139800492855271457),(1389,103366643761309),(1390,1080917242789150752),(1391,12483256398),(1392,684609272277508120),(1393,1080947480969617497),(1394,126454307151900),(1395,837753100084912186),(1396,702645111263797276),(1397,4612231018861271253048),(1398,4722911475606074622008),(1399,1080992561818869856),(1400,1053944577587634200),(1401,837755300987248698),(1402,1035913683047768091),(1403,1035891142656983127),(1404,1089977221353717857),(1405,15435948128),(1406,138553901154415),(1407,16174817440),(1408,138546787590233),(1409,797203662082244711),(1410,1035896640617848925),(1411,869295345208918169),(1412,15705358447),(1413,126456320450662),(1414,136355548889177),(1415,1117025760978100344),(1416,128655343706208),(1417,846779546229678247),(1418,846779546632380593),(1419,102816686727334),(1420,127006143873207),(1421,7084387477404552478753),(1422,126456320352314),(1423,16241352782),(1424,102814740168732),(1425,837749804301860987),(1426,105565599522880),(1427,131953878589552),(1428,73147096474164668645695552),(1429,56825306493165181198278796),(1430,42041723974640580703209713440237142156),(1431,136351925100664),(1432,1116995522328051832),(1433,47153494035810483368894497),(1434,977397131307974850),(1435,9150269670931324133398),(1436,76171476761267485650124832),(1437,8855256889684583260214),(1438,9187564043226314383554),(1439,4243142982560129671193),(1440,1139543212648317132),(1441,6862891440529069260833),(1442,9150449851754151936057),(1443,131947905630289),(1444,105562780581921),(1445,864770299802632225),(1446,1053921484755968033),(1447,702645110793838625),(1448,1053947876122378273),(1449,16711688349),(1450,571996609764109536384212213782),(1451,4722929497701635285051),(1452,16913244361),(1453,1121529914053157080),(1454,15704383578),(1455,126456723005504),(1456,1053895095537590298),(1457,9150670554528803823816),(1458,5755821050194517671995),(1459,15704383584),(1460,1139543212648112304),(1461,864776896872398881),(1462,131954281291873),(1463,16644055130),(1464,39880734482467359692638955656423604286),(1465,72541305110532780097781788),(1466,56220363850884820115079200),(1467,74962034712059012270743614),(1468,133603280773274),(1470,1135039063197065312),(1471,8855085744102180618272),(1472,480377258797264012126617796640),(1473,1080949679992610849),(1474,9335151511563211907259),(1475,128653062004760),(1476,132504104698009),(1477,1139543209829425305),(1478,4612167953620799184925),(1479,1094478076094898315),(1480,1139539911294542002),(1481,136355683680375),(1482,136355146301551),(1483,138554169589871),(1484,102816619511958),(1486,4612167953620597694493),(1487,35667554893689309088047126),(1488,995407126267125842),(1489,9187347846251588583510),(1490,66496823744058005491163275),(1491,38690238350585757914365969),(1492,1121528813870047398),(1493,616550965829870257711049015436),(1494,8928800659505587011643),(1495,1089955232597753970),(1496,106114684551321),(1497,1089971176120139839),(1498,8117288054694178070667),(1500,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1453581e516f1 0x11a4231815d027e 0x198c2f985490a86 0x1bc291829f0a9a) (w 0x32c43784e48e8b 0x150c00487450186 0x153433185f30a92 0x198e0378523053e)) (q (w 0x1bc4a6830b0c41 0x9b44a285508c43 0x241c254811d0232 0x1d140c188b10c42) (w 0xcc08086631262 0xc84037852307ae 0x151414f854d0a86 0x40431089068307))) (q (q (w 0x22c40aa84810066 0x246425480d110b2 0x148c2a2818300b6 0x15342a1832100de) (w 0x7ba0c1c53f053e 0x1bc291826d932e 0x1bc0b88522853f 0x148a14fc321053e)) (q (w 0x1522310c06f1092 0x153415d86210f82 0x60c183854308c6 0x86c2a246218a7e) (w 0x4040c183070a9e 0x1bc291829f0066 0x45c243831c8437 0xb9417584c712be)))) (q (q (q (w 0xc1c10d854510fa 0xa7c01981010306 0x86e03785230c42 0xf5c14fc0f10065) (w 0x148c19080d11232 0x153218ec21b00de 0x86c061831d0cfe 0x118c2a18183060e)) (q (w 0x10dc23541838a82 0x2db44ab86888437 0x69c4a482e2863b 0x1a24436862e8643) (w 0x2aac359854c87af 0x139406281f50672 0x314539862f042a 0x109c27284850a86))) (q (q (w 0x65c0c782150dc6 0x1a2422b87a30786 0x7d42a28b6d0c5e 0x1774213448587ae) (w 0x18860cb818f0dc6 0xf5c29e862f0d12 0x6c405288f08cc7 0x1b8c29184850a0e)) (q (w 0x82c0cb818f0312 0x18bc34483d70cc6 0xadc15d88ea87af 0xc1c2c787e5090b) (w 0x11fc277859f0312 0x113c10583630c5a 0xf0c317856108a2 0xf5c23f847d0b66))))) (q (q (q (q (w 0x18bc34483ef0d12 0x9ae208826a8787 0x1a24135862105ad 0x11fc1e185610c5e) (w 0xd542d7426b87ae 0x16ba1e1c25704b2 0xc1c17f43d78efe 0x63c0c38453090a)) (q (w 0x2aac3b2444f88ae 0xce422982550efe 0x23c417282710b5e 0x113c213842512ae) (w 0x158422b80af07de 0x167c2c7847d0b66 0x253a227c5b113ee 0x113a242c561104a))) (q (q (w 0xe5c24284d30722 0x9ac2a2847d0b66 0x113e2bf86890c5e 0xbfc15b82bb1245) (w 0x15042a1853f04f2 0x63c0c38453060e 0x2db41c8854908ae 0x113c23f862f04d6)) (q (w 0xaec4e7447d945e 0x126c10a8b28890b 0x23c412a8453105e 0x20941b583390a82) (w 0x11f42138425063a 0x14f41cb8689145e 0x18bc1358b6d0722 0x114a135c44f08fe)))) (q (q (q (w 0xfbc213831d831e 0xfbc2088426889f 0x1886417814a88fb 0x9ea316c18b0175) (w 0x2744304287850e 0x198e1b28a4a8c5f 0x22a2344c8911689 0x5bc0f146b3841a)) (q (w 0x1d5652587868e8b 0x34c52b476586ca 0x14bc36884ee8f47 0xb5a368c26b0a8a) (w 0x1122f6c3910bda 0x170a142c381050a 0x50c5c047c1948e 0x1e1c13183508fcb))) (q (q (w 0x1fae542853e8f0f 0x14a2177c2ef05bd 0x299c213487d8e12 0x218c19885da912b) (w 0x65c0c483dc9163 0x80c58a822e91d7 0x248e1b0859c920f 0x249e10e826b0fc9)) (q (w 0x16602c802900e5 0x24c60a58b0701b1 0x24c2394c7290a81 0x13ac08384cf02c6) (w 0x17d62c781010bea 0x163c0838abd09d5 0x80c11881cf099e 0x1ca42fac5f50202)))))) (q (q (q (q (q (w 0x24c610487f48e53 0x32c02d80ff0146 0x13ac2c78113099e 0x17d40a585410e52) (w 0x13aa2fac1010ab2 0x42c5658541024a 0x17d4257858f022a 0x1ca60b0870c8beb)) (q (w 0x3fa4a4c8dd0a81 0x16c067898914ea 0x36410481230196 0x16542048518819f) (w 0x21e60c78878929b 0x22d24cbc5f50dd1 0xadc42349bb8662 0x27162bd827905fe))) (q (q (w 0x26ee4e289bb0b29 0xc2c2ce86b309d5 0x23fc4dd83070612 0x2a1c06c860b08be) (w 0xc9a359c50f1466 0x1acc2c749bb855a 0xe2c4d1859c8d67 0x1e445149c58712)) (q (w 0x285e0e88a9693f3 0x4fc2ce842f06f1 0xfa41d581ed0c4a 0x2714524832b02f2) (w 0x36445a83310b2a 0x1674217846a938b 0x80c105826b1192 0x29241988595138a)))) (q (q (q (w 0x271635980d9116a 0x11d4517c6b308d5 0x10bc1cf89c50b36 0x25cc2574a338b2a) (w 0x47c090858f099e 0x167451988c90066 0x25ce4e2859b01b2 0x36446482071569)) (q (w 0x11ac21d858c9467 0x28ce51985950d66 0x28ca523c3e114f9 0xe7c4e2859b08ea) (w 0x25ce1d589730b2a 0xf7a4e2c0850585 0xcc41efc1791556 0x23724b9c0d912e6))) (q (q (w 0x1504464826b0bea 0x28ce1ef80d891bb 0x167413588c90ed5 0x7b410582030b1a) (w 0x3640a186b302f2 0x28cc19c85930742 0x12224b9c59912e6 0x19240db80d90286)) (q (w 0x111410f88e09467 0xe7c1c5842707c2 0x6dc1358a330b2a 0x28fc2ce85410c92) (w 0x163210fc9730796 0x87c172858f0eae 0x87e13585f50b3a 0x12bc067840f09d5))))) (q (q (q (q (w 0xb942c78325063e 0xe7c23547578bea 0x103c40c857a91c3 0x103e27585f50b1e) (w 0xee21d0c3a108d5 0x5342c782ad0e16 0x12bc0b08225025a 0x1d5c20780d7019e)) (q (w 0x6e4267821f0882 0x16440db86490376 0x76428785f509fe 0x1504464826b01b2) (w 0x165455088e0819f 0x33c2fa85590fca 0x23242a089730796 0x33e06c86b304d6))) (q (q (w 0x165421a839f145d 0x4b623d858e81af 0xfbc2cd86e502e5 0x47c267862507c2) (w 0x57c32c89230b1e 0xab42ca83ab03b2 0x5362c78121095e 0x4b42fa83131375)) (q (w 0x2e141f081728373 0x6e42ce8ba30b36 0x13ac1d5822f036e 0x12bc08f84cf0236) (w 0xcc0a6858f0242 0x16720a6c0d90a1e 0x163c0a6820714a6 0x33c06c812d01ae)))) (q (q (q (w 0x228206bc9730b2a 0x7b43ce812d81e2 0x20f40ae414d8286 0x35c101814c82e7) (w 0x1892067c0cf01b2 0x1d1c22840d7831a 0x17d4366414d8416 0x87e0a186ce8373)) (q (w 0x163c457826f0651 0x8bc0db8b8b0bea 0xc92137c20702ca 0x11dc2c742ad915e) (w 0x165c359826e8773 0x9be1dc80d9019e 0x15ea207c2790e01 0x165435984358f9a))) (q (q (w 0x33c2cb821f1542 0x9bc46483b901b2 0xde41c489a284df 0x20942154379827e) (w 0xde44bb43b9899e 0xef41dc437981b2 0x268c0db81bb072e 0xde40af822707de)) (q (w 0x3642c98a6d065a 0x165428785f50ab2 0x26d42a088c904d6 0xbe21bcc0cf0b2e) (w 0x1e2c0e9826505a2 0xd4431083ef084a 0x166c4da837906ca 0x166410f8aa104de))))))) (q (q (q (q (q (q (w 0x87e067859701b2 0xd942ac88230f15 0x20a41c7426f8b36 0xde62cd85590842) (w 0x65c0c68b130829 0x156406c826f06f2 0x166c1b28353043e 0x2522137c0cf0b2e)) (q (w 0xf240af81651192 0xde606785970bea 0x243c101864915d5 0x156406c8359077a) (w 0x102c06785970d66 0x15643c38378871f 0x3640a18383071e 0x15021bcc46d0816))) (q (q (w 0x17d40af81650d9a 0xe3e06785970a1e 0x102c3598649082d 0x80c3bb86768773) (w 0x13fe41e815a8843 0x24741ac84210771 0x11b415c8379071e 0x165c06c86b304de)) (q (w 0x9be10f859d019e 0x11b40a1849d1239 0x25da1bcc1650b3a 0x196c2c7442182ca) (w 0x8bc0fa820509d6 0x5942108379036e 0x33c2cb80d90d66 0xd641dc42058b3a)))) (q (q (q (w 0x165c06c8143123a 0x25dc2ce846d019e 0xde40af81b886f3 0x166428782050a82) (w 0x133a0dcc26f043e 0x10ac2c788250e46 0xe0c4a38747077a 0x8160af85590512)) (q (w 0x8121bcca6d08d5 0x165c102c3790286 0x50c1bc43b98b36 0x15041dc837992ee) (w 0x1acc287826b1192 0x87c51f80cf01b2 0x8ba1dcc1b904de 0x594210c1d10406))) (q (q (w 0x6e42cd83b908db 0x6e6067859701b2 0x33c2cb846d01b1 0x1acc1bc80d88773) (w 0x166c1dc88c904d6 0x1504102859d07c6 0x166c1dc826b1192 0x28fc13781b907c6)) (q (w 0x364287821f0b3a 0x166406785970d66 0x8161c7859a8373 0x15042758a5f13dd) (w 0x243c0fa82030412 0x167451f82b9040a 0x1d1c4ab859b0ab2 0x33c2cb8335128e))))) (q (q (q (q (w 0x3640dc83370286 0x5361c8814c840b 0x6e419b8143040a 0x6e6067859701b2) (w 0x163a102c1bd0e71 0x1e44a9421f88e2 0x2552137c6f107ba 0x6aa15cc07902f2)) (q (w 0x114a0d5c3a70876 0x6e41f583798572 0xe3e06c820b01b2 0x3621dcc2cb1389) (w 0xce448f449d8406 0x19240af895712ee 0xdcc1118225036e 0x167410f81b90bea))) (q (q (w 0x7d40678597071e 0x88e24e854101b2 0x87c2fa86c112ed 0x15040fa838f0b3a) (w 0x88c2ca8143093a 0xcc4555422581b2 0x88c2ca81b9044a 0x88c10188c88447)) (q (w 0x2de2111c19701b2 0x3640dc803301e2 0x10bc21a42258446 0x156448781430b2a) (w 0xe3c2ce821f0d66 0x10d6112822301b2 0x22d40f681430671 0x6e41b2849d82f2)))) (q (q (q (w 0x33c2cb822301b2 0x88c0b289488447 0x17d4112843502be 0x165c1c7859d043e) (w 0x1b342cd4223819e 0xfa44fc8846844b 0x5940af88dd16b6 0x3640dc80cf0b2e)) (q (w 0x167410f85f50dd2 0x1504464815f071e 0x10d6067859702ca 0xe3c2ce821f132d) (w 0x5942a088c902be 0x89210fc0cf0b2e 0x150421a821f093a 0x165c28785f502ca))) (q (q (w 0x57c06c81b9019e 0x89606887e6843f 0x89444b89050c1d 0x50c0ab8159003a) (w 0x6e41c78223123a 0x87c06785970ab2 0x2cec283401d81b2 0x260c34d87c8819f)) (q (w 0x1bc019850481b3 0x87e54c854c8373 0x572111c30b0f35 0xea423542258276) (w 0x10d64e784e0871f 0x130a24ec2a70ebd 0x1122287c4e1020e 0xb72224c1f90866)))))) (q (q (q (q (q (w 0xcc44564005800a 0x165e0b881b48b23 0x4d444183390e59 0x18860a081431026) (w 0x148a324c8610b49 0x11aa32cc539037a 0x2bbc386465b8cda 0x196e135865a8d37)) (q (w 0x2972226c44d0e75 0x70c48346b38806 0x1b3617483248d83 0x136c2e9882511f1) (w 0x15c40db81bb037a 0x48c4c746e5844e 0x1c0612c87b88dd3 0x50c105874708a5))) (q (q (w 0x1c2e4c184471572 0x2c7a39cc20d15b5 0x82c3c0473b854a 0x115c19347578ae2) (w 0x1c2e38583070b6a 0x1f143bbcb690bd9 0x50c0a684468f0f 0x1c2a0a6cab91306)) (q (w 0x16d40a685cd0e76 0x44c08889008e17 0x43439c84f68e77 0x1cec26d82fd043e) (w 0x1c2c08081430eae 0x260c2238ab90b6a 0x43439c84ec8e17 0x1c2c21b84470b3e)))) (q (q (q (w 0x1cee55c89830286 0x40439d89a9043d 0x2ae44c18143088e 0xc1c4dd859e8e77) (w 0x16940b184b10f06 0x81c1ae8b8b0f02 0x5ac0a1855d08ae 0x1e040a684470e76)) (q (w 0x10dc55c855d1306 0x214a0a6c0610e16 0x1cee55c84470e72 0x954168811d0181) (w 0x19ac4a3818b0e76 0x15740a684b10f06 0x7b4223870b086e 0x62e55c89830286))) (q (q (w 0x12c40c580290ccd 0x1c2c21b88a1029a 0x111c1058ab91306 0x82c55c414d9572) (w 0x17c318418b888e 0x228438584370076 0x260c0a1818b1172 0x6ec0d0403b9572)) (q (w 0x17cc09781710a22 0x62c0f6816d0076 0x1c2c21b845f08c6 0x2afc55c89830286) (w 0x10ac4b3403b829a 0x214c1b6831f05a2 0x199c09b859f11be 0x37408085a5040e))))) (q (q (q (q (w 0x1d1c4a381630962 0x59433482810f06 0x1574103878106ba 0x24940ae418b8286) (w 0x87c10388b90316 0x2ae40a1814d0076 0x10dc2ae8983088e 0x234c2cf403b8e16)) (q (w 0x2ec13986fc829b 0x8343e8418b816e 0x87e0a3890a8343 0x11206ec0dd01c1) (w 0x3861c887c5055e 0xa120efc5dd03bd 0xbac25042818d62 0x10de200833a86bb))) (q (q (w 0x11aa223c03b08d5 0xa2c01c466b886e 0x153454d85408073 0xe3c34982de8d63) (w 0x1bf657185b28d27 0x15ea385c11315c1 0x28242d9473b886e 0x3d40d847578fc6)) (q (w 0x1e0c1838b7e8f37 0x19dc08084770f36 0x29ec0e1889302c6 0x26ec25e479d8422) (w 0x19dc0b186870b9e 0x29ec0e188930202 0xffc1d047c98f3a 0x114c4a183eb0b82)))) (q (q (q (w 0x1bc3e483070f06 0x19dc2e786870a72 0x1e7436082110386 0xc1c4388b0e8743) (w 0x1e7410887c90742 0x1f8425e43a18d82 0xc244598101024e 0xe842eb86850b52)) (q (w 0x16a408f82f0824f 0x48408083a10d0a 0x29450082308f3b 0x27043e8c1c90f93) (w 0x13e42eb86850eba 0x7240b188b68fc3 0x41c08584dd097a 0x49c27c879d0fc2))) (q (q (w 0x4043e841278742 0x28d40c788b68393 0x724509879d82c6 0x72608088b30202) (w 0x1f260e1811f0f91 0xab23e8c1750ff9 0x1f241d081270d0a 0x1d6435741c98392)) (q (w 0x7261d081c30392 0x2bfa156ca6f0a5d 0x2d5a3e4c98501ea 0x16dc34283f915f6) (w 0x6c42d7859f0f92 0x6240cb85b91286 0x1b040e1852f0422 0x1e6e0ba879a8d83)))))))) (q (q (q (q (q (q (q (w 0x16da3e4c9dd08a1 0x53c3b48a1d0d36 0x16e407a81b30362 0x16cc2d783350f92) (w 0x234234dc15f0f36 0x22f4118869b01ea 0x1a6e0e186c10cee 0x26142d7870d0b6d)) (q (w 0x16cc0af81970452 0xe2457f82350462 0x16da360c1c30d36 0x16cc15088bd1606) (w 0x1fe40c681890b5e 0x1b0407a81b111a2 0x1a6e34d83890386 0x287430284bf0d4d))) (q (q (w 0x1a1c0af8163029e 0x22f419a83a1024e 0x6340c481750542 0x6c4468816d0ff2) (w 0x49e0e1869b0366 0x49a0c4c1c90d35 0x26140c4412781ea 0x8d411881970452)) (q (w 0x49e0e1812715fe 0x2a5a0c4c2bb0bf9 0xc920e1c1c70696 0x71c54941c995ce) (w 0xa860b182348453 0xbe21d0c6630add 0x255c47c82d30d5a 0x1314573874c85a7)))) (q (q (q (w 0x15be43985b4897f 0x181603784210a51 0x8ac1b383610b15 0x1a6e2c1858502be) (w 0x1a9e10c89990305 0x1a6c3538acd064d 0x404037852908ba 0x15fc09087e30236)) (q (w 0x8640c1819d1472 0x1814115812c8d37 0x28e410c81830d36 0x4b60378529033a) (w 0x3b4302c83d0be5 0x2b0c19440ed81de 0x40422e87e3025a 0x28e408f857f0242))) (q (q (w 0x4b610c8183033a 0x81c34dc75d0b15 0x1a9e037852908ba 0x237a34dc45d0d35) (w 0xf2415a8a7d07c2 0x6fc353869b118a 0x40423385891586 0x15fc08d84e90242)) (q (w 0x67451c811f099a 0x4b410c818302ca 0x1a9e0e886768d37 0x60c0b284210d35) (w 0x4b403785290432 0xc142f9412d8a1a 0x1a6e1c88534860b 0x344009813311d9))))) (q (q (q (q (w 0x4b403785290aaa 0x1b0435b892c8d83 0x1bc2948555025a 0x1bc4be85288d83) (w 0x1a84068817d036a 0x1bc29486c100be 0x5045cc46c1825a 0x1bc294812d0d82)) (q (w 0x34c0b881f28d83 0x1a8403785290282 0x4b436080ab0152 0x1b061f38624825b) (w 0x4c24682430e59 0x63c422474d80fa 0x92a3aec17f0362 0x59c1e44769826e))) (q (q (w 0x64c1bc86c48f37 0x18840d843799306 0xde64c185f706f2 0xde61bc820b0d89) (w 0x2ad22fbcb8f0e99 0xc1c36a46218422 0xde61bc85fe8dab 0x9aa3a6ca190b3d)) (q (w 0x71439747c995f2 0x1f86007881a8e5f 0x26ea3f1c1191769 0x21bc09647e588f6) (w 0x1ff649a812c8fcf 0x1afa40dc9690259 0x292c41143f787ee 0x208e48a812c8d7f)))) (q (q (q (w 0x2d8a3adc75b0259 0x100410d4845849e 0x21be1fd8a108437 0xe3a170c40105c1) (w 0x17c40964873880a 0x2216442812c8be3 0xeba449c4750835 0x9ac33843af88fe)) (q (w 0x22ce0918b2c8ce3 0x35a45ac26b16e1 0x11e423540d78286 0x22de0a1815888f3) (w 0x17a21fbc42d07ed 0x11cc224442d88ea 0x11ce3318b3c8893 0x23ea23ac1830ce1))) (q (q (w 0xd9420a45e9958e 0x267448d8742882b 0x216e42d85b88ce3 0x114a45eca950a91) (w 0x1b144c183dd0772 0x23264d586c4918b 0x1b140f383eb1189 0x1b144a289831192)) (q (w 0x15a421e8524918b 0x231646285fe887b 0x15aa137c20704dd 0x144a464c55d0876) (w 0x13ba46ec51b11f6 0x5fc2ff48e1818a 0x844438437986f2 0x13bc47d84f490e3)))))) (q (q (q (q (q (w 0x14bc5ab859e91db 0xe6c1e349018b72 0x10563318414920b 0xbac563830909a1) (w 0x14ba483c329064e 0x4d41ab490b9636 0xe761ce8044921f 0xe023b3c1c10ecd)) (q (w 0x6aa145c2970516 0x167c2bf85b116fa 0x196632c8504852f 0x151c2a78961098d) (w 0x23ec2e749158a8a 0xdda2e7c5890b6e 0x27a42dc491b96fa 0x248e47d85a4923f))) (q (q (w 0x162a49ac3290afd 0x194436849498612 0xfa41f585d68da3 0x5c00a815a92ab) (w 0x25864f98532802b 0x1a5427181ff0a75 0x1a564a4857c83ff 0x25262c483a90b81)) (q (w 0xedc1d982a515a9 0xf4c0b6864c92cf 0xf4e1e5832b066a 0x21d23d7c45f0f5d) (w 0x7243ac2d10bba 0xdb20a5c14b024e 0x18724b4c8790c52 0xbd44a7461d830e)))) (q (q (q (w 0x151408484b292e7 0x17fa084ca7709de 0x18ac1f381cb0662 0x964294497d8076) (w 0x25f60a5897d0a62 0x59c29181090f59 0x14bc1b681df136a 0xb9417a89f506c6)) (q (w 0x149c183894f03a6 0xf9c0e585ff0662 0x2b024c2c03b0c56 0x14bc47881c70f5e) (w 0xec31583e70296 0x209a3d7c9851576 0x25f43d74985823e 0x25f60c788f08f5f))) (q (q (w 0x2b0430e82b71099 0x25cc55d88f1038e 0x10fc2cf814b06c6 0xec1f383d90f5e) (w 0x8443f88b248c3b 0x237c27682e5060e 0xec1f382d10c3a 0x18763d7843f0b3e)) (q (w 0x18743f8c18f090d 0x20642be498f8076 0x16944b981d111a6 0x121c4c789a50e1e) (w 0x10fc183859f0c3a 0x72c2ff83310f5e 0x1876315803b07ce 0x2e2387c3e911f9))))) (q (q (q (q (w 0x25a23d7c029023a 0x21e446282710722 0x22a438f844f0f06 0xec315861d0e3f) (w 0x44c537890a8c3b 0xf7247ecb251576 0xfac3c183d9166a 0x25ce30e8b2e92d3)) (q (w 0x6f422f835b1125 0x2c2c5928973164e 0x4fc4f9445f9582 0x263e09b815c9127) (w 0xb8a3b7c3590edd 0x2c615d88650162 0x7b2171c3ff08d5 0x82c0bc8ab514f2))) (q (q (w 0x2fc0c880b887ff 0x26661d384f2932f 0x111a23ac8bd08e9 0x26642744437886e) (w 0x13a40fb853e9353 0x26ee19589a69357 0x271626881bb0a85 0x15ec2be89110b0d)) (q (w 0xc722bdc73b0076 0x45425e431d8326 0xc2c46d473b8b6e 0x236e19283291176) (w 0x12ba488c409095d 0x47c250832505d6 0x404259831308e2 0x244421787cc8627)))) (q (q (q (w 0x12cc18984710066 0x129a189c127094a 0x2312189c313173a 0x1d0a257c98302f2) (w 0x22a2488c99d051e 0xcc404147f18fe2 0x134c08684c68107 0x41427749dd8982)) (q (w 0x26564ca851893df 0x225a4f9ca0508d5 0x1fbc5a0460f8c1e 0x80c1a447ef8722) (w 0xf8c0b78a428693 0x2806218886e93f3 0x17ea504c0291551 0xba43af45fb854e))) (q (q (w 0x284616480b88ebf 0xea50cc2e905b9 0x194071437986f2 0x247c297406580d2) (w 0xb3e1678a1080d3 0x29ac04280810eb9 0x137a042c17f0e5a 0x280a48fc4d10862)) (q (w 0x5944bb8149000e 0x284612b87b89407 0x1852251c9290945 0x1abc1914a2f826e) (w 0xba42164a3385ca 0x2a4055849e885b 0x28e6053881e946b 0x1eca22cc2bb08b1))))))) (q (q (q (q (q (q (w 0x227a51fc0c9018e 0x723fac7f50282 0x29260ce8a438812 0x16ba0f1c13f03c5) (w 0xcac4f84a5395a2 0x146409f827907be 0x3d441e884902ba 0x147401980f101ee)) (q (w 0x864096846912de 0x5044b04a578306 0x123402e8691027e 0xcac096806f0156) (w 0x258609a83370302 0x258452fc1750c99 0x50c4a34961866e 0xcc4197853711d2))) (q (q (w 0x295c037813512c2 0x8c52f4961848a 0x297e48781351272 0x8c536c1870c99) (w 0x4d448789390efa 0x258652b89610efb 0x10c40a582bb07a5 0xcdc197848308ce)) (q (w 0x17c24643d38796 0x120c1e985f31062 0x1df419b8135065e 0x5ca1e9c9610796) (w 0x5ce0a180f701ea 0x262c186873d0f55 0xcc0b9851912c2 0xf4c0c1821912de)))) (q (q (q (w 0x8c49c47ab825a 0x20ec382483186ae 0x2e9c489483b86a2 0xcc08081190cda) (w 0x2586096845d12de 0xcdc3be47ab8f56 0x295e1988a5e8efb 0x28321e9c3d30f55)) (q (w 0x4cc05587ab92d6 0x324063896b8c72 0x25aa52fc06f0a4e 0x2e9c253496b8a4e) (w 0x3fc08081190a5e 0x4b422e896b0152 0x20da4b5ca5f00de 0x14bc096845d0612))) (q (q (w 0x1bc4b5805b094e 0x72241bc1830c02 0x7224b5c101022e 0x25ac07f80a51216) (w 0x20dc02e852f0612 0x1174037860114be 0x6b40d448378306 0x17400381f302ba)) (q (w 0x20d441b41f38282 0x2e34096483792c2 0x6d4099845a92c3 0x124c15d896092d7) (w 0x239431380850f6a 0x258605580a90906 0x504069889f1111 0x28d2444c0ab001e))))) (q (q (q (q (w 0x222641b888912c2 0x188c24981890f69 0x9b40b6817d091e 0x116c3ae83350c4e) (w 0x165a0c4c88907a6 0x62644481890266 0x6240f9c0d303e5 0x1fb2136c29f0313)) (q (w 0x60c10c851d0e7a 0x189c28c812d04f2 0xf4c1368753066a 0x262c18681830432) (w 0x572136c8370312 0x1c02e81410352 0x62401980f504da 0x9b615186ea8313))) (q (q (w 0x14ba14fc8190a5d 0x1bc22e811d0392 0x53c3d5430d8202 0x11741868b7488b7) (w 0x40441b8af3025a 0x2dd2186c06f0312 0x7222cbc101023a 0x60c5a18af308ba)) (q (w 0x14bc0378189106e 0x215a0e4c06f0312 0x2572375c60102ea 0x2940a5886505ca) (w 0x724375806f0a6e 0x1804186814b04b2 0x4b403781890a62 0x1caa0c4c3d30306)))) (q (q (q (w 0x3fa0e4c45d020e 0xc3602f80a30fb2 0xa821e9c1730065 0x1e7c25342a1823e) (w 0x13144af845d0542 0x62403783090392 0xb944db852a8543 0x13144af811f0542)) (q (w 0xc240c4806f0392 0x80c07681f08543 0x49c15080330286 0x72426a40ed8312) (w 0x3b42988033023e 0xc240c4812700de 0x3b60c48127003a 0xcc08d83d309e1))) (q (q (w 0x67c43041c9824e 0x14e429583e30832 0x141400e846708ba 0x2d4c0378189024e) (w 0x67e0c4806f0a6e 0x67c198892b0eb1 0x1bc0e484e30a62 0x1c52076c0ed0312)) (q (w 0x129c0b1819f8242 0x119c03784be8393 0x30413a842a8543 0x2d4c0ca8197061a) (w 0x47c172852b0462 0xa9c150895f13fe 0x1bc282830900c2 0x4b4076801d04b2)))))) (q (q (q (q (q (w 0x1bc0e48189024e 0xd2419a40618312 0x50c45b8165143a 0x3bc122860e8393) (w 0x17402f8627066a 0xcfc03080330392 0x624093844101da 0x3bc10188a080c3)) (q (w 0x87c45c801281db 0x17cc0e4822b026e 0x50c2b080ed116e 0x62429781270066) (w 0x186220806100de 0x8ba076c1d10311 0x4b4152872710f2 0x62407680610a66))) (q (q (w 0x8ae037852f00de 0x14d4150c1651239 0x18403784410456 0xd94501422b8312) (w 0x40414f43d3824e 0x14d45a98af310fe 0x4b4076822b07a6 0x1bc03085330312)) (q (w 0x138c562834c81db 0x40408d811f0a5e 0x624115c06f046a 0x208c253423581da) (w 0x8d414fc15f02c6 0x1bc03085330312 0x14d40b2822a846b 0x1bc0768189046a)))) (q (q (q (w 0x594377891c8457 0x129a11ac1b70882 0x28a40808901063e 0x14d40c784690e2a) (w 0x26c422e8467046a 0x18403785390882 0x8ac076818912be 0x26c411a8535053e)) (q (w 0x3b429c822b12be 0x119c22e806f0a66 0x16c2076c0610312 0xeac3ab806106c2) (w 0x49c07680330242 0x4040af88190312 0xcc096811b0d5e 0x624220812701da))) (q (q (w 0x14409f81588457 0x11a4218881506f6 0x8ac09083ab0eae 0xcc096838b04f2) (w 0x8ae0c4812701da 0x13cc2d8884b096d 0x46c35780610456 0x49c07680330242)) (q (w 0x12da115c1890882 0x484030812d0626 0x62409380ed0066 0x404096845d1252) (w 0x3b4019811b0d5e 0x128c0c48441024e 0x484080812d08ba 0x3b4019811b0d5e))))) (q (q (q (q (w 0x8d60c48441024e 0x1fe40c980d104bd 0x97e101867716f2 0x97c12982b51209) (w 0x59409380330242 0x9e408d86af0ade 0x16cc09680610b62 0x49c0768033046a)) (q (w 0x740c4822b0882 0x2e22030c189024e 0x80c11941898406 0x11041784235823e) (w 0x1843428b770202 0x11b411a8441024e 0x173211ac7150242 0x50c50e425f8fd2))) (q (q (w 0x175411585a6853f 0x6d650781b48457 0x1bc29b89450455 0xeac0f280d6856b) (w 0x35e15a806f0a6e 0x79602f805d0925 0x1bc29b80d7092d 0x1f9206bc22b056a)) (q (w 0x13dc25d85a70616 0x40408d81210b6a 0x1472115c1271766 0x8ac2a6821902e2) (w 0x25aa115c06f0a6e 0x34428e84930156 0x14dc2a6821901a6 0xad611580d700de)))) (q (q (q (w 0x1842e38b910ba9 0x16d427b85a70fce 0xad40938bb30236 0x14dc06b80c30456) (w 0x1f9c2e340d780de 0x30c07785a7116e 0x13dc03785370b6a 0x49c0b28bb30236)) (q (w 0x169a115c0d70b9a 0x197c15ac5d500c2 0x8ae03785370456 0x1bc29b89450569) (w 0x4fc2078410856b 0x1754182815d0b8e 0x18450781330f4e 0x3442d381e50926))) (q (q (w 0x86428e82b501a6 0x118c2b8822b0a9a 0x1bc29b812d08d2 0x1bc0b8853683cb) (w 0x2743ad422b83ca 0x15343fc81e4856b 0x1734115851d0432 0xcec22340d781ae)) (q (w 0x1f242da41e581ae 0x7963e481e48457 0xbc62e98a690a39 0x4a60ad88ab0251) (w 0x17ca11ac1650469 0x109200dc0210036 0x860a189470e8e 0x97a189c3a30e65))))))))) (q (q (q (q (q (q (q (q (w 0x7ec27b885502ca 0x104c2a682c703ea 0x10cc06b833b0b0e 0x1ddc34141fb8456) (w 0xb1c3e28682858f 0x1b9428e42c783ea 0x10440c6824f1286 0xea44d285ed0b7e)) (q (w 0x35c1df85870d06 0xc7e0b2854d02be 0x16fc37383f31359 0x1a0c1d48391134a) (w 0x1a6418f85710b0e 0x7d416381650a9a 0x7ec2ea81d903c2 0x78601d822b175a))) (q (q (w 0xd4a0f2c1e50b69 0x22840f88337029e 0x174c0e988f883e3 0x7ee17289d905d2) (w 0xec06b833b0fd1 0x8ae2da85870f92 0xcec0fd838f0b7d 0x1f242cc803b01ae)) (q (w 0x23420fdc5b50b0e 0x59455742c7814a 0x1f240fd8328863f 0x7ee2da8587054e) (w 0x153426d81651761 0x7ec08081150222 0xe8c0f241fb8b6a 0x7962c381fb0b9a)))) (q (q (q (w 0x79425d8167033d 0xe240d585c6833f 0xa8c2ea83c70f8a 0x169c2c383290f6e) (w 0x59c2cc89d90f92 0x79425d8a3b027e 0x17340cf854d0226 0x7ee26d85b50456)) (q (w 0x14dc07f80c303c1 0x16c02a88b7175e 0x4fc0b381fb023a 0x7860f284bb1476) (w 0xba42df899d0ba5 0xf1c15183290ee2 0x7842e381ab0712 0x1f242cc85a70b0e))) (q (q (w 0x28ec09f81670b6a 0xbc20f0c1e50976 0x1dc42df8135133a 0xf1c1e282a306b2) (w 0x161c2e381ab0712 0x59c2da85990b4e 0x28ec09f805b1156 0x67c2a681e50976)) (q (w 0x174c50085d48457 0xcd44f383a901c2 0x124c09b80170b7e 0x262411580550f2a) (w 0x15340f0810d09ee 0x15c40b388ab033e 0x16642d3858701ae 0x7ec08e805b0b6a))))) (q (q (q (q (w 0x161c12f81e50976 0x1f2419d803b01ae 0x32c45040d78b6a 0x4dc42740e18412) (w 0x49c48c8690833f 0x271a0f0c64d0152 0x19ec35841e5824e 0x131c040809b03ca)) (q (w 0x7840a286350142 0x153a050c1270c9a 0x19d41ac81c70de6 0x24ec1aa84c70a82) (w 0x6dc0508023014e 0x49c135864d1286 0x61c4744023826a 0x8c09a853d065e))) (q (q (w 0x19ac2a04023824e 0x9ac33789f28143 0x49c01189830306 0x186c1cf80a0814f) (w 0x60c135819d0816 0xcdc4c18549067e 0x28605381270046 0x4d40508127140d)) (q (w 0x7860ba8942814f 0x24e4195892106f9 0x15240038a050a7e 0x5d401188c5027e) (w 0x28409a80a70d22 0x5d43268a0f024e 0x28609380a10a7a 0x29e26f806109a1)))) (q (q (q (w 0x18f20f2c87309a9 0x132c30c8617062a 0xeec1e0804483f7 0x8ac20f87548457) (w 0x97e30980730457 0x28ec0b388ab0f2a 0x135426c805b0686 0xe9c1d483a309ae)) (q (w 0x24c40a442f1899a 0x1c4c06380ff0456 0x1ad415784cb0a2a 0x16c45582b10c26) (w 0x135a157ca3b02ce 0xc243bd433b8ee2 0x7ec1e284df0712 0x242c47e834506b2))) (q (q (w 0x101412c833b0286 0x11fc15182af09aa 0x234c08089dd05e2 0x28ec26684cf043a) (w 0x16c455812f02ce 0x85a0fdc10f09a6 0x7ec1e48073002e 0x16c08081671156)) (q (w 0x1b1c0d241fb821e 0x130c4b187050812 0x31c07f809b0152 0x1243898031042e) (w 0x1cc038812f002e 0x87408089dd02b6 0xc6087805b099e 0x394039c21516b1)))))) (q (q (q (q (q (w 0x246063809101c6 0x239c348879709a9 0x32402380ff04ee 0x5c30980910e26) (w 0x133426784d300c6 0x1ec2048c14f00b6 0x2a447e84c312c6 0x1c4c06380ff100e)) (q (w 0x8744ee82f108fe 0x134c02d84cf0202 0x135a10bc14f021e 0x4dc26a87710dbe) (w 0x12c024827b042e 0x11fc0a7809100da 0x234c08089dd05e2 0x16c26684cf043a))) (q (q (w 0x7ec26c870b021e 0x246018815f09a6 0x23f4261840914b9 0x3e4065845b1216) (w 0x2774178847f0996 0xc42678101043a 0x43c02d809102ba 0xc6004800709a6)) (q (w 0x11ac47e801b170d 0x6e26189630812 0x1c01880ff0916 0x87408082f108fe) (w 0x134c087805b099e 0x1f6104807c8063 0x85e17287051379 0x9de03e88fd08d5)))) (q (q (q (w 0x2774178847f015a 0x4044b1821d021e 0x134c26784c30812 0x3240638012855f) (w 0x1bc43784dc8677 0xdc48588fd1756 0xabc245883507da 0x574018833b01fe)) (q (w 0x277417884cb0122 0x16c2678101043a 0xc62018c4d3021e 0x2640cc828d0c4a) (w 0xcbc1f6806501d2 0x4d40f240658092 0x242c47e806f00ca 0x2b402487f500d6))) (q (q (w 0x277423f84cb0e26 0x7ec26684cf043a 0x43c02d81010062 0x9da032c4d301f2) (w 0x8744ee82f108fe 0x130c204810112c6 0x43c03284cf0152 0x31c389406589a6)) (q (w 0x40403280ff0192 0x43c02d821d13ba 0x35c147880080cb 0x98c35982b304b6) (w 0x19c22d80270986 0x132c0ae815b114e 0x1c4ba800900b6 0x4dc543846a804f))))) (q (q (q (q (w 0x23f403780270266 0x11fc07f80cb1216 0x87408089dd05e2 0x134c0fd810f00b6) (w 0x6a013c0650062 0x11fc03280270156 0x874080810f05e2 0x136200dc4d3099e)) (q (w 0x11dc23d84dd136a 0x9ba013c47109be 0xd2435b81e907d6 0x2682018c207045e) (w 0xc40b2834907d6 0x9041c34031840e 0xa1c1c34065848a 0x1bc410388a10086))) (q (q (w 0x246103821e80cf 0x4c09b80ef0be5 0x19403383350122 0x189445081431172) (w 0x5943348031040e 0x7bc07886688063 0xc40b28207031a 0x8bc4a882328063)) (q (w 0x134a018c2070062 0x27428d4027804e 0x274511406789b2 0x19c324409189a6) (w 0x3a6101826a8133 0x1482013c02704d5 0x9ac093851308e2 0x14bc238853a81df)))) (q (q (q (w 0x79622b8282821f 0x15d20fdc91701ad 0x35a103c56108ee 0x1fec16b421f92aa) (w 0x1b0406b425b878e 0x9be525856684c7 0x9aa13bc45901ad 0x81c12d428783a2)) (q (w 0x96e135868702ca 0x27041ee809d04ed 0x9ac093868b003a 0x9541658b6f004e) (w 0x64c3fc8397040e 0x1a1c1358b890cee 0x2154429402784b6 0x9c343826b02ca))) (q (q (w 0x9ac33b819308a6 0x26d41b340278d0e 0x96e1438026840f 0x114c118811f11e1) (w 0x9c1f7826b004e 0x9e135821104b6 0x35a12dc3db01ad 0x9c3424277859a)) (q (w 0xa3e1358985051b 0xa3c157c16510cd 0x9aa147c02704d6 0x219a159c027055e) (w 0x267c13542cd804e 0x56407b82b3051a 0x23cc06b42d78566 0xa34520826a85e3))))))) (q (q (q (q (q (q (w 0x3a40f2810e8633 0x4fc0fa831901ae 0x1a9c01380ef05ae 0x79614682cd04d6) (w 0xb2414388eb045d 0x79413586ad05f2 0x9c1478867051a 0xa0c08741e58566)) (q (w 0x3bc11781f501d2 0x9c1358457050e 0x35c16b813f051a 0x9c13582af03ca) (w 0x2ab2074c981004f 0x9c23540ef804e 0x79602f8b30821f 0x1ff42d4426b9092))) (q (q (w 0x12f42e480510b6e 0xb8a028c26b00b6 0x2a4462875d0c9a 0x2e540f2805102fa) (w 0x17402f87b304d6 0x292455240a9804e 0x1442e480a90a3e 0x146013826b0b12)) (q (w 0x35a054c0270f99 0x9c3b5417d90b2 0x1014050854683cb 0x112135c5410c8a) (w 0xb0c5178253077a 0x29ac3c9893f07aa 0xcc40048707026e 0x1141de8158850f)))) (q (q (q (w 0x94c0a2803f0f12 0x5ec3de801304a2 0x20840128331031a 0xcc4440839c804b) (w 0x135c21784de807f 0xa3e257861c851b 0x422157c01b098d 0x223403c805b0412)) (q (w 0x211c41c81011146 0x1e6080899b07d2 0x1e8450981630841 0x32c10481ee8567) (w 0xabc089810709ca 0x1e60bc80790566 0xace013828f08d5 0x14fc2a1826b0f7d))) (q (q (w 0xabc485811300de 0x14ea164c02716a2 0x1bc48180ed81da 0xa861b282a0859b) (w 0x143a16bcb0910c6 0xb5c1598b530812 0x17d41648127059a 0x256c35e42b380f2)) (q (w 0x146c0fa820f0a22 0x253432581650462 0x404093882703aa 0x19c2164c5f50812) (w 0x7e43d2851b02ce 0x192c2828511094a 0x102403c894d118e 0xb2413581150bea))))) (q (q (q (q (w 0x18fc25a42d78566 0x7341638ae50ace 0x9ac08a810d05ae 0xacc2fa84050592) (w 0xacc05287d084d7 0x2d243df8b4a8593 0xb34135821d169a 0x87601380790592)) (q (w 0x2d2c2a88a050d19 0x29045a98a3285af 0xb5c41381650eae 0x1e408082cd043a) (w 0x9c164826b0566 0xb5e0b18826843b 0xb8e584867110c5 0x14cc2948ab10a69))) (q (q (w 0x23ac51842f98a76 0xc0c17988a30186 0xc2441c80931312 0x2ac42a585a51706) (w 0x1a5422443038202 0x16c1818a830a7e 0xb5c0af816705f2 0x1e408082b3043a)) (q (w 0xfa438b89668607 0x9c43185d103a6 0x160c4f685c48633 0x57c0b383190606) (w 0xb5c4b7826b051e 0x1e408082b3043a 0xb8c23543038592 0x87416b896f0606)))) (q (q (q (w 0x1e4159826b0592 0x8760138101051e 0x148a135c0270f61 0xe8c1db42b384ce) (w 0x9c3f442c9804e 0x52c042801c85af 0xc0e15d870285c7 0xc663038331079d)) (q (w 0x1aca1a2c16700a9 0x19e406b4349804e 0xd4e198870e869b 0x35a1b0c6ed14f9) (w 0x5e406b417582ea 0x5ee0bd80d682f3 0x35a1bdc3e901ad 0xf7406b437d87d6))) (q (q (w 0xcc619880d6870f 0x89a19bc3cb066d 0x9c1104227804e 0xca601383288443) (w 0x35a192c0270649 0x9c20c438f87ce 0xeae013841a873f 0x35a1dbc027082d)) (q (w 0xf2c16042bf857e 0xed601383b48583 0xeca1ddc0270885 0x9c22243b3804e) (w 0xc9e0138326877f 0x612191c0270645 0x5fc06b41858796 0xcd61e5833482ff)))))) (q (q (q (q (q (w 0x35a1e0c72d01ad 0x1e4406b43c58902 0xf5601387be87a7 0x1b221edc7dd01ad) (w 0x9c52e43dd804e 0xb1601382c487cf 0x35a1f4c7bd01ad 0x126c06b43eb907e)) (q (w 0x103e01388d48817 0x35a209c02711ed 0x179406b44178a06 0x106e45f80d68833) (w 0x35a20fc81301ad 0x200c06b442b9326 0x10ce51b80d6885f 0x35a220c9f501ad))) (q (q (w 0x1e4c06b4443908e 0x111e40780d6888b 0x35a224c8a901ad 0xaf406b4457890e) (w 0x116640280d6857b 0x35a22dc78501ad 0x9c2f3445d8c52 0x11ae52680d688c7)) (q (w 0x1832236c82b01ad 0xf2c1e74471804e 0x11de1e586a8879f 0x35a23dc02715d9) (w 0x2aac06b447f9522 0x121e55a80d68903 0xdd2245c3cb159d 0xf2c5c94375804e)))) (q (q (q (w 0x125e5bc80d68927 0x1bb224dcb5b01ad 0x9c10d44a38796 0x12be38c80d68437) (w 0x35a1ecc3d901ad 0x290406b44bb8d02 0xf7e1ef80d6897b 0x296225fc59101ad)) (q (w 0x24fc06b44db804e 0x140e01386f889ef 0x2a02287c02710e5 0x285c06b451d804e) (w 0x153601385ee8a6f 0x35a15cc2b901ad 0x9c366456f91d6 0x9c1e586928ae3))) (q (q (w 0xf2c013866a8b0f 0x166601389068b23 0x35a114c22901ad 0x72c06b41c38386) (w 0xee1e5803a8397 0x35a1fac3cb07e9 0x17dc06b45a78eba 0x16fe1e589828b6b)) (q (w 0x35a2e2c0271201 0x9c46d43ff87fe 0x3661e580d88b8f 0x35a2e6c87101ad) (w 0x1c3c06b45d3948a 0x179638f80d68bab 0x10da2bdc3cb0af5 0x35a21bc0270796))))) (q (q (q (q (w 0x9c2cb45e792d2 0x17b6013878e8b2f 0x35a2f7ca5701ad 0xf2c3be40838106) (w 0x1806013872a8bef 0x17ea306c7f101ad 0x21406b45fb804e 0x6060c080d6810b)) (q (w 0x35a0f8c3cb03e1 0x208406b41e183c2 0x9e01389348c1f 0x35a048c3cb0121) (w 0x20e406b461b8c42 0x18a63e880d68c43 0x35a143c28701ad 0xfc06b4025804a))) (q (q (w 0x1e603c80d6807f 0x35a10ec21d01ad 0xb8c06b463f9162 0x19163ff80d685c7) (w 0xd8206bc35301ad 0x64c4ea43538796 0x26d40b2841486c3 0x10561ea85b08797)) (q (w 0x17162d983a30b89 0x1c6a324c6af0649 0x16e232fc1eb00c2 0x60a334c59f00c2) (w 0x34c00942198432 0x50c403806501a2 0x19be2ed810e8cd7 0x19d628880610a41)))) (q (q (q (w 0x172a33cc403021d 0x43a33dc5a300c2 0xd945844681953e 0x1a16087868390c6) (w 0x892343c7b709bd 0x1a2e003805d028a 0x1a4e29483a70a65 0x1a6619b834b065d)) (q (w 0x514353c3371271 0x1c34881350d53 0x193c43046b180ba 0x10041ea850c8d67) (w 0x1b0628c86bd803a 0xcd436c83630869 0x18f428285130fde 0x1b1e28581430722))) (q (q (w 0xef44f881f11329 0x7bc0ad818d08a2 0x9e410580f101ee 0x11a409681b90a0a) (w 0x1b1c28c86c100de 0x7c600e82bb027e 0x20f44ca892f0a2d 0x3d407b81f1025e)) (q (w 0x6e42828143003a 0x1af40f8c06f025a 0xe5c4e646bd8a32 0xfda1cbc45508a6) (w 0x3b429643f782de 0x7dc14140ed80de 0x11564e885388507 0x28aa360c30b0ae1)))))))) (q (q (q (q (q (q (q (w 0x1b2606286c783ee 0x4b2366c0c51149 0xc9236fc06f1372 0x44c00d46e5860e) (w 0x14bc4b883248dcf 0x14bc47d85288dd7 0x19e428d46ed8a6a 0x146c248850c8cf3)) (q (w 0x86c28844918a32 0x1bc617283248ddf 0xc92379c77f0a2d 0x144428986f98616) (w 0x13840dc810105ca 0x1c2e15383288e07 0x74381813d0ddd 0x1c0e01885208ddf))) (q (q (w 0xc9a387c9e509c1 0x41c2894717860e 0x84c39f471989c2 0x41c28384a509c2) (w 0x130c28981130222 0x1c6c08082fc8e37 0x1c9e08685128e3f 0x1c7e393871f0a0d)) (q (w 0x1c6c08a81250a0d 0x1cae38f84e10a26 0x1b407f8049137d 0x253c28f406d81ba) (w 0x28c3fa8ac110de 0x6e428580ff137e 0x3e4374472d80b6 0x146c1d1872d01be)))) (q (q (q (w 0x16c03685dd0562 0xb4289801d0a1a 0x1cac252850b06c6 0x40438d871f09c2) (w 0xa41c68a6280db 0x3e418e8a6081bf 0x1b408080df14c6 0x1c9c17e850681bf)) (q (w 0x37e08080df09c2 0xac606f87190985 0x36e10980db0bc1 0x36c28381130a25) (w 0xac406f84c300da 0x1b439584a480db 0x42c3ce84a480db 0x36e27081010a26))) (q (q (w 0x138406d87270a0d 0x37e1ac82c881b7 0x36a158c21b070d 0xc0c28f45e1824a) (w 0x28741a5832b10f2 0xcbc0a2868b02ce 0x10041ea851900aa 0x1244a980e30ade)) (q (w 0x6e41c686470fc6 0x10c400e850d0202 0x262403685210a22 0x144c08a84a500b6) (w 0x36c04985e10a0e 0x4f445182b080db 0x2dc05c8193030e 0x24c03680290146))))) (q (q (q (q (w 0x144400e81010372 0x454252805b1312 0x36c2f085070a26 0x2e619881ca80db) (w 0x141c158c20f10a9 0x1b426180db0226 0x4440b184a48607 0x1b426181130a0e)) (q (w 0x89a036c5130606 0xea40874303836e 0xd641b280ce8a3f 0x178603689e8819f) (w 0xa7a374c3310a2d 0xe2c1d947198662 0x26a21d9c5210a32 0x43a38dcb5d0616))) (q (q (w 0xf841db471f96ce 0x1c9e1ac83aa876f 0x14ba395c73b0a9d 0x1cb629184e3021a) (w 0x2e52399cb5d021d 0xeae1ac810f0756 0x14ca39dc2e50651 0x136e279854909b6)) (q (w 0x1e1a3a3c8e10b3d 0xc4298475382ca 0x99446c475d80de 0x49c4b184368ed7) (w 0x1dc60b284d91322 0x15123bbc11313dd 0x1dee15787770f52 0x12cc269810309dd)))) (q (q (q (w 0x249452741039426 0x434278477d8026 0x2ea3c2c5af0a8e 0x94420c47898332) (w 0x21d430c8b5884a3 0xa8c19444198bba 0x43c200801c8c33 0x45c17d478f827a)) (q (w 0x26ba17dc6ef0372 0x180445081f10732 0x7426180cb0e72 0x141410682fb104a) (w 0x142c036806f0cea 0x1e3c28885130dde 0x59c48841f18076 0xa8c43b852085f7))) (q (q (w 0xca43db851b060e 0x144428688fb064a 0x1b428981f10e3a 0x12400941f185ca) (w 0x1660b3805900e2 0x286c18481150aa1 0x25ec31b43999696 0x28c2300c05d00be)) (q (w 0xfc40cb80bb01f2 0x1bbe213809310d2 0x18b6052862d0ca9 0x1a1238ec11d0f11) (w 0x74200803b0502 0xe040a446858cbe 0x1c401c8037145a 0xe602d814f0d0a)))))) (q (q (q (q (q (w 0x99e17c83b104cd 0x99c17cc5c50afd 0x56450e815f0d06 0x4ec47c834b0072) (w 0x100401d842900b6 0x1a642464039803a 0xe445588c11272 0x634434819703de)) (q (w 0x664060802d06f6 0x1c7404f80f90146 0x16c21484270c5a 0xa5a01cc11d0f3a) (w 0xec32f86af116a 0x2b8c04c40c18802 0xcc080811f1032 0xec087812d059a))) (q (q (w 0x10da04cc6af0802 0xe8c4e9426790c6 0xec087832515c6 0x22521d8c01d0802) (w 0x80c0f7809d031a 0x167c28982f909a6 0x49c00e84010762 0x744078811f0202)) (q (w 0x19a22e2c11b0d5e 0x742e284690132 0x7441e5811b024e 0xfbc1088ab68133) (w 0x26608f81d10132 0x171c048c0910a25 0x40409383cb803a 0x2644e0811b0242)))) (q (q (q (w 0x10d42894099823e 0x185221ac5110e7a 0x181441e83370252 0xa5a094c0f501ee) (w 0xec417c45c58762 0x18b6357801d0802 0xf2e09389c10795 0xd940b288790465)) (q (w 0x8cc4a5862c8467 0x40c04c83cb024e 0x8ce04c894a8207 0x16dc1e5c3e307b9) (w 0x134c39a852f0466 0x167c119c4ef0b72 0x49c06d86af003a 0x2b640b4871481b7))) (q (q (w 0xec06d8ad713da 0x264093801d0802 0x26438a40db8206 0x1a0e4e083248c5b) (w 0x49c1d881690c59 0x36e06d81030d5e 0x36c2cf82330a25 0x36e3578127003a)) (q (w 0xc7a081c03301d9 0xc4c29a4169839e 0x2dca119c53b0a52 0x16aa316c4010e6a) (w 0x18b42d2857d0626 0x266c0b482f90466 0x100401d86af01b6 0x49c04c8103003a))))) (q (q (q (q (w 0xf2c5a985c881b7 0x49c1ea851909ae 0x17ec25841698802 0x83c268873f05d6) (w 0x5a6093801d02d2 0x274c266862f0a19 0x49c00e81690afa 0x2745a98b3682d3)) (q (w 0x742cf851309a6 0x2b1c3174233824e 0x5a429085ab09be 0x40c093801d0466) (w 0x26406d8127024a 0x14bc50586ec82d3 0x1b446e850c8467 0x13641d18a008627))) (q (q (w 0x133426884df09ba 0x8cc1898b3f09a6 0x58c0b289c1036e 0x1c545a9875901c2) (w 0x36c092810302d2 0x36e093801d0132 0x49c00e81250ee1 0x1312081c21310aa)) (q (w 0x130426984d10ec2 0x7401d810305fa 0x36c0188099024e 0x8cc59f83128207) (w 0x7444e0816302ca 0x1c541088231036e 0x2bc0188127003a 0x26604c80db0206)))) (q (q (q (w 0x27b429989a50a69 0x14bc0c7819307aa 0x14a4200803b12be 0xe7a06dc14b0a5a) (w 0x14e4295810387c6 0x74c0b4c14b0802 0x6dc26280db0a76 0xbfc14c87f281b7)) (q (w 0xec10d82138576 0x1544c480128467 0x1cac0af805b0a2a 0x17242ba8a5b0c22) (w 0x193c0b7877309f2 0xf5404c823305d2 0x1cc2119c06f0802 0x8cc2a782e90426))) (q (q (w 0x8ce03780990076 0x8cc28983f70b6d 0xaec0db81c503a6 0x1bc10d42338296) (w 0xbfc14c8322873f 0x74c2eb82e9073e 0x8ca14cc2bb0076 0x71428985210612)) (q (w 0xe7e03784368647 0x74c2db83e30e11 0xc8c0a582330612 0x4dc0f1815c8467) (w 0x30c06380fb0026 0x64407580e7006a 0x15e40b7803b031e 0xa644c68117060e))))))) (q (q (q (w 0x52c19182330b72 0x16a41748102806b 0xd42cf85ab03a6 0xd60a58401036e) (w 0xe7c4fc81d30b11 0xd42be850d0b16 0x136201ac14b038a 0x84c1d189c11082)) (q (w 0x13342688309021e 0xabc26384df09a6 0x100404c803b006a 0xd606d806f0296) (w 0xe8c26b87d709b1 0xec08780eb874e 0x74c037814b0802 0x1642081c03501b6))) (q (q (w 0xba417041e380de 0x26c0f18b9516ce 0x214c1348117132e 0xd443aa86bf04ae) (w 0x10444d283bd066e 0xec0c7831d0326 0xa6c3a880fe83c7 0xaec18082ff0186)) (q (w 0xec1d185a5161a 0x2a342cf42338802 0x47402d82330436 0xec18e816b060e) (w 0x2640f1806f0802 0x3c7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,160629894382547443879281153818676974141446),(10,11812282503),(13,83567246057496),(14,1491030),(15,127008760971407),(16,136904970141883),(17,129208119910464),(18,5030619483952530655980719428386930),(19,48383880970272),(24,16980123835),(25,102816552321087),(26,9298199446930534064152),(28,9187451427392408723601),(29,1007731),(30,11812520075),(31,76171477301775316633043058),(33,129207784136843),(34,129758144512204),(40,136351992373368),(41,693638465322098827),(42,129204428611723),(44,4888575756175201206928011561148558),(48,8389353535),(50,15772180667),(51,8855256894083166822423),(52,9297996735461225529376),(53,53198639705774138227523718),(54,12214255649),(55,516155),(57,121509525299357),(60,1121499119203655713),(62,102814874525843),(65,1058472916428152946),(66,124257364795506),(67,116010826260627),(71,527418073891008798754985894024),(72,6715299453201998872663),(74,75263491412736369298186390),(76,15503728755),(80,15503646784),(83,138548666163224),(84,549504032906534974),(88,35667554839643913395314713),(92,1099007517198622834),(96,41875550224943699937588608192287006762),(103,75264229494186094030356534),(107,136904970133618),(108,8633940980852282884122),(109,837771243234476056),(110,66800826086393288456257672),(111,1049400840953651248),(112,15772115101),(116,1116992771334193214),(117,9334885750798430101528),(118,16912957503),(119,9150638968851359711294),(121,517970588439609431),(129,75264155504543963172954136),(132,105563586428961),(135,67078129041470),(146,12953297049),(147,1581239),(148,614088081851438810064292307007),(149,194621209395299),(150,639039),(152,4464607518428148195369),(156,15503646855),(158,119309226336310),(165,1523798),(166,105563317551137),(180,9150422798817823244344),(185,1058472918575751231),(186,12282388594),(188,12550824050),(189,12013690994),(190,842266599142613106),(191,102816619585650),(192,100616455217266),(193,12885426239),(194,837769598262722675),(196,132504104689817),(197,547231159739103878495264227476),(207,1058472918575620231),(208,139100771729565),(212,6899834467178045816895),(213,486447589735653418),(218,873798944970555530),(220,100066296062006),(225,9187519005028131332210),(228,9298217485518836818062),(229,134155587002482),(238,549472143847866410),(239,1085489020795371696),(240,127005942538354),(241,42041865976263887594687416866337054779),(242,563014831990071358),(245,105565330817087),(248,119309226369078),(249,102816619257919),(253,124257230536818),(254,20771215883096574528309364107185029154),(255,1135009371148263485),(256,4612208489316584267835),(258,4464404833902378016800),(259,1139547610627449020),(265,20771662172870716324128207566990401615),(267,127553550098519),(268,12885418039),(269,517974436394754110),(270,9298280538107340922913),(271,134698496884850),(272,292768064666533936),(273,436899196600541213),(274,1035927981263011974),(275,292768064398032928),(276,1121528813870047346),(277,4888642616121694441512422539092110),(282,8892384591956231037019),(293,127008761258150),(296,1058473471284781170),(301,134155586650226),(302,13423403142),(303,2687559700233442255788515154602843489352949902),(305,9335174029561348718706),(307,1080992561147600958),(309,549499633517707319),(310,132498466873425),(311,15570853990),(314,128102769434758),(315,124259109585010),(317,13691871370),(319,495447091603677254),(320,1135039063265132753),(321,36876480542149558088843293),(322,129758144512209),(323,129208119517298),(324,129207784546474),(325,129207784546445),(326,1135035759159369752),(327,16712024187),(328,53198639723788536736989320),(331,1135039063196958762),(335,1135039063265132731),(336,9298280541963685781697),(342,12483256416),(343,105563317084184),(344,12953452701),(345,76171182126824896995754048),(346,3800425643784360353817),(348,1098999817731268722),(350,1139539913844646002),(351,117112149532786),(352,14228807795),(353,14228807826),(354,170161456621576387110593497139729249402946),(355,127005942538393),(356,508963937866866736),(358,138550948839487),(359,7859263322892843270280),(361,9187564043223495475352),(363,549504033309188158),(364,8154420235271450837128),(369,15167537238),(375,4464643538428000149526),(376,1121530462802215026),(380,1135039059975913568),(381,1121528813870227601),(382,139101174235289),(385,833201669352587296),(386,8670811988389188976703),(390,837757502091370631),(391,4501442453182267760666),(392,14564352151),(393,131953609867318),(396,136355214286967),(398,16980345017),(399,132504104665241),(400,4685796203007814641245713563271190),(402,53332488683552),(403,53332488618016),(404,53332220182560),(407,15771943051),(408,129208120270962),(409,106115422748829),(410,15436898419),(411,15705333875),(412,15705358563),(413,106663165255814),(417,132506654941329),(418,132506922918027),(420,549502383840256055),(422,1062978720179241074),(425,5111781274954066488362274646507576),(430,5608458770086332391440),(431,563014831989858363),(432,16443170982),(433,1139532215182966941),(435,1139547611030438076),(439,9298276038364058402992),(442,309520677413186298173245317202),(444,15704973435),(445,16712114290),(446,16980549746),(451,134154512908402),(454,819741454247182390),(455,139104933027954),(459,9335137989766931824828),(460,9298023783449416671265),(462,1135039063265132748),(464,136904701403248),(469,614088990242728314536968306744),(470,127005942538416),(471,2474746159650508610282520186388512),(472,594266230590103163276368527392),(473,623992508675402924424167866416),(474,508967238280806448),(475,1103448437078949944),(476,14832787611),(477,563017031416119388),(479,563017031416119356),(480,1017928977057505394),(481,8560036900521772703815),(482,842273746773524594),(487,16643973235),(489,136903292018802),(490,531483586009358398),(491,69517477811373728655401039),(492,16376160370),(493,101167351881842),(494,544999332425162777),(495,15168135282),(498,1085464276884332678),(499,67078129041467),(500,134155586928754),(501,136903694671986),(502,12685074598),(506,1135043461982658675),(511,1139544862250983538),(517,124259378307186),(519,292766414593564689),(520,16980476089),(521,508963937799503889),(522,8633607704034765561918),(523,1017916332539568242),(524,8892389116998617604290),(525,842274297670066290),(526,126456051916854),(527,842274297670320242),(528,136902151200944),(533,1139547610761625714),(534,4464621029226963460152),(535,139103388975218),(537,1597554),(538,819740901806399542),(539,63229301284926),(542,128655343706179),(544,1139547610493157490),(545,136903292051570),(546,15168323698),(547,139103389048946),(548,1139547609687883890),(550,130307833176253),(551,139104932823256),(554,9150422815860589289554),(555,1139547609419415666),(556,139103389016178),(557,136904365760626),(558,1139547610694869106),(559,72544035543945052127453272),(561,64878568759355),(565,6899911046513921441906),(566,9298181398442399359055),(567,4612235521361185693788),(568,76171476923422911161360416),(569,1121528813870399705),(570,9150639008438073278528),(571,15436013683),(572,4501550554418610970686),(573,544992736429408312),(574,139104932954328),(575,134155586707570),(576,15168151666),(577,124806851911818),(578,4243188036150669828125),(579,1139542662825082994),(580,1121515067021918378),(581,9298275991626827169852),(582,124804368777350),(583,1035908187906162790),(584,72544183072812711155384374),(585,136351656632435),(587,103366643630194),(588,1080944184179867760),(589,1121528813870317682),(590,4464548963385379913745),(591,702641815480746012),(593,1135043453391888462),(597,657604719695413264),(599,842273747041992818),(605,1139547610493419634),(606,136903694753906),(607,1058472917434712178),(621,70729244834935410900008992),(635,1058473471284396146),(639,8523238031951221866559),(641,436896997979717657),(647,549495785227149374),(650,127005405356167),(654,4243233072146943696958),(655,549504032638099518),(661,136351924822074),(667,136904768495730),(678,544999333566021687),(695,14094409842),(696,544988887400505376),(701,63779392569394),(707,4665256301877024656428058299318294),(715,6862913959078774038586),(716,9297843613625127403552),(723,842273745968218226),(730,6936818045460558168178),(735,15704481907),(738,41875550224940676516050266965926035488),(739,702640713217277984),(742,139102986444914),(743,1117024657037000736),(745,139102986150002),(746,16711958642),(748,508960089509019718),(749,16108011631),(750,121510599205058),(751,4464607518978239905862),(752,6715177828521785868336),(753,9150620950603217240134),(754,1139547609687351410),(755,9335043412525758087282),(756,76167935004428528421298208),(757,544971292731129894),(758,563003285842821152),(759,129208119910514),(760,837736055506984977),(761,129205166981262),(762,704545),(763,128658364096627),(764,1080949679992873053),(765,436897547668365329),(766,4243233078744013488178),(767,15704998011),(768,105562915332129),(769,15436030071),(770,8671010148971816534079),(771,16644882551),(772,136351656632407),(773,16644489335),(774,1139547609688113266),(775,1058472917166243954),(777,109962371203209),(778,1117024664487215270),(779,1085484072456175761),(780,114905475383328),(781,1139542662825123954),(782,16711630971),(783,1139543212648317130),(784,136903694426226),(785,80273610948694),(786,1139544862251368636),(787,129207784398986),(788,100615582826610),(789,16912957563),(791,4243161012903638130713),(792,80273610948698),(793,1134987379708313724),(794,864771402066083904),(795,80273610948704),(796,837749804301860922),(797,837755852756664378),(798,139104396075228),(799,131956629979247),(800,138555109113975),(801,35667554709024130031992854),(802,129208120131698),(803,819735405792378934),(804,1134992874514612256),(805,138550679928951),(806,127005875388566),(807,136351656386614),(808,1116998272918749241),(809,16643973216),(810,1121496924475826326),(811,1532043),(812,9150449853955188408377),(813,7084369446514778292320),(814,136351925067834),(815,138551351492671),(816,103366643826827),(817,136905372786883),(818,842267148361449568),(819,102814740168794),(820,16912220223),(821,15772115078),(822,105565330866239),(823,1080990362594361406),(824,9298280541963685781680),(825,136351656632416),(826,138550679429174),(827,132504104698040),(828,72542264341222964734050366),(829,138554169442367),(830,9298280537558256320614),(831,4501523518525920698394),(832,8486321996116502888510),(833,1116976276981907488),(835,76167934882819243250024472),(836,1116998272919207993),(837,129208052793483),(838,4612217503663067455550),(839,127558852591799),(840,127005875323022),(841,128655343607866),(842,138544975421518),(843,4612217506412718727230),(845,9335119983613819355194),(846,15503745190),(847,15435948118),(848,80273610948686),(849,102816149545099),(850,1117025214578606256),(851,1053969317538873459),(852,8523165968858887536755),(853,102816686727315),(854,132505715417264),(855,16912711773),(856,127005875069043),(857,74960115948913829874155542),(858,6494024117452704669832),(859,12550873242),(860,6973621448971180490896),(861,55616491349509745386061958),(862,626470506292930176150946930742),(864,4464548965035184226333),(865,571996609764109536384279568406),(866,16913350779),(867,36876480542149558088736794),(868,36876480659246447203901469),(869,1085497266260017296),(870,4501415417289308979229),(871,1139543212648317098),(872,614076294787898654870836068384),(873,35667554709024130099240998),(874,5131754199547896714633355968577568),(875,105563317993505),(876,1085497268072161446),(877,1116999922856960055),(878,36876591447815424003498039),(879,69520097334600588331769919),(880,139102986403957),(881,16980476124),(882,121502545149984),(883,83569393803297),(884,8670992131822111735862),(885,837755298503933984),(886,1080966171056357408),(887,75263602093200811555496081),(888,119303521927200),(889,569507428439228404984684601398),(890,5608373201693344792600),(891,5571448169104866164774),(892,436899197539844125),(893,7084252354570109820987),(894,131951596798041),(895,9150670557827942711496),(896,3800466176182080430105),(897,869297544634531894),(898,16712007896),(899,127008761053319),(901,436897547668422673),(902,544997684567400496),(903,55011880613501526771941424),(904,4353697344013394558998),(905,684627416971264024),(906,12953452704),(907,121502545084448),(908,9298240006268302876786),(909,1053928082161541213),(911,1053909390933622846),(912,9298023757610289201184),(913,436884901674221593),(914,14564253830),(915,1049405241550372920),(916,4464621031976145002513),(918,864793393505976353),(919,12282175635),(921,1053909390933573694),(922,4243165518152532975645),(923,127007620407462),(925,119303521828896),(928,62871485144761566481203340),(929,1121528813870252208),(930,4501523500381562552346),(931,85768349900827),(932,517946396499173398),(933,4464621029226963206169),(934,15704481888),(935,693638465322098830),(937,1139543212648046780),(938,127558852821192),(939,16107307089),(941,463919145969770518),(942,1139537162514776127),(943,544988887064903712),(945,544997684231815238),(946,1121528813870399688),(947,4612231007312976240665),(948,127008761258119),(949,127008157278374),(950,869298094524948647),(951,8597205120342633013318),(954,1121530462130856089),(955,85766269313049),(956,515044718053493116103726055562),(957,105563586494497),(958,1058452576872317062),(959,4243215057748501389391),(960,1058452577677959344),(961,16980345011),(962,1035933477881298977),(963,1139543212648005808),(965,1121530463808970968),(966,4612235510914348630090),(970,1085496716571312273),(972,35667370430758769427931215),(973,132506722107537),(974,12953321617),(977,139100771770507),(981,7158160950600647458954),(982,436899747295928352),(983,7969682573058819367047),(985,1116972981198831736),(986,1053922586415644778),(987,563003285842886688),(988,436896997308817433),(989,122408203798455938494070850),(992,138553901146214),(993,132505983885488),(995,4612122903329330561056),(997,4353827965996921970713),(999,4464548950739855573017),(1001,9150404801458388541468),(1002,596758433233301061579059953696),(1005,128655344140454),(1007,75264635322574957228515506),(1008,11812429963),(1009,990878239617589387),(1013,1116998272918601785),(1015,1139543212648317149),(1018,7158178958402154225798),(1019,134702725046426),(1020,16174817459),(1027,12550750362),(1028,136355079987412),(1029,4612194978516896579613),(1030,4464621029226963197977),(1032,35667112104275346087927833),(1035,563003285104230429),(1037,436897546594680849),(1038,1139544862318362829),(1039,12282151047),(1042,1121515617918664857),(1044,136905372664009),(1046,139104597278907),(1047,139104932823227),(1048,127008760971415),(1049,136905573990583),(1050,12550856861),(1053,1121523866068074647),(1054,8523238027003419541567),(1056,5050916748228279694518374927654944),(1057,7919394838),(1058,1117025214175879373),(1060,15772115098),(1062,436896998114123801),(1064,1139547061341741273),(1065,14832705692),(1069,138554169581664),(1070,6604483882421463040082),(1071,9039454100151123722290),(1072,517963990832963606),(1073,16108044399),(1074,517963990832963654),(1076,139104932790456),(1077,139104932823228),(1078,139104932954300),(1079,4501550550019692224574),(1082,8892375600152152965314),(1084,16712007869),(1085,136355549880537),(1086,56219330774669348005593143),(1089,116009685147786),(1090,481935193411149850),(1091,128655075172406),(1093,129205167079563),(1094,842261101517365390),(1095,563003285641371677),(1096,1116992773347090489),(1097,770174366729855055),(1099,129205167079578),(1100,1134986279256858705),(1101,4612231007314720849945),(1102,132502560841870),(1105,14564352146),(1107,1053944578527314058),(1109,132502292406414),(1110,129207784259722),(1111,10201538649),(1113,5132046383623117748109281030422668),(1114,4868253721004094989775513034883134),(1115,129205167063182),(1116,103366643761299),(1117,702640713217220636),(1118,128655746359360),(1121,508963937799643153),(1122,15704932475),(1124,15705071739),(1125,35667554925223303646330918),(1126,1053944578527420558),(1127,16443596987),(1129,864774697849143329),(1131,6272586602631016144947),(1135,1139544860371943580),(1137,139104060145843),(1138,100615448510550),(1139,100065759912075),(1140,873799495061913738),(1142,8855139765306268057628),(1143,36876480758343233071341630),(1144,1121530462466408600),(1146,1134960438317531168),(1148,1121528813870317752),(1149,508960090113040416),(1150,864793393238073377),(1151,12214788186),(1156,11812552859),(1157,864793393237540897),(1158,56825417187140972093505674),(1159,127008761233591),(1160,1121528813870227632),(1161,864791193677455376),(1162,74962256289195867029110840),(1165,5111761502065739877831240214904906),(1166,1135039612953886896),(1167,138548666654744),(1169,8854874054028369190944),(1170,13020315791),(1171,71031550081268931927408672),(1174,7158178974896976216202),(1177,4464621029227030569039),(1179,1135033558256771143),(1180,127008760971398),(1182,126456722677824),(1184,1035933479626129471),(1185,127005942538418),(1186,139100771729562),(1187,12550873258),(1188,136354877866095),(1190,128655075237994),(1191,139104932790425),(1193,14832787602),(1195,1121530463808970936),(1196,131947905556497),(1199,12416393279),(1202,4464643538427195088921),(1205,58035339248042366504976447),(1206,37783433413509929845137437),(1207,105565600006207),(1208,102265051127866),(1209,12483256440),(1210,14027415690),(1211,126456052449450),(1212,4353954082180255375410),(1214,1121530462466449560),(1215,3579078226248483471389),(1219,96767761891467),(1220,86321931640974),(1223,127005002678407),(1227,972865490711134344),(1228,1053928082161393692),(1229,106115422748825),(1230,1121528814205984944),(1233,139104932954299),(1234,1139544862318485692),(1235,4243192539750297198647),(1237,864776895597092923),(1241,76472675504782428916056208),(1242,139104932995265),(1243,1121515067424571552),(1245,8375339773454902059063),(1247,84122774093878),(1248,16644243545),(1249,103366643630227),(1250,864774697379110967),(1252,35667370430758768689668134),(1253,7969822190145430036616),(1255,436899197137412125),(1257,83569393999950),(1259,128653061865561),(1261,136904768413846),(1263,12617998483),(1264,292188609947429303471884066854),(1265,127555698098265),(1269,14564303000),(1270,4501537040870077489214),(1275,7181434955),(1277,12349530259),(1278,1053944579198402698),(1282,128655746261056),(1284,65288156192370657376477319),(1286,873799495061749898),(1287,106664910053514),(1288,896269657999597593),(1289,702645114417979425),(1290,4501523517975896342554),(1292,4464643543925894299718),(1293,1134986277444886544),(1294,1135039063265132714),(1295,63228361768982),(1296,517946396499173414),(1298,1053944579198607495),(1299,139101174431904),(1303,1117024664487215239),(1304,623985859804967667872587481233),(1308,12282175623),(1309,16174629009),(1310,1116986724087431259),(1311,1116979029653635192),(1313,12214788151),(1315,9039449596550288441400),(1316,974903),(1317,15571148995),(1320,129207784308875),(1321,1035911484024758359),(1322,4612231007314721300512),(1328,6789122481387425939592),(1330,15704383574),(1331,977344347165614102),(1334,127006009647254),(1336,689133765914607694),(1343,720660613043462279),(1347,15436529783),(1348,569508637475714972707143147578),(1349,105563585888289),(1351,1135035756072149085),(1358,864776896872423488),(1361,36574359938868021761269782),(1363,136355146326136),(1369,16643973198),(1371,9335174031757284933784),(1373,102264782938136),(1376,102266796204086),(1378,9150422813660022513722),(1379,1134990677303369817),(1380,139104932790455),(1385,16643973210),(1390,1080917242789150752),(1391,12483256398),(1393,1080947480969617497),(1395,837753100084912186),(1396,702645111263797276),(1400,1053944577587634200),(1402,1035913683047768091),(1403,1035891142656983127),(1405,15435948128),(1406,138553901154415),(1407,16174817440),(1408,138546787590233),(1410,1035896640617848925),(1412,15705358447),(1413,126456320450662),(1414,136355548889177),(1416,128655343706208),(1419,102816686727334),(1420,127006143873207),(1422,126456320352314),(1424,102814740168732),(1425,837749804301860987),(1427,131953878589552),(1429,56825306493165181198278796),(1433,47153494035810483368894497),(1434,977397131307974850),(1436,76171476761267485650124832),(1443,131947905630289),(1444,105562780581921),(1445,864770299802632225),(1446,1053921484755968033),(1447,702645110793838625),(1448,1053947876122378273),(1449,16711688349),(1450,571996609764109536384212213782),(1454,15704383578),(1455,126456723005504),(1456,1053895095537590298),(1458,5755821050194517671995),(1459,15704383584),(1461,864776896872398881),(1473,1080949679992610849),(1476,132504104698009),(1482,136355146301551),(1483,138554169589871),(1487,35667554893689309088047126),(1488,995407126267125842),(1490,66496823744058005491163275),(1492,1121528813870047398),(1500,864788442750910480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce0ab837f0c29 0x1d52134c2cb0581 0x564429837f06e2 0xa6604480fb018e) (w 0x936126837104dd 0x9343be809f0531 0xcfc3128233026e 0x2240a489088467)) (q (w 0x27f214cc00d013e 0x136a14dc0fb0fc2 0x45c39982e187aa 0xec0aa80ff0202) (w 0x1bc0a584010132 0xb64404826e85ff 0xf9407b8925132e 0xcfc17f8a3b02b2))) (q (q (w 0xb6614d83370e0e 0x38c399810905c1 0x5640a486b5006e 0xb6407e80f5016a) (w 0x1e1c3ed82990536 0x10440c882690466 0x63c18e8193030e 0x6dc04c803b03c6)) (q (w 0x2d6037814b0802 0x131c075847909b9 0x26401d8103016a 0x36c037814b0802) (w 0x12453840b5806a 0x16c4c48b2b0e9e 0x3742ee899681b7 0x63c0c880db01f2)))) (q (q (q (w 0xd8c016805b0aaa 0x15c40808b491516 0x2642bf8555060e 0xb60a58589063a) (w 0xb2075c6c909d1 0xd405a84cd03a6 0xc1c18e86ae805b 0xd433f8732806b)) (q (w 0x124c06180cb0286 0x74c35b8947003a 0x2d64af803b038a 0x40e32681e90d21) (w 0x30c06580350601 0x133c15d803b0d6e 0xb601680b509a2 0x1edc17288f91381))) (q (q (w 0x29c26f88ef09b2 0x133c26884d30076 0x29e1728868806b 0x130205ac3ef156d) (w 0x7bc0d080c3061e 0xc9418387828323 0xec05a89c10322 0x133c26882bb09a6)) (q (w 0x26415784cd006a 0xabc34140b5805a 0xc920c8c4d30616 0x13041858191014e) (w 0x134401a80b5041a 0x26415784d3099a 0x1e6c2e84035805a 0x20bc15188990cfa))))) (q (q (q (q (w 0xc1c18488fb0652 0xcda053c33f064a 0x23e41b284730042 0x16cc05385a48043) (w 0x29c32d40b58042 0x7420080990076 0x29e05a83a3058e 0x2d405388fb0b3d)) (q (w 0x4743778038814f 0x2d60b082c88073 0x6462a185a50962 0x19f20f1c3ef0cbd) (w 0x64416b83ef0bda 0xec20083590eae 0x16ca0f1c1e3003a 0x78c2598545016a))) (q (q (w 0x10a41ac80390eae 0xcfc05382e5084e 0x29e01082c70132 0x2d60f288cf10c5) (w 0x4b405a83ef0b15 0x2d439d8426816b 0x2d62be840112b2 0x82c4d1839506cd)) (q (w 0xe4172882511ea 0x15542bf80b5095a 0xb1c00e8021014e 0x82c37284528043) (w 0x16241748353148e 0x100404c857f0fd6 0x9cc17b40a7803a 0x3c407c80b70176)))) (q (q (q (w 0x6340cc83f3128a 0x172410c83d4816b 0xc94174864f0b52 0x29c00e84010132) (w 0x10520f1c2c70042 0xc1c0f1859f0cda 0x26410580b508a6 0x84053801d0802)) (q (w 0x295431940b5858e 0x78e31887b30c6e 0x2dc05f809705ed 0x15244b685c883d3) (w 0x1ccc1ea85cb09e6 0x640f481170d5e 0x28c09b876906ae 0xcdc00e84010076))) (q (q (w 0x7a616380990cbe 0xb043a783e5011d 0x201c044814f02aa 0x34404f808d02ee) (w 0x740f4893903c6 0xb1c01080a70cae 0x17ca047c0b5066e 0x3ec0688013026e)) (q (w 0x23c0328143100e 0x17cc19b408f8cae 0x29e02f8a2f026e 0x189c24680d1100d) (w 0x82c24540b58286 0x22e4104875f03ea 0x16c0aa80510eae 0x6a413341e9803a)))))) (q (q (q (q (q (w 0x934009809f03d2 0x29c05a83370c2a 0x7419f8021011e 0x18da010c2c70cae) (w 0x2234350849911de 0x404019803b0cae 0x82445c408f803a 0x16c0aa86010212)) (q (w 0x23e04c8137011e 0x25c17288df0181 0x2fc06581e70332 0x6407f813f016e) (w 0xd5c418893902ba 0x26419b808f003e 0x8408082c7003a 0x55c02d816a811f))) (q (q (w 0x23c0a180990be6 0x25c09b80b4812f 0x422047c657011e 0x25e0a18a3b01c2) (w 0x28ec08480cb100d 0x28c05487b4814f 0x180402680ff01b6 0x39c0718177052a)) (q (w 0x1fdc04982090336 0x13608080330196 0x199405acb330c69 0x16c0b3888d0e0e) (w 0xcdc053804d0212 0x84080808f012e 0xb1c00e84010cae 0xb404c803b006a)))) (q (q (q (w 0xd637b80fe8043 0x1360a584010536 0x23e3ca822b0ef1 0x22ac097804d00aa) (w 0x5bc02d81670686 0x40404c872d0212 0x198c36d86d2809b 0x100402a877d0c72)) (q (w 0x145404c896f0296 0x16c455812f02ce 0x19640b4853a812f 0x26c45981a702de) (w 0x3fc00780490fc6 0xcdc14d81490eca 0x22ac4c4812f012e 0x100402d81670686))) (q (q (w 0x13404981010296 0x3e04c896f00da 0x53c3e1844d0d95 0xdc49c80e501c6) (w 0xcdc0a480070192 0x18dc08a8634814f 0x4dc0aa89890956 0x1b6401780b68183)) (q (w 0x24e4009837f013e 0x2d2a06dc69d028a 0x5a601d83990cfe 0x15140bbc6510441) (w 0xfd40cd81f502d2 0x641aa836510a2 0x2dc05d815f0186 0x28c0c2815b01fe))))) (q (q (q (q (w 0x30406d800900be 0x24c00780a7028a 0x52c080806d009a 0x26401682c712de) (w 0x5441f2400f8042 0x6607f80b700be 0x6404f80a30025 0x30c3a381170126)) (q (w 0x158429785130e8a 0x660a2813f0076 0x904331861f03c5 0x27c051848d0026) (w 0x3143a2404d828a 0x191c31c8631093e 0x18f427d40a78076 0x2f417281df0f6e))) (q (q (w 0x26ec49c40db87ca 0x31406d814f02d3 0x6164b8859681b7 0x3c026801901b6) (w 0x45c053808d0022 0xb4163813f028a 0x13b2007c0210296 0x3c2a1852d0506)) (q (w 0x8409f80990076 0x314270400f822e 0x8400785110a0a 0x3e08b802d058e) (w 0xec242874509c1 0x29e4b88300809b 0x52c01d82bb009a 0x1d14296404d822e)))) (q (q (q (w 0xec007804d0a22 0xb4163813f0032 0x273c00c400f8042 0xb1c0b580070292) (w 0x56c08e82bb005a 0x840a5805f026e 0x1c5c31e404d8132 0x139445d87c709f6)) (q (w 0x45c080815f009a 0x5ac00381490032 0x17c09b815b023a 0xb401082c70132) (w 0x640c285288033 0x13b200cc021022e 0x150c29684b1081e 0x26408e81170032))) (q (q (w 0x4dc0ad815f0042 0xd640c8401980be 0x16a4172842911f2 0xa9c5a5875f0652) (w 0x2624047404d8962 0x59c1a18a3b001a 0xe8c5ae85a5012e 0xb416385110042)) (q (w 0x16c08e857d015e 0x84296803b0692 0x2bc01682c70a22 0x840a5859f009a) (w 0x15f404c80af005a 0x14d44e784f4809b 0x1a4c38d8734811f 0x840a5800f09e6))))))) (q (q (q (q (q (q (w 0x2bc00c8117009a 0x1b342a5400f874e 0xe8c007853509ea 0x2bc01080990076) (w 0x3e09f8117009a 0x14fc29480eb0a19 0xb1c04c803b001e 0x2bc010804d005a)) (q (w 0x10dc0a5400f822e 0x26401682c712de 0x3e00780af0042 0x14bc28987470e89) (w 0x4fc00780198076 0x2bc010802d058e 0x1064214400f822e 0x18f42f5834b09f2))) (q (q (w 0xe9c0b584f30d9e 0x5bc3e384fb021e 0x138c27284e709c2 0x10044b7803b09d2) (w 0x25e0af812f0296 0x1bc406dc8f902d5 0x56415d86c108aa 0xb1c04bc0970616)) (q (w 0x840a58099005a 0x45c080804d015e 0x3dc007815902ba 0x61620784ee81d7) (w 0x3ac2a2852f0966 0x45c007815902be 0x2bc010809901ee 0x16cc1ac8412801f)))) (q (q (q (w 0xf441f08957084a 0x12cc2bf815f0076 0x5bc15d840102ee 0x3ae0af85450a26) (w 0x6ac0b589a50b61 0xec42f84510712 0x26ec28941778afe 0x84297814b009a)) (q (w 0x646057802d058e 0x2d8404983071365 0x5dc0ed816b0d9e 0x5bc15d84010322) (w 0x7d40af84b3030a 0x3c07581f90b72 0xb1c289854512de 0x52c026852f005a))) (q (q (w 0x3ae04c80af0042 0xa9c13780df0741 0x5de19f86a10026 0x4dc0bb80c90069) (w 0x25bc0ae8989025e 0x100404c802d058e 0x3c05780210296 0x5aa0bbc0eb02be)) (q (w 0xb020c2c18d12ae 0x27c0458089012a 0x25624689388113 0x64602f805d02a6) (w 0x57407f812f0ded 0x10044b780890322 0xb1c0c2800f0296 0x264057802d0042))))) (q (q (q (q (w 0x5dc09b84aa8113 0x3ec06480c702ba 0x25c0ae40898112 0x8401682c70296) (w 0x424075804d015e 0x54c0b440978132 0x52c026830d012e 0x25e00780af0042)) (q (w 0x2ec05b876b005d 0x3f40a981910116 0x17ac31a415380be 0x4dc01a80c9147e) (w 0x54c0ae8989025e 0x25bc0b780970112 0x100404c802d058e 0x3c05780210296))) (q (q (w 0x1acc0678428806b 0x4dc1c680ff0136 0x52c04c815302ba 0x7c4007804d0042) (w 0x1c3c057802d058e 0xb1c04c80350a0e 0x3ac0af80af005a 0x115437888f8806b)) (q (w 0x25c41d186c10a6a 0x25bc01d810f09c6 0x45429482bb0802 0x14aa044c523094e) (w 0x52c43082e501b6 0x4c06480ff0136 0x54c0ae8989026e 0x3ac01a85270112)))) (q (q (q (w 0x26401682c70296 0x3c02680af0042 0x1a743548012806b 0x1b8c1c8816a812f) (w 0x52418383090a76 0x3fc0618301000e 0x2244c480970146 0xb1c04c803b0a5e)) (q (w 0x52c02682bb005a 0x53c00780af0042 0x2ea044c03502a2 0x1d140f840cf8126) (w 0x1dc06780d481b7 0x30c02080db0176 0xb4163803b01fe 0x54409f80af0042))) (q (q (w 0x27c0518096819f 0xd40a78089019e 0x1cc0174035801e 0x24c4e580e301ca) (w 0x5bc190402f806e 0x25bc01789bf091a 0x100404c802d058e 0x840a5804d0576)) (q (w 0x27c04d800f015e 0x1382017c0a301f2 0x25bc00c89cf0c86 0x1ce09f82bb0802) (w 0x2265b382e91729 0xe435984010c85 0x25bc5338073005e 0x26c026814b0132)))))) (q (q (q (q (q (w 0x2bc01682c70042 0x27c0518097025e 0x1a344a7853a805f 0x1a4c43082e50a56) (w 0xbc2978639028a 0x25bc04d809f0146 0x100404c802d058e 0x2bc010814b009a)) (q (w 0x2fc00a8274805f 0xe4214800f006a 0x115200ac0af005a 0x4c045801905d2) (w 0x2fc13a826f130e 0xcfc00780350176 0x13415d802d058e 0x4fc05780210296))) (q (q (w 0x2fa00ac02f002a 0x56c01a811d0052 0x2bc016805f026e 0x25e3a2863880e7) (w 0x1dc06a80cf871a 0x1d3c05d80c30082 0x4fc01d811d00b6 0x4242e3801880ef)) (q (w 0x9bc009808b0033 0x2ec05f898704ea 0xcfc0078035002a 0x8404c802d058e) (w 0xbc039813f015e 0xb1c010807300ee 0x5601780af005a 0x25c0638745014d)))) (q (q (q (w 0xaec01d80c30082 0x9d41aa4073827e 0x22c02d8155016e 0x1baa03bc1171312) (w 0x16c3a7408b8e5a 0x25c09f8018812f 0x5417281f100e6 0xb4163814b009a)) (q (w 0xbc04c80af0042 0x261c03b848c8033 0x3fc0aa801f0032 0x1cc04b800f006a) (w 0x134010814b0e4a 0xb1c00a81f1005e 0xc32007c0af005a 0xd408e802914c2))) (q (q (w 0x3c02f813702b6 0x2bc010802d005e 0x5602f898e801f 0x126413782a501bd) (w 0x32400986a10c6e 0x1b1c27740199312 0x7e2a2852f0a26 0x23c1d18b650a51)) (q (w 0x30c00c801f0436 0xaec4b7803b0e9e 0x143446b87108033 0xe8c047402f8a52) (w 0x52c15d896f0436 0x1de3a3801e80e7 0xec01780730a5e 0x392017c14b0802))))) (q (q (q (q (w 0x18c00980471742 0x299c01c89cb049a 0x4740a582bb0076 0xbc049815902ce) (w 0x6404d809f01f2 0x4bc0af803502ce 0xb1c19f815d02b2 0x52c0268099005a)) (q (w 0x3c00a80af0042 0x1ae4049890c8033 0x3f40ab80fb00ba 0x7a017c05b01ee) (w 0x13a200fc0c5139e 0x95200fc01f11da 0x1ab417b86631222 0xb9416a808b003e))) (q (q (w 0xe60a582bb0076 0x9d4137808d0025 0xbc0848039017e 0x3dc07e80350d76) (w 0x5400c805d00b6 0x84163804d001e 0x26419f80af005a 0x8601d80768033)) (q (w 0x84574830b0761 0xaec4b7803b003e 0x2b9c376401f803a 0xe8c21b40218a5e) (w 0x8400f857d0b4a 0x85a00fc96f003a 0xb600e89c106ca 0x15fa017c0910039)))) (q (q (q (w 0x6dc4f1403593a6 0x584461822706b2 0x11e1ae84b28073 0xeb401e81870369) (w 0xf609a869d026a 0xcc07b80f509fd 0xe4263404d92de 0xd402382eb15c6)) (q (w 0x11e00e86d7005a 0x1292031c70b0941 0x18c38584b10c5e 0xaec3e54063803a) (w 0x18c2be84cd0a1a 0x100400c86d7008e 0x26401e804d003a 0xb401c86fc808f))) (q (q (w 0x15142bf84b3005e 0x6436b804d008e 0x1e2a016c03d0132 0x5ac01cc8f90326) (w 0x6404c82e51382 0x2b742c7403d805a 0x26401e80190dae 0x4d41e180b0808f)) (q (w 0x134c0178359044e 0x23ec164859f0a8a 0x16ca031c4010dae 0x18c01340738652) (w 0x1b5c3ab804700e6 0xb40af80990032 0x4e43534027807a 0x16240e08353134a)))))))) (q (q (q (q (q (q (q (w 0x4d45d483ed06c2 0x133404c853f0afe 0x213428640478032 0x15fc26682bb008e) (w 0x9c01e80190afa 0x6ec34340478802 0x255c0f889c507de 0x89c0db868911f2)) (q (w 0x12a4153850280c7 0x1b5c0178063098e 0x1a7435888e8805f 0xbc0508303026a) (w 0x26400c86d7008e 0xb4013803d02be 0x19343308a0e804f 0x52c09a817107da))) (q (q (w 0x9e0138559003a 0x29b405584831271 0x4d4197869d11d2 0x1af40b5402f8bee) (w 0x3d40b9883d02ba 0x197c0f581b901ee 0x9c10c802f12de 0x4a2013c099005a)) (q (w 0x4640b3820b06ce 0x197c0dc804d0c0a 0x6404c821912de 0x189a016c02700b6) (w 0x4a01ec19f091a 0xd9c5178047849a 0x82c4ef803d066e 0x9c0b3833f0cae)))) (q (q (q (w 0x136133801c807b 0x18e0808119003d 0x37200fc77b003d 0x1b8c1b187370056) (w 0x4dc00a8a2f06fe 0x16c126804d0026 0x59c00f80c70192 0xcfc04c8019004e)) (q (w 0x12341bf80148057 0x1a741258362809b 0x114402688ad029e 0xac1b383ef10d6) (w 0x7c10a80c9018e 0x26401e806301fe 0x59c02d802d0032 0x1d041ab402b804e))) (q (q (w 0xa041ce814f0096 0x8201ec167143a 0x178429040219216 0x5409f87450a0e) (w 0x13604c803b091a 0x191c38981bb1441 0x364453812f026e 0x31c010804d007a)) (q (w 0x3fc06180cb0192 0x7400c80990232 0x9c0b3815f00b6 0xe8c34b404d8056) (w 0x15142bf85b30b72 0x1343bd86af0762 0x6404c81670056 0xb400e8401004e))))) (q (q (q (q (w 0x13635785c48057 0x82c4ef8367008d 0x7c35188b7009a 0x16c0ac813f0ef6) (w 0x32c06380ce808f 0x46407f89870186 0x16c0ac813f0076 0x1a24510808a809b)) (q (w 0x21d438240639382 0xd94115839b063a 0xbec3a1899d05a6 0x22a039c34302b2) (w 0x4bc4e08063086a 0x1454026805b02b6 0x26400c80270056 0x1ce331807280c7))) (q (q (w 0x22dc19b83ab0ea9 0x1cc4e0868900c6 0x145402680470686 0xec19f802d0056) (w 0x7420080190132 0x184a015c02700b6 0x1ac148804f049e 0x20c2016c51502b6)) (q (w 0x53c0a18047866e 0xb40b3801f100e 0x3d4013805b0132 0x6401588e701f2) (w 0xb60708046803f 0x21842be88d31245 0x11e00e82e5143e 0x270434487490625)))) (q (q (q (w 0x27143a4404d8042 0xbac189404f934e 0xd7a027c04f0986 0x15fc2d985b90746) (w 0x13423e804f0a8a 0x1004195837f008e 0x21aa027c021003a 0x1ce10a806386c6)) (q (w 0x13c30a803d0496 0x1a740ae802d0292 0x239c07a809b0132 0x16c00f80190056) (w 0x1c12016c02702ce 0xd8c1b48047808e 0x1de10a83ef08a6 0xeca023c34b008d))) (q (q (w 0x218c1ac86790c86 0x1dc023803d1076 0x26c00e84010076 0x44097816702be) (w 0x840268137015a 0xb40a7880712de 0x9c02d809902ce 0xac07c80f50136)) (q (w 0x66a010c01f0032 0xe0410a80e70896 0x3e404d804f073a 0x12c13d807f00ea) (w 0x7c03e814900d6 0x56407a8515015a 0x239c013805b0042 0x26400c81d70056)))))) (q (q (q (q (q (w 0x5641a1825e805b 0xda4031403d82b6 0xb41ce883b042a 0x1f40a4803d009e) (w 0x2b403580110096 0x7c010851502b2 0xac04d80f511ce 0x9c00c809900b6)) (q (w 0x25200fc02f0023 0x1a8200ac143002a 0x199c50a87b504f2 0x862df80c301a2) (w 0x1e02013c8fb0259 0x1274253402b80ca 0xb608081210a5e 0xbe0ff86fb0aa1))) (q (q (w 0xf60de82e9075d 0x175a023c1231749 0x7fc291404b9602 0x1a42a2402f805e) (w 0x13e315810e809b 0x96a031c3e30a99 0x4bc1a781a702da 0x2aec018891e80d3)) (q (w 0x1d601d868080d7 0x144c524806f0e3d 0x29241f34077824e 0x1dc297407d8a26) (w 0x19c409d40779622 0x144a03fc127136a 0x1c7a045c1271486 0x22e045885b0cd2)))) (q (q (q (w 0x1de045803100ed 0x246a045c4630b3d 0x1d3438f408d8656 0x1024018866d08ba) (w 0x144a047c513003a 0x954132826b0d1e 0x158421182d10b1e 0xa4c037874d071e)) (q (w 0x98a048c4490856 0x2d9c297809106ca 0x25621d855a8123 0x624264809d05dd) (w 0x2661fe823b0aae 0x2642b989b50541 0xe9c2a9409986e6 0x1bc1b9843d021e))) (q (q (w 0x26604c85251492 0x25405484090aad 0x2662a980990432 0x8140af81f50f0d) (w 0x1b72053c1bd044e 0x2b611d823d0872 0x8dc2ea8a190ae5 0x29242ab855f0476)) (q (w 0x7c04c85690662 0x8ec11c878c8133 0x8ec11b8a188163 0x15942038842816f) (w 0x18842b940bb8132 0xb74172855f05d2 0x27426482370476 0x159420385570176))))) (q (q (q (q (w 0x1a2c31340bb8132 0x2b429240c5866a 0x1594203819d018a 0xeda056c0bb0132) (w 0x9b41bb40bb86b2 0x8e411b8341053a 0x101c04a83a5047a 0x2b42b480990aca)) (q (w 0x17642af40958aa6 0x15b42a98239046e 0x1c6204ac0950133 0xb72056c331088e) (w 0x157a062c23b046e 0x2c62bb84310162 0x33e2ad83650976 0x155c1fd80b70abd))) (q (q (w 0x1932067c0cf0ae6 0xfec06240d582ea 0x15cc06782e50aae 0x33e04a85090452) (w 0x132205bc405016d 0x142417282eb0eea 0x15cc1c78005012a 0x158c1248237016e)) (q (w 0x91c001800109fa 0x33c2b284050ab6 0xe20583e88003 0x2c42af80010aad) (w 0x312000c0990ab6 0x1600085570802 0x29432a803b10b9 0xba417585730992)))) (q (q (q (w 0x142411d823d000a 0x42ab8401012a 0xc42a240018abe 0x19446440058b72) (w 0x10401b8b2a812b 0x10610489c2806f 0xf1a04cc209092d 0xfc412a40b18c2e)) (q (w 0x31609d85f2816f 0x14d2045c08b0a5d 0x131429c8531101a 0x33e037852f0a0a) (w 0xdac45182bf04a9 0x63c43c856f084e 0x87414b40d986f6 0x3ec0be801281b7))) (q (q (w 0x19445b814300be 0x192c3db851281bb 0x1ee206fc01d0812 0x222c19c40e1926e) (w 0xf6c042817f08d6 0x18ac01d83de81c7 0x16e4070859c81cb 0x39401d86c50662)) (q (w 0x13dc05d825a81c3 0x5b409788c50662 0x2ee1fe81a3034a 0xc94194830b168d) (w 0x39e33982f881cb 0x169400f877f0b79 0x257c18f40eb8b0a 0x4b4016871481ef))))))) (q (q (q (q (q (q (w 0x3dc562853902ca 0x1bc297806f136a 0x3c424b402d81da 0x1084015836f003e) (w 0xb401980310406 0x129a015c12702ca 0x4b40af81630826 0xb6015806f0a6a)) (q (w 0xd6c1c4886d0a71 0x129c154802d076a 0x4b4234815f02c6 0x844015806f0a6a) (w 0xb6018801f0eba 0x8bc4af81d1019d 0xac108801f005a 0x289a016c1270062))) (q (q (w 0xca2067c95f023e 0x484297875715ce 0xb3207bc02b0202 0x46601680fd824e) (w 0x4b4013880b15d1 0x12e437e881a804f 0x48c01385e88247 0xb4015812d00ee)) (q (w 0x46c08f81210202 0x9e09381190066 0x9c14f801f0669 0x9e08c802d0056) (w 0x9c056859900ed 0x1d5c018811f0202 0x7401981210056 0x205c563402d824e)))) (q (q (q (w 0x47c080832915d2 0xac3ab80310236 0xce09380330242 0xc40e4805f0cd5) (w 0x2b40198076815b 0x1bc07b402d805a 0xb407e4033805a 0x1dc067803280ef)) (q (w 0xcc41be847e8067 0x141415a801c815b 0x1bc2978ae7098a 0xb40938077019e) (w 0x1d74056861a805b 0x289c013802b005a 0x2212013c0770066 0xaec544402b8576))) (q (q (w 0x228c1e9802d803e 0x71c4fd82e50a5a 0x52c09684671592 0x9c10c806f0a0a) (w 0x138c396897e8067 0x1de013806f0a5e 0x32406381330f55 0x149c07c80770c76)) (q (w 0x3b4019852b0a5a 0x1bc01382190a0a 0x3fc04d875a80ef 0x17c4253805b00ee) (w 0xcc29585390306 0x9c037814b01da 0xe1c1dc831c80ef 0x2b61be81750362))))) (q (q (q (q (w 0x1de03780770a61 0xfb42298953070d 0x4d40c0837d02ea 0x1bc2828077019f) (w 0x1de07680270432 0x1da07bc7ef0c79 0x3b4019852b005a 0x4b4233814b0a5a)) (q (w 0x1b7c296402d80de 0x1bc295403380de 0x1dc56480ec80ef 0x14140a5803305ca) (w 0xce03780270432 0xcc03bc1750361 0x9c10c806f0a0a 0x14140e3802d01ea))) (q (q (w 0x3f603780270432 0x10441ad869b0671 0x14140db847b08b2 0xcc29880270432) (w 0x3b403b806f0a72 0xcc01680f50a56 0x3f401382190a0a 0x3d406a403380de)) (q (w 0xb410c806f0a0a 0xcc00f80270066 0xce0bf8942805b 0x4d42fb832f0029) (w 0xb4019802d0d56 0x17f415d855c802b 0x1940b6817f0f6a 0x6c400585590ace)))) (q (q (q (w 0x1aac00a81f3125a 0x27841e0400b805a 0x220c472848f0f6a 0x1aac096846908ce) (w 0x225c19c812f0156 0x5400581ad005a 0x24dc46585c28067 0x11a423380610b3a)) (q (w 0x16844f0858c80c3 0x1e8c257867b00c2 0x119c44b80330282 0x54016812d08d2) (w 0x5600581ad025e 0xf0415d88850ad5 0x220c4728a0d0c4e 0x30c06986670906))) (q (q (w 0x2ac01686ab002a 0x2c5c016400b8016 0x2e7c042400b8016 0x26c05584830cce) (w 0xb4069812d08ce 0xb40698020802b 0x2c4af89d68043 0x964061802b10ca)) (q (w 0x34c19f83350c4e 0x167a015c12d005a 0x2c4af84d105d6 0x186194859e8067) (w 0xa9c5a388ab0961 0x17c030859f025a 0xac5a780330266 0x60c19a86270042)))))) (q (q (q (q (q (w 0x32c069800b12be 0x8619f8027005a 0x54010817f12d5 0x16ba00ac02d004e) (w 0x1684278810512fe 0x2ac02f810309aa 0x32c005895f0306 0x123a010c027005a)) (q (w 0xb406880d3003e 0x840818a528057 0xb401580ab00be 0x5600a800b12be) (w 0x5fc042848312d5 0x9c01680d3002a 0x4b4449815c802b 0xf142ca8593065a))) (q (q (w 0x17c09983050206 0x5431188e50b1a 0x5601680d301a2 0x5400586b70059) (w 0x5610584968017 0x6e4016867501e2 0x8601382190016 0x9c00582190c9d)) (q (w 0x28ec35e84468057 0xca428d82a71226 0xac036833911f6 0x6e407888490cda) (w 0x1444096802d0cea 0xae00580270432 0xae015801f0041 0x8400f877f1281)))) (q (q (q (w 0x2c288801d025a 0x130a010c0270432 0xb9433682eb129e 0x7433a802b0042) (w 0x2e01382190016 0xf844bc40218a3a 0x14c40e9816f084e 0x16ec2e0868b0c4e)) (q (w 0x100400f833509aa 0xba4172851f003a 0xec010840105d6 0x145a010c00b003a) (w 0xec20080210a3e 0x86005801d003e 0x1222013c00b0a1d 0xae1478143128e))) (q (q (w 0x3e400b8947017d 0x212406285f301e2 0x2a9c02884dd147a 0xb9401389730056) (w 0xcfc00e82eb05d2 0xae08b8470802f 0xb61f08201043d 0x96c1f4802504a1)) (q (w 0xf7c2958287005a 0x7417485750662 0x2c17480ee804b 0x182c2a78025172a) (w 0x8400e82e90b82 0xe44314025802e 0xb6c24d8490805b 0xce00e82e50812))))) (q (q (q (q (w 0x43a028c00b07a9 0xa3c172802d0066 0xb601080250016 0xb454380510b75) (w 0x188426a402d802e 0x5c012802d01ae 0x7417282eb0042 0x17543b78704802f)) (q (w 0x96400e85130812 0x7406b8afb0b5e 0xce41bd82f08043 0x96c1b3808c804b) (w 0x126c2138187031e 0x942d8828f06f6 0x845b385b104f2 0x96005810e8043))) (q (q (w 0x224204802d8e9a 0x186005826a8067 0x28ec0af870d1619 0x9f43dd406582b2) (w 0xcac0958045092a 0x39a037c00106e6 0x1c40c68167085e 0x114129828b07d2)) (q (w 0x16c08e83df050a 0x4bc4558b0c808b 0x16bc12c83470ec6 0x1bc022833115f6) (w 0x7428984090b5a 0x11602d89c10b6e 0xcc41bf80650b5d 0x1961c4805b0b6e)))) (q (q (q (w 0x1be29582ad00f9 0xe4c12a82bf0ef9 0x2c34322834302ce 0x158457d83a3050e) (w 0x11403283df00de 0x11600e85130066 0x144c1ef82ad04d5 0xb0a032c00b003a)) (q (w 0x56400683bd04a2 0x64c1f44071915a 0xf9415f807b017a 0x5140a786371106) (w 0x183c586864500e2 0x19457d83a3050e 0xcc02289c105ca 0xf9a032c01d0a26))) (q (q (w 0x22b40aa860f15f6 0xab4204805f00ba 0x53c1e3405f87be 0xe8c143860f161a) (w 0xe0c142806f15f6 0xf7c295805f00ca 0x17e00e85130066 0x2c0a182ad021d)) (q (w 0x178c37f8b0c80cb 0x1be4ba827b049e 0x2bec03780650709 0x7f2032c5af04b2) (w 0x10341dd83bf04fe 0x421885df0262 0xe443948b0c80df 0x1941c4806f0096))))))))) (q (q (q (q (q (q (q (q (w 0x2bec34585af04b2 0x12cc02f832b0662 0xbb41738033008a 0x151417280210b6e) (w 0x144c20485ad0a02 0x43a010c01d002e 0x8400f803b15f6 0x7400b85130812)) (q (w 0x195c31340178016 0xcb429485830043 0x16042bd83cd02de 0xaec00f83350076) (w 0xce00e850d0812 0xd2022c6210b11 0x15fc174858903a6 0xdd42c1404b803a))) (q (q (w 0x1a2c313887c80bf 0x15fc2c5869500be 0x7415d850d0812 0xca02fc01f066a) (w 0x114025842707c2 0xd42bf82e90b12 0x5e00e82e5002e 0x15f400f851f0b41)) (q (w 0x188400588ff0076 0xba417585a909a2 0xb9400e80170b3e 0xce30e8024802f) (w 0xaac237833d0589 0x98424d86fd0716 0xb944eb88af1382 0x2843738325064e)))) (q (q (q (w 0x600083090862 0x164a022c00b03c9 0xea44e9404b94a6 0x2c22032c04b008a) (w 0x5a037c3350042 0x2bd4109804b024a 0x164c456813f0e8a 0x14c401d85170d16)) (q (w 0x3dc57e830900de 0x168419a8b090bb6 0x1d6005807480df 0x152a03bc00b0345) (w 0x2c337407b82c6 0x22601d802480fb 0x812046c1350301 0x2c0d3409b8016))) (q (q (w 0x2f600589ec8157 0x1f3a05fc00b0fa9 0x2c36140c38016 0x2a600580a8818b) (w 0x11e206ac00b075d 0x2c45a40ed8016 0x3d60058b5481df 0x21ba07ec00b0435)) (q (w 0x2c49341038016 0x43e0058586820b 0xf2034c00b00d1 0x2c399403d8016) (w 0x3a600580e88233 0x1b42053c00b014d 0x2c02741218016 0x2e00580ba809f))))) (q (q (q (q (w 0x12ba05dc0d30fe9 0x218c01240d38196 0x2e00580248247 0x2592094c211040d) (w 0xfe4551412b87f6 0x4c600f80d6825b 0xffa09cca250fb5 0xfec01e415186fa)) (q (w 0x2ee00380ba807b 0xf220a9c6090049 0x55e19482a30e4e 0x228a0acc28f0049) (w 0xfac1e981c7010e 0x56e09a8ba8810f 0x16742008afd0049 0x56e0ad80870076))) (q (q (w 0x169c06881330c65 0x14ec1e2817f1116 0x19045cb802482c3 0x5a629d817f118a) (w 0x5a4445848302c1 0x58629d817f082e 0x5fc20d85b50361 0x70c06185d682d3)) (q (w 0x38c05281f509be 0x5fc20f81b102d2 0x16e404281270aa2 0x30c0e381608187) (w 0x176c02740c383b2 0x5ce1d4802482d3 0x2f40bbcaff09b1 0x1b426e83fd0202)))) (q (q (q (w 0x7ea0bec91f055e 0x2bfc25c41818662 0x40436b84ad0746 0x1912057c111015e) (w 0x18d407f80810022 0x8c02a85150676 0x1c545028b5f0a7a 0x2bc089810100b6)) (q (w 0x8e0b3807a8023 0x8c008871509c9 0x44c08381010746 0x1e7429f4011815e) (w 0x44c08080af0022 0x8e1d1853e8023 0x49426683a302ed 0x1a841d1849880ab))) (q (q (w 0x44080805480f7 0x1540e78a1280ab 0x20602a8a13063e 0x2be25c83a30959) (w 0xe8c27441118102 0x204088810b09ea 0x8c2a5405580aa 0x8c08a80ae8047)) (q (w 0x554307408180aa 0x12ac4c48019097e 0xd340388644815f 0x1740a280190662) (w 0x2bc00c828680e3 0xea425b84b500e2 0xabc0848b49074e 0x2be04080550022)))))) (q (q (q (q (q (w 0x24e2088c01f0661 0x6425f80c1050e 0x2814088810900e2 0x204057811516be) (w 0x1560088055055e 0xd0c198827704a9 0x145400c801302f6 0x28ec0b381450f2a)) (q (w 0x20a011c53d0046 0x20604f80970032 0x4c121801f0c89 0x20e1578081068a) (w 0x4404181670a29 0xe8c545408380aa 0x21ec27b40af9706 0x4dc3d7801901ae))) (q (q (w 0x254c32240c18146 0x30403d87e30032 0x20c04080af0126 0x4415780550046) (w 0x118418482128047 0x20e219801280f7 0x2ac04e800f0995 0x4c0b78403025e)) (q (w 0x3c11f8356801f 0x191c0418013091a 0x3e0a5819d0c72 0x1234007890f0a15) (w 0x243a007c013047e 0x20e009848d047e 0xe24055c1ab0aa9 0x123400f842e815f)))) (q (q (q (w 0x4fc05788e28183 0x50c3da80c10c62 0x2be00780130416 0x30611a84210499) (w 0x18e2ba86db00c5 0x18c1d0838b0155 0xcfc24683df0182 0xd5c1ac814f0f6a)) (q (w 0x123409f81431496 0x191c0078013047e 0x2bc31986310106 0x123c0b986a0801f) (w 0x2545914063801e 0x18e00980630107 0x25632384070049 0x25409380b50ac1))) (q (q (w 0x1a841d480130106 0x188a041c00f091e 0x3c2478063080a 0x15f41d185a4801f) (w 0x2bf41d48b0480c7 0xd8c1cb40958d2a 0x4401240ab842a 0x2d619984ec815f)) (q (w 0x3060c98187070d 0x92088cb090049 0x4542d7414f918a 0x9208ac547096a) (w 0xc436241778bfe 0x83424b417b8bfe 0x13cc2ff80cb0d8a 0x16fc0bd8549021a))))) (q (q (q (q (w 0x32c05d80528307 0x1ed402d888c8177 0x15ac0658a7f0176 0x2cac4a9856e8177) (w 0x16ec00f8093008e 0x27c3da8049004e 0x1ed2023c583012e 0x11e02380c9018e)) (q (w 0x1dfc22282cf0585 0x168c09b83390b76 0x160c40f8017114e 0x2405180570052) (w 0x13cc05d8047000e 0x15245a88b4d021a 0x1e0c185f50202 0x58c1164009841e))) (q (q (w 0x1c0048101039e 0x2405784d68013 0x1c093894d0306 0xa602a80248013) (w 0x49c4a681830012 0x1e7425b4009800e 0x1c00484f30216 0x47c17e40098202)) (q (w 0x260048325151e 0x11e08f81d5136d 0x11c2e482e90b29 0xc92004c00905ca) (w 0x11e0b282b10e36 0x133a024c2570255 0x270202bc4d101fa 0x25e2698ac707de)))) (q (q (q (w 0x7c26683a90095 0x25c419405780ae 0x270204fc2e51382 0x27c26184090066) (w 0xee42214033899e 0x26d431f40af8d6e 0x72c019809f002e 0x109c2278057015e)) (q (w 0x134c563809705ca 0xb941f540339382 0x27e02b89c1012f 0x27c26184090089) (w 0x27e2688033099e 0x210437e83a30069 0xc240938065098e 0x270401984d309a2))) (q (q (w 0x5a05dc09f08ca 0xb9405d80c7897a 0x205dc9c100ae 0x31c04280650662) (w 0x27c23280bb15ce 0x134401984d305ca 0xaba019c9c100ae 0xb9402b8033097a)) (q (w 0x7c23b40339382 0x19601d8057804a 0x7204fc0af08ad 0x270401982eb07d6) (w 0x25a019c06505ca 0x118a04bc9c100ca 0x14bc04b85130812 0x2ee019859f0b1e))))))) (q (q (q (q (q (q (w 0x16e204fc09f0c19 0x144c204809f008a 0xb942cf80bb012e 0xcc2c780651382) (w 0x25e00f8afa8067 0xea437e80390095 0x270417280350746 0xf3c04440338066)) (q (w 0x44c1eb857e806b 0x53400f8865127a 0x3b42a040398066 0x1bcc288404b8b36) (w 0x1be427540898a1a 0xd400f8948813f 0xe4415180be8177 0x1d9c57e40c78a06))) (q (q (w 0x2c745af80f70193 0x7c19a8b090bb6 0x3f605d8127006a 0x2c2431381711115) (w 0xd407e801f066a 0x2d7a07ec035012e 0x1ba085c1270142 0x6fc1a9806f8752)) (q (w 0x2c242ed808901ee 0xcc05d801f066a 0x3f400e8035079e 0x27a01ac035012e) (w 0xc64000859d0342 0x5fc2cd80330c06 0x2b42d3409f8296 0x167444588e5015b)))) (q (q (q (w 0x27c02587b706f2 0x52c171858d02fe 0x12e09380350066 0x174a04fc2bd0c0d) (w 0x2340f080c112a6 0x172413c822309f2 0x181c56983fb013e 0xd4025865d1566)) (q (w 0xcc1fd8ad31672 0x174c27c408d8096 0xc942eb83070616 0x2a7204fc5a90f6e) (w 0x70419283070ba6 0xde205dc09f024e 0x186405f40fd857a 0x2c2c3a58b270722))) (q (q (w 0x2fe076837901fa 0x23ec2fd8bb902ad 0x2fc050853f122a 0x23404f81270176) (w 0x2340278033006a 0x68437c84f8809f 0xc64000808d8186 0xcc1fd8ad30c0e)) (q (w 0x2b204fc08502fe 0x232056c88b0906 0x5fc01985a90f6e 0x2140bf80ac811b) (w 0xce407680a0815b 0x2140bf80ad118a 0x51c0a7408d811a 0x34c06585a7141e))))) (q (q (q (q (w 0x30c3db888f09da 0x91404f808d0e42 0x12c027817f010a 0x12e09380350066) (w 0x13e4a485ef1729 0x176a046c1c1018d 0x2c22046c08d057a 0x162a046c08d019e)) (q (w 0x2c7204fc5290ece 0x45cb40bb8192 0x23405d85ef16ba 0x17bc34f40bf8296) (w 0x4cc59040c794ca 0x222c24183c50b4e 0x45ae40c982fe 0x30c44780c91612))) (q (q (w 0x2fc04280c7011a 0xcc025804f0216 0x194c0454001806a 0x2b402281608097) (w 0x764042833101c6 0x167c32980350096 0x4329802d0002 0x2bec2f78b66809f)) (q (w 0x40278035010b 0x17d447e80268003 0x49c05085470a7e 0x13e093877b106a) (w 0x21447e86530049 0x4093804f0226 0x43bd8835006a 0x25cc0124001824e)))) (q (q (q (w 0x21600080e8809f 0x2b0405388fb164d 0x13c0768adf0c56 0x400e86090066) (w 0x175c18385cc8117 0x16a42a787b7064a 0x312046c0350066 0x95c58580a18662)) (q (w 0x6fc04e87b9025a 0x21456080bf95be 0x7401a808b011a 0x7430481770002) (w 0xcc407b40858002 0x2e542e789490117 0xcc2d487b70bae 0x3d2046c085006a))) (q (q (w 0x9c37440498092 0x74189850d01ee 0x176c31f80488187 0x118400e80c3014e) (w 0x3dc1d486e88187 0x30c04e80670a1a 0x118401980d5003a 0x11b404e804880cf)) (q (w 0x19c290809f0176 0x12600e80330f6e 0x16841988a1101e9 0x15f428883a9013a) (w 0x7430480350092 0x2340008891010a 0xc1c2e9871a8093 0x2d743db8b97064a)))))) (q (q (q (q (q (w 0x21401a80330092 0x12040c0822e8093 0x19e19881650ff2 0x2362a785cf1292) (w 0x145c33b83310901 0x1a24189850d0752 0xd401981b7037e 0x19c28b409f8002)) (q (w 0x141c189850d0752 0x30e10887528177 0x2d7c061889b15f9 0x1ee412b80a10bb6) (w 0x1682062c01d013a 0x150c03183a900ce 0x27c05d80c50afa 0x401a8033011a))) (q (q (w 0x2812031c049010a 0x1240318863008e 0x412023c033010a 0xd402388910866) (w 0x2a9c01240498002 0x1b5419240638c12 0xcc03180ed0d8a 0x4448801d0c12)) (q (w 0x545cb40638092 0xc9438d83090196 0xcc024806316ba 0x175a00ac047006a) (w 0x1262a787b70062 0x1c0c28340638b52 0x24f4018893680cf 0x6fc3dc82570142)))) (q (q (q (w 0x743db8067013a 0x27450880a0810b 0x4b42d0408d837e 0x15f4288809d011a) (w 0x540318035010a 0xcc000801d008e 0x216018847480c7 0x1c84357811b0665)) (q (w 0x11c00a8325010a 0x18e03180330002 0x401987b700cd 0x372033c015008e) (w 0x176c5af81650d16 0x6fc3dc82570142 0xcc0248067013a 0x11c000801d006a))) (q (q (w 0x2e5a024c063002a 0xc941848a050062 0x5402380330092 0xea42be401580c6) (w 0x7401a808d0b42 0x2d7400085110b52 0x15fa00ac063002a 0x95c05085af04b2)) (q (w 0x6fc3a680478256 0x2740234049813a 0x2d9c28981bf003a 0x742898049004a) (w 0x182401a80150b6e 0x1ee200ac001003a 0x13a023c031127a 0x182427c854f0666))))) (q (q (q (q (w 0x44000801d0202 0x12600a8113020e 0x12404e81bf0015 0x74304801100da) (w 0x2e00a80350002 0x532023c113008d 0x4040708431016a 0x54083800100da)) (q (w 0x13c0058046809f 0xd40248025017e 0x400e806d0c12 0x22f2005c0150022) (w 0x44c005802502f6 0x7400a86090022 0x5e40d0400b8002 0x10c42dc80050eee))) (q (q (w 0xf72002c59f055a 0xa1c307806907c2 0x140128afb0142 0x7404e8609006a) (w 0x1b400585b7037e 0xb2002c001002a 0x1824005800516ce 0x1352000c001003a)) (q (w 0x133c019877f003e 0x1352002c4d1099a 0x136407b8331004e 0xcc0568abb11f6) (w 0x131c00d84d3099e 0x1a1c0008005099a 0x131c00d84d30066 0x1362005c00109a2)))) (q (q (q (w 0x137401988fb014e 0x1334263801b09a6 0x1a1c00580010986 0x131c269801b09a2) (w 0x1362005c0010066 0xfec55d80bd0186 0x2c01884cf09ba 0x4266800109a6)) (q (w 0x134c0be87b6802b 0x2c093803309a2 0x1334000801509be 0x4002400b8002) (w 0xb601986f4802b 0xc1c18585d30981 0x5401984d1064a 0x4263801b09a6))) (q (q (w 0x5401684de802b 0x2a426640158002 0x400a84d28037 0x2bc200ac001055e) (w 0x5400d828d0062 0x13741fd800b09ae 0x21c000c001099e 0x116c0ba87de8017)) (q (w 0x1da00ac1c706f6 0x109c0b6813d0376 0xb7c15b80c1070e 0x41bd84650066) (w 0xea403d85a08037 0xd604a8324805b 0x2c242ed809701ee 0x7c19a803300ca)))))))) (q (q (q (q (q (w 0x400a801c808f 0x13e372831c8093 0x23c41b489eb0bcd 0xcc027844108ae) (w 0x37c027c00106f6 0x18e01984090a26 0x2c06b828f004a 0x19e02380490002)) (q (w 0x1694151815f0e85 0x144447d83290e46 0x19c2be85430b3e 0x11c00080330016) (w 0x5600a800080cf 0x2814443809d0035 0x54000804901ae 0x15fa00ac04700ce))) (q (q (w 0x11c005401b804e 0x179405788f08093 0x19e000837b0c3a 0xdec1ec881d01b1) (w 0x19c012406990d6 0x162c070802680ef 0x9e00e85c30a42 0x15f42d087010a21)) (q (w 0xcc03b80270f6e 0x540248a87003a 0x19c2dc407b808e 0x1ec2cf80250862) (w 0x540248047150e 0x1a44be89a48093 0x2bec01a800106f6 0x540248b090bb6)))) (q (q (q (w 0x56200ac0470066 0x1b4204800101ae 0x542fa801f0016 0x40988b668017) (w 0x2e00a800b0022 0xe600a80390be9 0x182023c001010e 0x114013404980ce)) (q (w 0x2a1c01c814d0092 0x17d4023806d0016 0x6c2d74039802a 0xe40088afa8037) (w 0x23fa005c0150016 0x7c093801d00c6 0x7c22e81288023 0x2d4c35740158002))) (q (q (w 0x401983250073 0xa3a00ac00b002a 0x84404840458262 0xbe2023c03108ba) (w 0x11c29b844306ca 0x144c04e82df056e 0xcc00f8011002a 0x2c093801d0002)) (q (w 0x2184087857c8023 0x5601d8089013a 0xc9418385cd0071 0x740088a87002a) (w 0x4019800b024e 0x2c093801d0036 0x204428840398022 0x9c3e084310afa))))) (q (q (q (q (w 0x2a1c01c861d0062 0x7400080330022 0x52008c00b024e 0x1b42048033003e) (w 0x2c093801d0022 0x9e1b28536802b 0xc60e8856f0461 0x27ac1ec82711669)) (q (w 0x12f41bd85370062 0x44080800b0002 0x16002800b802a 0x134c019804f0d0d) (w 0x2c00284d1055e 0x1edc03b84de8023 0x135420284cd0752 0x133c01984d10022))) (q (q (w 0x1400582af09a6 0x11405e84d88023 0x130c20484d3004e 0x142678011024e) (w 0x60058001099a 0x426a806b02e5 0x49c2618409099a 0x600584cf0022)) (q (w 0x102002c3950dc5 0x73458c400b819a 0x109c41480b68023 0x42aa81d3104a) (w 0x14c01580fe802b 0x52c000805d0086 0x9c0af804c804f 0x29439781e314a2)))) (q (q (q (w 0x52c00f833501ee 0x1d2013c0011472 0x1fac1a9402b80de 0x3dc23b802b0b12) (w 0x7c19a8027002e 0x52c00f801715ee 0x27242d04027804e 0xa22016c02d0f6e)) (q (w 0xc600a86a1028a 0xc401683d70b3d 0x276c3ba835905ca 0x6cc4fd818d025e) (w 0x28e4052815b0362 0x52c0008477039a 0x23d2016c33501ee 0x2bdc19a80f70056))) (w 0x52c00f802d002e 0x7c19a8021004e 0x4f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,134155586969714),(2,139103993299149),(3,1053947873035296801),(4,1053948425945301089),(5,12550643859),(7,94018043199622),(8,1121523313359118489),(10,136905372565582),(11,12886392921),(12,15503401075),(13,126452025262167),(14,1491030),(15,1892467),(16,15772434619),(17,8671010151717977989153),(18,8188248174),(19,1085496715698397216),(20,648585424470286369),(23,1135012671697158205),(26,9298194902093314850848),(27,56825823015510043947835531),(29,1007731),(30,302093943761077187263253110816),(31,76171477301775316633043058),(33,129207784136843),(34,16711999611),(37,136351924994144),(40,64878367432783),(41,693638465322098827),(42,79172287078433),(43,8188223598),(44,4888575756175201206928011561148558),(47,9297978732061188120654),(50,942190),(55,8486321992267943649359),(56,1085496718315954315),(57,1139547608345755805),(60,1121499119203655713),(62,131956831371382),(63,75264524655602621618643078),(64,1058472916293935249),(65,6309489115024147398689),(67,16711606386),(68,8486321992266400063542),(69,1139543212648358002),(71,76473745609608333131399264),(76,102814874550386),(77,544971293066715168),(85,1139543210299244701),(88,8892393609601316421777),(92,1099007517198622834),(96,14094377074),(107,136904970133618),(109,76171514195262906443317281),(114,1080917242788708381),(115,9298276037811080970336),(116,136351656657006),(117,1080927140004429911),(119,594269253052257689181581181016),(121,517970588439609431),(123,139104396075234),(129,549505682375450711),(132,105563586428961),(136,128658296488054),(138,1035933477075992609),(140,128651048697946),(144,74960485203600910018412576),(145,131957099806838),(146,12953297049),(147,1581239),(152,16712032487),(156,128655344140423),(165,1523798),(168,139104328573042),(169,1116992771334193239),(180,1135039062929260662),(186,12282388594),(187,128655343665262),(188,12550824050),(197,547231159739103878495264227476),(229,134155587002482),(238,549472143847866410),(274,1035927981263011974),(302,13423403142),(323,129208119517298),(331,1135039063196958762),(342,12483256416),(345,76171182126824896995754048),(348,1098999817731268722),(353,14228807826),(380,1135039059975913568),(382,139101174235289),(390,837757502091370631),(392,14564352151),(393,131953609867318),(399,132504104665241),(402,53332488683552),(404,53332220182560),(408,129208120270962),(410,15436898419),(412,15705358563),(417,132506654941329),(435,1139547611030438076),(439,9298276038364058402992),(445,16712114290),(446,16980549746),(451,134154512908402),(455,139104933027954),(462,1135039063265132748),(492,16376160370),(495,15168135282),(499,67078129041467),(517,124259378307186),(526,126456051916854),(534,4464621029226963460152),(537,1597554),(544,1139547610493157490),(545,136903292051570),(559,72544035543945052127453272),(571,15436013683),(576,15168151666),(579,1139542662825082994),(582,124804368777350),(593,1135043453391888462),(607,1058472917434712178),(650,127005405356167),(695,14094409842),(701,63779392569394),(735,15704481907),(742,139102986444914),(743,1117024657037000736),(745,139102986150002),(749,16108011631),(762,704545),(764,1080949679992873053),(767,15704998011),(768,105562915332129),(771,16644882551),(772,136351656632407),(775,1058472917166243954),(778,1117024664487215270),(779,1085484072456175761),(781,1139542662825123954),(782,16711630971),(784,136903694426226),(788,100615582826610),(789,16912957563),(798,139104396075228),(804,1134992874514612256),(837,129208052793483),(841,128655343607866),(842,138544975421518),(850,1117025214578606256),(855,16912711773),(860,6973621448971180490896),(861,55616491349509745386061958),(880,139102986403957),(886,1080966171056357408),(918,864793393505976353),(919,12282175635),(950,869298094524948647),(958,1058452576872317062),(962,1035933477881298977),(970,1085496716571312273),(972,35667370430758769427931215),(974,12953321617),(982,436899747295928352),(983,7969682573058819367047),(1001,9150404801458388541468),(1005,128655344140454),(1009,990878239617589387),(1042,1121515617918664857),(1046,139104597278907),(1058,1117025214175879373),(1073,16108044399),(1091,128655075172406),(1093,129205167079563),(1094,842261101517365390),(1099,129205167079578),(1102,132502560841870),(1105,14564352146),(1107,1053944578527314058),(1109,132502292406414),(1110,129207784259722),(1122,15704932475),(1126,1053944578527420558),(1127,16443596987),(1149,508960090113040416),(1165,5111761502065739877831240214904906),(1166,1135039612953886896),(1177,4464621029227030569039),(1188,136354877866095),(1195,1121530463808970936),(1211,126456052449450),(1220,86321931640974),(1228,1053928082161393692),(1229,106115422748825),(1234,1139544862318485692),(1237,864776895597092923),(1275,7181434955),(1282,128655746261056),(1284,65288156192370657376477319),(1293,1134986277444886544),(1294,1135039063265132714),(1304,623985859804967667872587481233),(1308,12282175623),(1309,16174629009),(1320,129207784308875),(1347,15436529783),(1349,105563585888289),(1358,864776896872423488),(1403,1035891142656983127),(1405,15435948128),(1412,15705358447),(1444,105562780581921),(1455,126456723005504),(1459,15704383584),(1461,864776896872398881),(1476,132504104698009),(1482,136355146301551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2944021805302d5 0x22b2015c001014a 0x1cbc015800f801e 0x7c19a8a390002) (w 0x1b8434a402b8002 0x23ec192857b060e 0x4fc0ee81f515ee 0x22407588ad02de)) (q (w 0xac00b868b0dda 0x7c01383350076 0x7c19a80210296 0x7c23b81108043) (w 0x3a010c0210b7e 0x1cbc30080ff0086 0x40400f83351472 0x2c2400080a50042))) (q (q (w 0x3e01d8057003e 0x17c25187950029 0x1bc2be80f702ce 0xcd403280550bb6) (w 0x560078021003e 0x7c00a8b0900c9 0x17d400b80f2802b 0x542d7800f0042)) (q (w 0x1fc1b7400f803e 0x2e2410881390fb6 0x1f200ac00102ca 0x10040e78019063e) (w 0x40078127003a 0x5d40d7400f8076 0x3c0008135038a 0x74c1bd89568033)))) (q (q (q (w 0x2e200fc00f0002 0x3c30d85cd06fa 0x28743b686148043 0x73c00783310902) (w 0x1202010c0210002 0x544bb86a506fe 0x400781651712 0x4940004015824e)) (q (w 0xae007808a804f 0x26c4d581f71331 0x28144438693172a 0x52c304802b02ee) (w 0x6400b86490032 0x1a016c0190242 0x10fc0128023074e 0x2043be400796d6))) (q (q (w 0x1c15683e716ce 0x424396830d02ce 0x10cc01681011516 0x400c8609001e) (w 0x262402c40078296 0x1a541538a1b00b6 0xca418382a30ba6 0x408b800f064a)) (q (w 0x10cc00b8007005b 0x2622018c00f0032 0x183c25f801302aa 0x10cc0008071050e) (w 0x10cc0164033801e 0x17fa01cc017001e 0x2d9a015c62b0056 0xc401280338066))))) (q (q (q (q (w 0x1c00c814b0c12 0x65c0e540318056 0x24743f180370696 0x54c0a540378292) (w 0xae01580190077 0x59c45580ab006d 0x15402d8343113a 0x3c219802b0046)) (q (w 0xc400380010126 0x8c019802a8047 0xf427a4007800e 0xc4c07285cf09ca) (w 0xdf40e584528047 0x972015c00f0902 0xac01f839d049e 0xc60078331050e))) (q (q (w 0x182401885ff0245 0x1e003814b0032 0x3c00080a50c51 0xc6c165856e8063) (w 0xdf431e89a5108a 0x26c20e4033801e 0x181c0128b5f1292 0x22aa012c031000e)) (q (w 0x424186805b0276 0xde01880010202 0xbc01b862b0049 0x2692012c0070066) (w 0xe2017c37d042a 0x102c30b40338062 0x1641bf80a30f5e 0x59c4c486a50026)))) (q (q (q (w 0x45c007805b113a 0xa401940138002 0x4c31580070c0e 0x10cc0128093005e) (w 0x4003868b001e 0x2bec02540138062 0x442009c0070026 0x1c30380130bfe)) (q (w 0x1f4c21684f88027 0x2a742fc8785021a 0x16ca011c0ef0046 0x15fc2d785b71266) (w 0x39a012c45f0046 0xcac015862b0046 0x1c303814b004a 0x8e01880170026))) (q (q (w 0xb0c05180c10315 0x5ac02d8989044a 0xc54243837f12ee 0x8540158451062e) (w 0xc4007837d0ba6 0x960008093022e 0x9431585db0075 0x1c00784330046)) (q (w 0x1622003c0310026 0x2408c810300a2 0x18ac17c802110c6 0x18240e782fd063e) (w 0x1c08f814b024e 0xbf40b440098002 0x52c0938609002a 0x240008007023e)))))) (q (q (q (q (q (w 0xa5c3d682b2800f 0xd9c51880db0d5e 0x14c16180b30ade 0x229c466813f001a) (w 0x5ac08e805b02ba 0x1094001834b0fb6 0x35c00f801705e6 0x64310837b03a6)) (q (w 0x260038001001e 0xc1c006c0370649 0xce4039800506da 0x5c17a88250882) (w 0x21c31081d30056 0xe3c1ec80090002 0x32002c00f000e 0x21c00b80050d5e))) (q (q (w 0xdec0e9842506da 0x1c000862105ea 0x2d22006c009001e 0x2c2009c1150f32) (w 0x4c016401582ce 0xcac54380170296 0xe4c00a800d06b2 0xdb441280030672)) (q (w 0xbd41bd81d3084a 0x10cc31082f30012 0x40078007010e 0x3402a8034801b) (w 0xce41b68393002a 0xbcc4128003084a 0x74c219801705ea 0x4043862106f6)))) (q (q (q (w 0x14004800f000e 0x18740a580090036 0xc4435d4003800e 0x8c4310856f032a) (w 0x1e740ea8027061a 0x3c0038003023e 0xae441640038002 0x16007820b06fa)) (q (w 0x145444681410105 0x42402d8a3b02ce 0x1e00180010202 0x5c00180050c91) (w 0x3ba003c0070032 0x7430480170d5e 0x640028331118a 0xc00783df02f2))) (q (q (w 0x3c04c4005800e 0x1600180050196 0x54435780790649 0x5c001800f003e) (w 0x400180050022 0x2c4518620800f 0x1c00780010886 0x2822002c003000a)) (q (w 0x123435c81951146 0x3c40ae81ed070e 0x233c06880fb01f2 0xce444588970286) (w 0x3c00083df02f2 0x160028003000f 0xcc44628b6701d1 0x3c1ef81790032))))) (q (w 0x246a004c0050006 0xf7c00f832b011e 0xc00885b1001e 0x16c45b389f70002) (w 0x1400480450262 0x266a002c003000e 0x40018005023e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h84 h87 h90 h95 h109 h112 h119 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1525 u26 26),(R u63 Z3030 63),(R u1 Z11 1)⟩,⟨(R u65 Z447 65),(R u34 Z1916 34),Z3317,(R u65 Z447 65)⟩,⟨Z777,(R (R Z2299 u47 47) u173 173),(R Z3999 u112 112),Z777⟩,⟨Z1277,(R (R Z2747 u119 119) u125 125),(R Z4108 u103 103),Z1277⟩⟩,⟨⟨(R u65 Z128 65),(R Z1628 u160 160),Z3113,(R u65 Z128 65)⟩,⟨Z541,(R (R Z1983 u47 47) u167 167),Z3895,Z541⟩,⟨(R u79 Z811 79),Z2446,Z4049,(R u79 Z811 79)⟩,⟨(R Z1363 u155 155),(R u63 Z2811 63),(R Z4127 u109 109),(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1692 65) 98),Z3177,(R u65 Z237 65)⟩,⟨Z617,(R (R Z2111 u107 107) u109 109),Z3918,Z617⟩,⟨(R u87 Z1063 87),(R Z2615 u179 179),(R Z4068 u107 107),(R u87 Z1063 87)⟩,⟨Z1413,Z2904,Z4156,Z1413⟩⟩,⟨⟨Z353,(R u34 Z1810 34),(R u63 Z3238 63),Z353⟩,⟨Z706,(R (R Z2195 u47 47) u171 171),Z3944,Z706⟩,⟨Z1202,Z2665,(R Z4086 u112 112),Z1202⟩,⟨(R Z1471 u157 157),Z2965,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1532 90),(R u63 Z3037 63),(R u65 Z25 65)⟩,⟨Z455,(R u98 Z1937 98),Z3602,Z455⟩,⟨Z791,Z2332,Z4036,Z791⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2753,(R Z4112 u103 103),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z172,Z1643,(R (R Z3122 u123 123) u128 128),Z172⟩,⟨(R u79 Z550 79),Z2021,Z3903,(R u79 Z550 79)⟩,⟨(R Z829 u112 112),(R (R Z2460 u47 47) u176 176),(R Z4053 u103 103),(R Z829 u112 112)⟩,⟨Z1369,(R u63 Z2823 63),(R Z4131 u109 109),Z1369⟩⟩,⟨⟨Z275,(R u34 Z1715 34),(R Z3201 u190 190),Z275⟩,⟨(R u79 Z646 79),(R u98 Z2145 98),Z3926,(R u79 Z646 79)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2623,Z4074,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1426,(R (R Z2910 u119 119) u128 128),Z4160,Z1426⟩⟩,⟨⟨Z399,(R u98 Z1829 98),(R u63 Z3245 63),Z399⟩,⟨Z721,Z2229,(R Z3949 u103 103),Z721⟩,⟨Z1228,Z2681,Z4093,Z1228⟩,⟨Z1490,(R u90 Z2995 90),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1539 90),Z3087,(R u65 Z32 65)⟩,⟨(R u90 Z491 90),(R u98 Z1944 98),Z3641,(R u90 Z491 90)⟩,⟨Z795,Z2343,(R Z4040 u109 109),Z795⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2781,(R Z4116 u107 107),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1655 u95 95) u128 128),(R u63 Z3127 63),(R (R Z191 u66 66) u84 84)⟩,⟨Z575,Z2056,(R Z3908 u109 109),Z575⟩,⟨Z926,Z2525,Z4059,Z926⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2880 u184 184),(R Z4136 u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),Z300⟩,⟨(R u79 Z656 79),(R u98 Z2154 98),(R Z3930 u109 109),(R u79 Z656 79)⟩,⟨(R u87 Z1158 87),(R (R Z2641 u119 119) u123 123),Z4078,(R u87 Z1158 87)⟩,⟨(R u90 Z1433 90),(R Z2935 u185 185),Z4164,(R u90 Z1433 90)⟩⟩,⟨⟨Z403,(R u98 Z1839 98),(R u63 Z3267 63),Z403⟩,⟨(R u111 (R u79 Z754 79) 111),Z2242,Z3955,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u90 Z1262 90),(R (R Z2699 u84 84) u114 114),Z4098,(R u90 Z1262 90)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u90 Z3007 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z1560 63),(R Z3094 u188 188),(R u65 Z118 65)⟩,⟨(R u90 Z504 90),Z1961,Z3823,(R u90 Z504 90)⟩,⟨(R u79 Z805 79),(R (R Z2376 u109 109) u112 112),Z4045,(R u79 Z805 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2802 u86 86) u114 114),(R Z4121 u107 107),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3137 63),(R u65 Z227 65)⟩,⟨Z613,Z2065,Z3914,Z613⟩,⟨Z963,(R u34 (R u18 Z2551 18) 34),Z4063,Z963⟩,⟨Z1399,(R Z2885 u184 184),(R Z4140 u112 112),Z1399⟩⟩,⟨⟨(R u87 Z332 87),Z1763,(R u63 Z3233 63),(R u87 Z332 87)⟩,⟨(R Z694 u142 142),(R u98 Z2161 98),Z3936,(R Z694 u142 142)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2647,(R Z4082 u107 107),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1447,(R (R Z2959 u123 123) u125 125),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z440 65),Z1866,(R u63 Z3271 63),(R u65 Z440 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2271 u107 107) u112 112),Z3959,(R u111 (R u79 Z763 79) 111)⟩,⟨(R u90 Z1268 90),(R Z2722 u181 181),Z4102,(R u90 Z1268 90)⟩,⟨Z1504,(R u63 Z3023 63),Z1504,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u90 Z1527 90),(R u63 Z3031 63),(R u1 Z14 1)⟩,⟨(R u65 Z449 65),(R u34 Z1918 34),Z3328,(R u65 Z449 65)⟩,⟨Z788,(R (R Z2300 u47 47) u173 173),Z4005,Z788⟩,⟨Z1280,(R (R Z2748 u119 119) u125 125),(R Z4109 u103 103),Z1280⟩⟩,⟨⟨(R u65 Z129 65),(R Z1629 u160 160),(R (R Z3118 u123 123) u128 128),(R u65 Z129 65)⟩,⟨(R u79 Z543 79),Z2011,Z3896,(R u79 Z543 79)⟩,⟨Z814,(R (R Z2456 u47 47) u176 176),Z4050,Z814⟩,⟨(R Z1364 u155 155),(R u63 Z2814 63),(R Z4128 u109 109),(R Z1364 u155 155)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1694 65) 98),(R Z3198 u190 190),(R u65 Z238 65)⟩,⟨Z618,(R (R Z2112 u107 107) u109 109),Z3923,Z618⟩,⟨(R u87 Z1064 87),(R Z2616 u179 179),(R Z4069 u109 109),(R u87 Z1064 87)⟩,⟨(R u90 Z1421 90),(R (R Z2906 u119 119) u128 128),Z4157,(R u90 Z1421 90)⟩⟩,⟨⟨Z391,(R u98 Z1826 98),(R u63 Z3240 63),Z391⟩,⟨Z718,(R (R Z2196 u47 47) u171 171),Z3945,Z718⟩,⟨(R u87 Z1216 87),Z2670,Z4087,(R u87 Z1216 87)⟩,⟨(R Z1473 u157 157),Z2966,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1533 90),Z3071,(R u65 Z27 65)⟩,⟨Z486,(R u98 Z1938 98),Z3632,Z486⟩,⟨Z792,Z2333,Z4037,Z792⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2755,(R Z4113 u103 103),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z174,Z1646,(R Z3123 u128 128),Z174⟩,⟨(R u79 Z555 79),Z2025,Z3905,(R u79 Z555 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2488,(R Z4054 u107 107),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1375,Z2859,(R Z4132 u109 109),Z1375⟩⟩,⟨⟨Z288,(R u34 (R Z1729 u2 2) 34),Z3220,Z288⟩,⟨(R u79 Z647 79),(R u98 Z2148 98),Z3927,(R u79 Z647 79)⟩,⟨(R u18 Z1088 18),Z2624,Z4075,(R u18 Z1088 18)⟩,⟨Z1427,Z2912,Z4161,Z1427⟩⟩,⟨⟨Z400,(R u98 Z1836 98),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z400⟩,⟨Z723,Z2230,(R Z3950 u107 107),Z723⟩,⟨(R (R Z1234 u84 84) u86 86),Z2690,Z4094,(R (R Z1234 u84 84) u86 86)⟩,⟨(R Z1494 u95 95),(R u90 Z2998 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1542,Z3091,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u90 Z497 90),(R u98 Z1948 98),Z3756,(R u90 Z497 90)⟩,⟨Z796,Z2345,(R Z4041 u112 112),Z796⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2782,(R Z4118 u107 107),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1656 u95 95) u128 128),(R u63 Z3128 63),(R (R Z193 u66 66) u84 84)⟩,⟨Z595,(R (R Z2058 u103 103) u112 112),(R Z3909 u112 112),Z595⟩,⟨(R u87 Z960 87),(R (R Z2537 u81 81) u114 114),Z4060,(R u87 Z960 87)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2881 u184 184),(R Z4137 u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u79 Z328 79)⟩,⟨(R u79 Z658 79),(R u98 Z2157 98),(R Z3931 u112 112),(R u79 Z658 79)⟩,⟨(R u87 Z1161 87),(R (R Z2642 u119 119) u123 123),(R Z4079 u103 103),(R u87 Z1161 87)⟩,⟨(R u90 Z1436 90),(R Z2938 u185 185),Z4165,(R u90 Z1436 90)⟩⟩,⟨⟨Z404,(R u98 Z1840 98),(R u63 Z3268 63),Z404⟩,⟨(R u79 Z755 79),Z2265,Z3956,(R u79 Z755 79)⟩,⟨(R u90 Z1264 90),Z2700,Z4099,(R u90 Z1264 90)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u90 Z3010 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1566 63),(R Z3096 u188 188),(R u65 Z125 65)⟩,⟨Z512,Z1970,Z3848,Z512⟩,⟨(R u79 Z806 79),(R (R Z2377 u109 109) u112 112),Z4046,(R u79 Z806 79)⟩,⟨(R u90 Z1337 90),(R (R Z2804 u86 86) u114 114),(R Z4122 u107 107),(R u90 Z1337 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3138 63),(R u65 Z231 65)⟩,⟨Z614,Z2076,Z3915,Z614⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 (R u18 Z2557 18) 34),Z4064,(R (R Z967 u81 81) u84 84)⟩,⟨Z1400,Z2897,Z4153,Z1400⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z1793 u103 103) u107 107),(R u63 Z3234 63),(R u87 (R u79 Z334 79) 87)⟩,⟨(R Z695 u142 142),Z2178,Z3937,(R Z695 u142 142)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2652,(R Z4083 u109 109),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1455,(R (R Z2960 u123 123) u125 125),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1900 u103 103) u109 109),(R u63 Z3272 63),(R u65 Z441 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2272 u107 107) u112 112),Z3960,(R u111 (R u79 Z765 79) 111)⟩,⟨(R u90 Z1271 90),(R Z2724 u181 181),(R (R Z4103 u103 103) u107 107),(R u90 Z1271 90)⟩,⟨Z1510,(R u63 Z3024 63),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1529,(R u63 Z3035 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),(R u98 Z1932 98),Z3493,(R u65 Z450 65)⟩,⟨Z789,(R (R Z2302 u47 47) u173 173),Z4034,Z789⟩,⟨(R Z1287 u81 81),(R (R Z2750 u119 119) u125 125),(R Z4110 u103 103),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1630 u160 160),(R (R Z3119 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R u79 Z544 79),Z2019,Z3901,(R u79 Z544 79)⟩,⟨Z815,(R (R Z2458 u47 47) u176 176),Z4051,Z815⟩,⟨(R Z1366 u155 155),(R u63 Z2817 63),(R Z4129 u109 109),(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1695 65) 98),(R Z3199 u190 190),(R u65 Z239 65)⟩,⟨Z628,(R u34 Z2131 34),Z3924,Z628⟩,⟨(R u87 Z1065 87),(R Z2619 u179 179),(R Z4070 u112 112),(R u87 Z1065 87)⟩,⟨(R u90 Z1423 90),(R (R Z2907 u119 119) u128 128),Z4158,(R u90 Z1423 90)⟩⟩,⟨⟨Z395,(R u98 Z1827 98),(R u63 Z3241 63),Z395⟩,⟨Z719,Z2223,Z3946,Z719⟩,⟨(R u87 Z1217 87),Z2678,Z4091,(R u87 Z1217 87)⟩,⟨Z1478,(R Z2989 u26 26),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1536,Z3085,(R u65 Z28 65)⟩,⟨(R u90 Z488 90),(R u98 Z1942 98),Z3633,(R u90 Z488 90)⟩,⟨Z793,Z2339,(R Z4038 u103 103),Z793⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2767,(R (R Z4114 u107 107) u109 109),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z185,(R Z1653 u95 95),(R u63 Z3125 63),Z185⟩,⟨(R Z562 u107 107),Z2031,(R Z3906 u103 103),(R Z562 u107 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2499,(R Z4055 u109 109),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1381,Z2863,(R Z4133 u112 112),Z1381⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1730 98),Z3223,(R (R Z296 u66 66) u86 86)⟩,⟨Z650,(R u98 Z2151 98),(R Z3928 u103 103),Z650⟩,⟨(R u18 Z1094 18),Z2630,Z4076,(R u18 Z1094 18)⟩,⟨Z1430,(R Z2933 u185 185),Z4162,Z1430⟩⟩,⟨⟨Z401,(R u98 Z1837 98),(R u63 Z3265 63),Z401⟩,⟨(R u79 Z751 79),Z2231,(R Z3951 u109 109),(R u79 Z751 79)⟩,⟨Z1235,(R (R Z2696 u84 84) u114 114),Z4095,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),Z3003,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1545 90),(R Z3092 u188 188),(R u65 Z115 65)⟩,⟨Z498,(R u98 Z1949 98),Z3773,Z498⟩,⟨Z797,Z2374,Z4042,Z797⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2787,(R Z4119 u107 107),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3135 63),(R u65 Z225 65)⟩,⟨Z599,(R (R Z2059 u103 103) u112 112),Z3912,Z599⟩,⟨(R u87 Z961 87),(R (R Z2538 u81 81) u114 114),Z4061,(R u87 Z961 87)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2883 u184 184),(R Z4138 u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u87 Z329 87),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R u87 Z329 87)⟩,⟨(R Z669 u109 109),(R u98 Z2158 98),Z3934,(R Z669 u109 109)⟩,⟨(R u87 Z1167 87),(R (R Z2645 u119 119) u123 123),(R Z4080 u103 103),(R u87 Z1167 87)⟩,⟨Z1439,Z2948,Z4166,Z1439⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1841 98),(R u63 Z3269 63),(R u65 Z434 65)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2269,Z3957,(R u111 (R u79 Z757 79) 111)⟩,⟨(R u90 Z1265 90),Z2706,Z4100,(R u90 Z1265 90)⟩,⟨Z1500,(R Z3012 u114 114),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1606,Z3111,(R u65 Z126 65)⟩,⟨Z522,(R (R Z1979 u47 47) u167 167),Z3866,Z522⟩,⟨(R u79 Z808 79),(R (R Z2378 u109 109) u112 112),Z4047,(R u79 Z808 79)⟩,⟨Z1341,(R (R Z2805 u86 86) u114 114),(R Z4123 u107 107),Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3139 63),(R u65 Z232 65)⟩,⟨Z615,Z2077,Z3916,Z615⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2561 18) 34),Z4066,(R u18 Z985 18)⟩,⟨Z1401,Z2898,Z4154,Z1401⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z1794 u103 103) u107 107),(R u63 Z3236 63),(R u87 (R u79 Z340 79) 87)⟩,⟨Z701,(R (R Z2191 u47 47) u171 171),Z3938,Z701⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2656,(R Z4084 u109 109),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z1469 u157 157),(R (R Z2961 u123 123) u125 125),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u65 Z443 65),Z1905,(R u63 Z3273 63),(R u65 Z443 65)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z2274 u107 107) u112 112),Z3989,(R u111 (R u79 Z768 79) 111)⟩,⟨Z1273,(R Z2726 u181 181),(R (R Z4104 u103 103) u109 109),Z1273⟩,⟨Z1515,(R u63 Z3025 63),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1530,(R u63 Z3036 63),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u98 Z1936 98),Z3496,(R u65 Z452 65)⟩,⟨Z790,Z2329,Z4035,Z790⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2752 u119 119) u125 125),(R Z4111 u103 103),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z139,(R Z1631 u160 160),(R (R Z3120 u123 123) u128 128),Z139⟩,⟨Z546,Z2020,Z3902,Z546⟩,⟨Z817,(R (R Z2459 u47 47) u176 176),Z4052,Z817⟩,⟨(R Z1367 u155 155),(R u63 Z2820 63),(R Z4130 u109 109),(R Z1367 u155 155)⟩⟩,⟨⟨Z244,(R u34 Z1714 34),(R Z3200 u190 190),Z244⟩,⟨(R u79 Z645 79),(R u34 Z2132 34),Z3925,(R u79 Z645 79)⟩,⟨Z1069,(R Z2620 u179 179),Z4073,Z1069⟩,⟨(R u90 Z1424 90),(R (R Z2909 u119 119) u128 128),Z4159,(R u90 Z1424 90)⟩⟩,⟨⟨Z398,(R u98 Z1828 98),(R u63 Z3243 63),Z398⟩,⟨Z720,Z2226,Z3948,Z720⟩,⟨(R u87 Z1218 87),Z2679,Z4092,(R u87 Z1218 87)⟩,⟨Z1481,Z2992,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1538 90),Z3086,(R u65 Z30 65)⟩,⟨Z489,(R u98 Z1943 98),Z3639,Z489⟩,⟨Z794,Z2341,(R Z4039 u107 107),Z794⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2768,(R (R Z4115 u107 107) u112 112),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1654 u95 95) u128 128),(R u63 Z3126 63),(R (R Z190 u66 66) u84 84)⟩,⟨Z565,Z2053,(R Z3907 u107 107),Z565⟩,⟨Z917,Z2513,(R Z4056 u112 112),Z917⟩,⟨(R (R Z1389 u95 95) u123 123),Z2869,(R Z4135 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R (R Z298 u66 66) u86 86)⟩,⟨Z652,(R u98 Z2152 98),(R Z3929 u107 107),Z652⟩,⟨(R u87 Z1156 87),Z2636,Z4077,(R u87 Z1156 87)⟩,⟨(R u90 Z1432 90),(R Z2934 u185 185),Z4163,(R u90 Z1432 90)⟩⟩,⟨⟨Z402,(R u98 Z1838 98),(R u63 Z3266 63),Z402⟩,⟨(R u79 Z752 79),Z2233,(R Z3952 u112 112),(R u79 Z752 79)⟩,⟨Z1248,(R (R Z2697 u84 84) u114 114),Z4096,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),(R u90 Z3004 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1557 63),(R Z3093 u188 188),(R u65 Z117 65)⟩,⟨(R u90 Z501 90),(R u98 Z1950 98),Z3794,(R u90 Z501 90)⟩,⟨(R u79 Z804 79),Z2375,Z4044,(R u79 Z804 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2793,(R Z4120 u107 107),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3136 63),(R u65 Z226 65)⟩,⟨Z612,Z2064,Z3913,Z612⟩,⟨(R u87 Z962 87),(R (R Z2539 u81 81) u114 114),Z4062,(R u87 Z962 87)⟩,⟨Z1394,(R Z2884 u184 184),(R Z4139 u112 112),Z1394⟩⟩,⟨⟨(R u79 Z331 79),Z1746,(R u63 Z3232 63),(R u79 Z331 79)⟩,⟨Z671,(R u98 Z2160 98),Z3935,Z671⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z4081 u107 107),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R Z1445 u84 84),Z2958,Z4167,(R Z1445 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z1852,(R u63 Z3270 63),(R u65 Z437 65)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2270 u107 107) u112 112),Z3958,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u90 Z1267 90),(R Z2721 u181 181),Z4101,(R u90 Z1267 90)⟩,⟨Z1503,(R u63 Z3019 63),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1617,Z3112,(R u65 Z127 65)⟩,⟨(R u79 Z539 79),(R (R Z1982 u47 47) u167 167),Z3868,(R u79 Z539 79)⟩,⟨(R u79 Z809 79),(R (R Z2379 u109 109) u112 112),Z4048,(R u79 Z809 79)⟩,⟨Z1347,(R u63 Z2808 63),(R (R Z4124 u109 109) u112 112),Z1347⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1689 65) 98),(R u63 Z3140 63),(R u65 Z233 65)⟩,⟨Z616,Z2100,Z3917,Z616⟩,⟨Z1023,Z2594,(R Z4067 u103 103),Z1023⟩,⟨Z1404,Z2901,Z4155,Z1404⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1799,(R u63 Z3237 63),(R u87 (R u79 Z343 79) 87)⟩,⟨Z704,(R (R Z2193 u47 47) u171 171),Z3939,Z704⟩,⟨Z1182,Z2664,(R Z4085 u112 112),Z1182⟩,⟨(R Z1470 u157 157),(R (R Z2964 u123 123) u125 125),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1910 34),(R u63 Z3274 63),(R u65 Z446 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2297 u47 47) u173 173),(R Z3995 u107 107),(R (R u79 Z771 79) u95 95)⟩,⟨Z1274,Z2733,(R (R Z4105 u103 103) u112 112),Z1274⟩,⟨Z1516,(R u63 Z3029 63),Z1516,Z1516⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

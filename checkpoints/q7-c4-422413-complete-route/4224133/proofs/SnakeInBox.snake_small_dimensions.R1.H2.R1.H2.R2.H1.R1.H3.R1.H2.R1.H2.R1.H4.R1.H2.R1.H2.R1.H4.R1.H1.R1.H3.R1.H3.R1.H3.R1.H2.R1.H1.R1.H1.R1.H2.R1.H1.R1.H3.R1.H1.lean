import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2393486 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10200989720) (lf 155655) (lf 155655)) (lf 8633859947400709554314) (lf 1744981) (lf 112434528969722038816768052)) (node (node (lf 9731956875) (lf 15369355310) (lf 9731956875) (lf 9731956875)) (lf 98968060313746) (lf 8265118743802991411352) (lf 2048246)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (lf 1630403) (lf 827491) (lf 3359035)) (node (lf 15100813457) (lf 7315529805) (lf 1941613) (lf 3244397))) (node (node (node (lf 2617434119) (lf 95667980976156) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 48934106587207) (lf 16712130803)) (node (node (lf 44533509398537) (lf 16107044918) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424759956) (lf 15101305045) (lf 3293443)) (node (node (lf 1946378251) (lf 128658296356966) (lf 1946378251) (lf 1946378251)) (lf 47834058006599) (lf 128108608413863) (lf 3260741)) (node (lf 1384611) (lf 12322848423588720590862) (lf 139104127639757) (lf 3277173))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688294) (lf 1777753) (lf 136905641238745)) (node (node (lf 1812127763) (lf 15705071722) (lf 1812127763) (lf 1812127763)) (lf 172626681348122) (lf 9298167940976408625308) (lf 3424537)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 66528037642281) (lf 3293523)) (node (lf 56628540137479) (lf 62127843434513) (lf 132507057856721) (lf 3473789))) (node (node (node (lf 11476885643) (lf 15704809578) (lf 11476885643) (lf 11476885643)) (lf 91882494582086001678942224) (lf 136903762043093) (lf 14020102025498287898684)) (node (node (lf 86321931657363) (lf 133054732320846) (lf 86321931657363) (lf 86321931657363)) (lf 103915929829532) (lf 123709890896033) (lf 3309867)) (node (lf 18143888220177) (lf 15638077641) (lf 1925227) (lf 3309923)) (node (lf 15637815465) (lf 132505178595473) (lf 135806129692899) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 6241853525) (lf 136905641320661)) (node (node (lf 13892722831) (lf 133052584837166) (lf 13892722831) (lf 13892722831)) (lf 4094074931) (lf 1802394) (lf 1056893)) (node (node (lf 10330573015638421454868) (lf 15435874405) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11953940565911115726914) (lf 1876195) (lf 3522875)) (node (lf 123705863905425) (lf 14027432077) (lf 68726792478797) (lf 3375473))) (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 52232641470487) (lf 16577880279)) (node (node (lf 114908697059465) (lf 13825065027) (lf 114908697059465) (lf 114908697059465)) (lf 1396146124410372118) (lf 16980353237) (lf 3449251)) (node (node (lf 1286299) (lf 138553901154406) (lf 1286299) (lf 1286299)) (lf 56630687883271) (lf 1108013067185963206) (lf 3211591)) (node (lf 1876137) (lf 114363102445710) (lf 132507057627309) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 1597603) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 66526963769431) (lf 1121531562716496056)) (node (node (lf 5570256915) (lf 16241942642) (lf 5570256915) (lf 5570256915)) (lf 499741) (lf 1843297) (lf 3490077)) (node (lf 8117414157133615890572) (lf 8486466154191170060422) (lf 136905372803303) (lf 3473751)) (node (lf 783718705347707014) (lf 62128917192777) (lf 132506990739664) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 123709622509721) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 8657444897) (lf 123709823778976) (lf 3440943)) (node (lf 53328528777233) (lf 15638012041) (lf 1630362445917470794) (lf 3424615)) (node (lf 1400875) (lf 132506252353737) (lf 9224480056519836844210) (lf 123154966773776)))) (node (node (node (node (lf 1597579) (lf 126454038577176) (lf 1597579) (lf 1597579)) (lf 90673421238059478307651596) (lf 16443449557) (lf 134706483601589)) (node (node (lf 113811198697611) (lf 1597494) (lf 113811198697611) (lf 113811198697611)) (lf 12416622771) (lf 2048154) (lf 8657969249)) (node (node (lf 119307817394327) (lf 16107044965) (lf 119307817394327) (lf 119307817394327)) (lf 1679561) (lf 1892455) (lf 3440961)) (node (lf 417827) (lf 1062970472298815628) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 11208351879) (lf 15369207836) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 12617996332616565440534) (lf 66528306077785)) (node (node (lf 114910844690577) (lf 15033172035) (lf 114910844690577) (lf 114910844690577)) (lf 136351858458792) (lf 16980353181) (lf 3522823)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 118211393167559) (lf 1108012517094375590) (lf 3342667)) (node (lf 1026919682631073954) (lf 1712209) (lf 1974385) (lf 3506553))) (node (node (node (lf 5033287691) (lf 14362632278) (lf 5033287691) (lf 5033287691)) (lf 26941189333009) (lf 66526963769429) (lf 2072827)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 4094009373) (lf 53332287299617) (lf 3227941)) (node (lf 10403111055) (lf 5973352521) (lf 136904835915945) (lf 3318163)) (node (lf 7046832169) (lf 123709085573325) (lf 1085497268139327664) (lf 3506559))) (node (node (node (lf 918828892453707914) (lf 16912769148) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961228892078224) (lf 136904298930389) (lf 1139548161054703836)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 1441222253529661472) (lf 106993846205060452603936802) (lf 3211569)) (node (lf 6509830169) (lf 12175202411205714526218) (lf 138004616012003) (lf 3211625)) (node (lf 7181033515) (lf 8855446076609906966728) (lf 2007157) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 16443416725) (lf 9298276040563618513076)) (node (node (lf 7600842263877932630150) (lf 827446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12416622741) (lf 68725987057693) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 16643981413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1876173) (lf 1612345848116297766) (lf 3547567)) (node (lf 1466531) (lf 52232104534087) (lf 110016824881924623227781164) (lf 3391859))) (node (node (node (lf 13356032135) (lf 133051376877596) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 118761685827734) (lf 1693423836756508760)) (node (node (lf 7674638256168252850316) (lf 1876163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3422904347) (lf 123709890863261) (lf 3457297)) (node (node (lf 88521223397517) (lf 136355683172466) (lf 88521223397517) (lf 88521223397517)) (lf 118210990497927) (lf 66527500755017) (lf 3457359)) (node (lf 56628540153895) (lf 53331750412361) (lf 13577380161132188991568) (lf 3375485))) (node (node (node (lf 10403029131) (lf 1876131) (lf 10403029131) (lf 10403029131)) (lf 7583703085) (lf 53332287234073) (lf 2072701)) (node (node (lf 1220629) (lf 15369617486) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 106390194929471083827036192) (lf 3162407)) (node (lf 10738679950) (lf 14564270279) (lf 136904835670185) (lf 3490145)) (node (lf 11342766217) (lf 132505178595529) (lf 1666395641519816786) (lf 9663963152))) (node (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 7717953587) (lf 123709622395033) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 15033213024) (lf 118207768879251) (lf 118207768879251)) (lf 581699) (lf 8634112179769926238370) (lf 3424567)) (node (lf 10805813393) (lf 6241755211) (lf 129758144512170) (lf 3391851)) (node (lf 129204361732267) (lf 63227757764691) (lf 68727329415253) (lf 138548129792016))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201096216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1053936882281627786) (lf 5973385299) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 126455514972206) (lf 113809185431691) (lf 113809185431691)) (lf 133052988022946) (lf 9150562459341049888920) (lf 8658067577)) (node (node (lf 14429642887) (lf 133055940280416) (lf 14429642887) (lf 14429642887)) (lf 1859779) (lf 860261) (lf 3391803)) (node (lf 88521223381137) (lf 7315628109) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 4764917767) (lf 10469425180) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 48934106587159) (lf 16712130791)) (node (node (lf 82209907429028706310520840) (lf 16241279030) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 170427993702438) (lf 15101305037) (lf 3326211)) (node (node (lf 1270030489893355530) (lf 131956831289446) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 56630687948871) (lf 135805190037703) (lf 3293509)) (node (lf 1482915) (lf 12322848423038629232654) (lf 139104127639725) (lf 3309941))) (node (node (node (lf 9740205152083657170950) (lf 442403) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688270) (lf 53332287348821) (lf 1121531563521933528)) (node (node (lf 3422740499) (lf 16107044931) (lf 3422740499) (lf 3422740499)) (lf 1548349) (lf 6510338135) (lf 3162395)) (node (lf 8117414157133615939732) (lf 8486466157489772093634) (lf 108807456308923179341512744) (lf 3342675)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 132507057856689) (lf 3506557))) (node (node (node (lf 765696608578928779) (lf 16107044899) (lf 765696608578928779) (lf 765696608578928779)) (lf 132503030849709) (lf 119311441764505) (lf 139105067245805)) (node (node (lf 117108525703317) (lf 136353267253326) (lf 117108525703317) (lf 117108525703317)) (lf 138551150149788) (lf 123709622460577) (lf 3391789)) (node (lf 2214830105) (lf 14027399305) (lf 59930565173323) (lf 3342691)) (node (lf 12416524425) (lf 132506252353741) (lf 135806129692851) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 7852466261) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 136351119769646) (lf 113811198713999) (lf 113811198713999)) (lf 7852171315) (lf 16779018394) (lf 8658034801)) (node (node (lf 10330573015638421454856) (lf 15436914790) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1646787) (lf 1908965) (lf 3350935)) (node (lf 1008894837687255184) (lf 15906611405) (lf 68726792478765) (lf 3408241))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 12617996333166656897094) (lf 16577781975)) (node (node (lf 97317584773263) (lf 13826023502) (lf 97317584773263) (lf 97317584773263)) (lf 136901614280857) (lf 14832803997) (lf 3482023)) (node (node (lf 10537361547) (lf 131957099724906) (lf 10537361547) (lf 10537361547)) (lf 98530627489893313900199942) (lf 1108013067185963174) (lf 3342663)) (node (lf 1482925) (lf 13960339598) (lf 8855504637150434525356) (lf 3408249))) (node (node (node (lf 1138699) (lf 13825064995) (lf 1138699) (lf 1138699)) (lf 3288719405) (lf 53332287348761) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 16643981379) (lf 5570453523) (lf 5570453523)) (lf 1024061) (lf 53332555800657) (lf 3293473)) (node (lf 10805797015) (lf 8486466157489704943750) (lf 132506789404873) (lf 3490135)) (node (lf 1035920284480454790) (lf 53331750363153) (lf 132506990739632) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 136903762043081) (lf 139104664527037)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 175925887369248) (lf 123709555343520) (lf 3457327)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3457383)) (node (lf 3154485291) (lf 123709085524113) (lf 1126035163149394098) (lf 9664503824)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 14564368533) (lf 139104933028053)) (node (node (lf 11745222791) (lf 13825065014) (lf 11745222791) (lf 11745222791)) (lf 12685058227) (lf 1810525) (lf 1056881)) (node (node (lf 7969714099905612644488) (lf 16108003440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1745097) (lf 57731273482279) (lf 3473729)) (node (lf 811043) (lf 1695823) (lf 68726792233005) (lf 3506545))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 119311441649815) (lf 13872528070710125199448)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136351858458776) (lf 139103322218709) (lf 3326217)) (node (node (lf 85835946946058649289785356) (lf 133057014022256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 127007486189767) (lf 1908841) (lf 3359055)) (node (lf 1368103) (lf 53331750412365) (lf 62129722695729) (lf 3539321))) (node (node (node (lf 2885902347) (lf 15033172003) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 53332287332377) (lf 16846315755)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 8389107741) (lf 106390194929471084095537232) (lf 3260709)) (node (lf 87971266216078) (lf 7047094345) (lf 136905372803273) (lf 3375457)) (node (lf 10920940892388331929608) (lf 132505178595533) (lf 1990771) (lf 3539327))) (node (node (node (lf 918828892453732493) (lf 11677384750) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 123709622493337) (lf 1139548161054703804)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 175930450772000) (lf 106994141352965631956762658) (lf 3391797)) (node (lf 6509830161) (lf 12175328511995280900106) (lf 138004616011947) (lf 3309929)) (node (lf 7181000715) (lf 8265082710607389065360) (lf 68727597867123) (lf 131951059927056)))) (node (node (node (node (lf 1543626759) (lf 138548666662936) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 1098999269854716052) (lf 9150688575524852891828)) (node (node (lf 1187857) (lf 1876022) (lf 1187857) (lf 1187857)) (lf 16443187381) (lf 68725718556701) (lf 3195139)) (node (node (lf 7969822190145161560200) (lf 16644874360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1876181) (lf 1612345848116068390) (lf 3178821)) (node (lf 1859747) (lf 52232104501263) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 136349911810076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524477583) (lf 135254427492502) (lf 136905775554793)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 172627352502314) (lf 139103322218653) (lf 3162391)) (node (node (lf 121506572230805) (lf 138554706460786) (lf 121506572230805) (lf 121506572230805)) (lf 127008023109831) (lf 66527500754985) (lf 3490127)) (node (lf 30239724199943) (lf 62127843434569) (lf 13577380161132188991536) (lf 3391869))) (node (node (node (lf 11476770955) (lf 15435874339) (lf 11476770955) (lf 11476770955)) (lf 3288670225) (lf 66526963769369) (lf 14020102025498824900700)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 8389107741) (lf 106390194929469984315408416) (lf 3309863)) (node (lf 10738647182) (lf 15638012103) (lf 8855486620552901755048) (lf 3514795)) (node (lf 15637749927) (lf 114912858284177) (lf 1666395641519816754) (lf 10939924496))) (node (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 3691405331) (lf 136904298930329) (lf 1056863)) (node (node (lf 10268893319) (lf 15369764960) (lf 10268893319) (lf 10268893319)) (lf 614467) (lf 8929260084949279064226) (lf 3473719)) (node (lf 15100813469) (lf 7315497035) (lf 137454793089194) (lf 3441003)) (node (lf 129204361715851) (lf 63227757748243) (lf 68727329415221) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (lf 1053937981793255562) (lf 6241820755) (lf 112434676557187076642734132)) (node (node (lf 9731956871) (lf 128654538260526) (lf 9731956871) (lf 9731956871)) (lf 133052920774802) (lf 16846135451) (lf 8658067569)) (node (node (lf 963853893275631750) (lf 136354475212896) (lf 963853893275631750) (lf 963853893275631750)) (lf 630857) (lf 893029) (lf 3440955)) (node (lf 123705863938201) (lf 14832771277) (lf 62129722712141) (lf 3342701))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 52232775720983) (lf 16712130775)) (node (node (lf 82209907429036952849072140) (lf 16643981366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 170427993702422) (lf 16980386013) (lf 3350935)) (node (node (lf 10537361555) (lf 133056342933606) (lf 10537361555) (lf 10537361555)) (lf 47834057990151) (lf 127008828350631) (lf 3342661)) (node (lf 1417385) (lf 114912858267791) (lf 139104396091597) (lf 3342709))) (node (node (node (lf 110511187370119) (lf 1335350) (lf 110511187370119) (lf 110511187370119)) (lf 96768768655502) (lf 66526426882133) (lf 1121531563521933496)) (node (node (lf 5570224147) (lf 16107724912) (lf 5570224147) (lf 5570224147)) (lf 499765) (lf 6510338127) (lf 3277083)) (node (lf 8117414157133615939724) (lf 7896134315035445444742) (lf 108807751456828358694338600) (lf 3359063)) (node (lf 96218610196615) (lf 53331750395921) (lf 132507057660081) (lf 3539325))) (node (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (lf 97318524493969) (lf 123709622509769) (lf 139105067245757)) (node (node (lf 954848893111279762) (lf 138552290541646) (lf 954848893111279762) (lf 954848893111279762)) (lf 138551150084252) (lf 123709823844560) (lf 3359023)) (node (lf 53328528777241) (lf 15638143177) (lf 59930565173291) (lf 3359079)) (node (lf 15637881001) (lf 123709085556881) (lf 134706483716275) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 7852499029) (lf 139104664576213)) (node (node (lf 11745222795) (lf 138550143057966) (lf 11745222795) (lf 11745222795)) (lf 7852236853) (lf 16779018394) (lf 8658034785)) (node (node (lf 119307280507029) (lf 15704342629) (lf 119307280507029) (lf 119307280507029)) (lf 1679555) (lf 1941733) (lf 3375425)) (node (lf 319523) (lf 14832738445) (lf 59930564993069) (lf 3441009))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 12617996333166656897046) (lf 1117028513516142806)) (node (node (lf 114909770817679) (lf 14362001475) (lf 114909770817679) (lf 114909770817679)) (lf 136901614182553) (lf 16980353229) (lf 3547567)) (node (node (lf 1269907) (lf 133056611369066) (lf 1269907) (lf 1269907)) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3162443)) (node (lf 1876141) (lf 114363102445710) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 1812062219) (lf 13825761358) (lf 1812062219) (lf 1812062219)) (lf 26941189365777) (lf 66526426882121) (lf 16980599027)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (lf 4094074909) (lf 53332555800609) (lf 3178789)) (node (lf 10805797007) (lf 1646665) (lf 132506789404841) (lf 3539287)) (node (lf 3288670247) (lf 62127843385361) (lf 132506990543024) (lf 3441023))) (node (node (node (lf 774704907479523466) (lf 16644333688) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030800529) (lf 119311441666201) (lf 139104664395965)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 175930450870320) (lf 1859683) (lf 3506479)) (node (lf 2214797329) (lf 58829174317131) (lf 1630362445917274154) (lf 3506535)) (node (lf 7181017131) (lf 132505178546321) (lf 1126034063570518194) (lf 15369109520)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 16443482325) (lf 139104933028021)) (node (node (lf 13892706439) (lf 14362001462) (lf 13892706439) (lf 13892706439)) (lf 16443154611) (lf 68725987057749) (lf 1056865)) (node (node (lf 7969822190145161576596) (lf 16241279077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1876169) (lf 57731273252903) (lf 3506497)) (node (lf 1368227) (lf 44535523139655) (lf 110016382146554406048989228) (lf 3539313))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 135804116066455) (lf 1693423836756607080)) (node (node (lf 7674566190327676371080) (lf 1876035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136351858360472) (lf 123709890928797) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 136355548954736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 113812943986823) (lf 66528037642343) (lf 3408207)) (node (lf 30239724216359) (lf 62127843434573) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 5033385995) (lf 15033720928) (lf 5033385995) (lf 5033385995)) (lf 7583703087) (lf 66526426865689) (lf 2056435)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 4094074909) (lf 106390194929471084095537184) (lf 3309861)) (node (lf 87971266216078) (lf 7047159881) (lf 136905372803241) (lf 3408225)) (node (lf 11879653543) (lf 114912858316945) (lf 64329148555347) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 136903762026649) (lf 1139548161054572732)) (node (node (lf 10256777027746147745798) (lf 136353804124246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1441222253529661472) (lf 106994141370980030466244642) (lf 3359031)) (node (lf 10625756950164750401552) (lf 1679437) (lf 137454793089250) (lf 3342697)) (node (lf 90068884478223274941366282) (lf 8855378520966094717072) (lf 66528306159701) (lf 133050571571216)))) (node (node (node (node (lf 2617368583) (lf 10469269532) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 1761367) (lf 9298262528114529304756)) (node (node (lf 26940249612303) (lf 15435874358) (lf 26940249612303) (lf 26940249612303)) (lf 12685058197) (lf 68725718491165) (lf 3219847)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 1026937276964864194) (lf 1612345298024710182) (lf 3195205)) (node (lf 368681) (lf 12322848423588720623686) (lf 132507057873101) (lf 3539315))) (node (node (node (lf 13745036271623) (lf 138548935098396) (lf 13745036271623) (lf 13745036271623)) (lf 96218744414351) (lf 1108004270018969750) (lf 136905775554777)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 172627352502298) (lf 139103053717661) (lf 3211543)) (node (node (lf 121506840682637) (lf 138555109113976) (lf 121506840682637) (lf 121506840682637)) (lf 118211393151111) (lf 57731273269289) (lf 3162451)) (node (lf 56628540203047) (lf 62128917192783) (lf 13577380161132188794928) (lf 3416479))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 66526426767385) (lf 14020102025498824900668)) (node (node (lf 29139004497941) (lf 128656685744206) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971869) (lf 123709890961617) (lf 3424553)) (node (lf 10335993998) (lf 13490512009) (lf 9150634525732254580904) (lf 3539297)) (node (lf 12416589993) (lf 132506252353743) (lf 1666395641519685682) (lf 95667175669776))) (node (node (node (lf 43433863536647) (lf 123156980039726) (lf 43433863536647) (lf 43433863536647)) (lf 7717969971) (lf 136903761928345) (lf 25636634718)) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (lf 680003) (lf 8929278099347788546210) (lf 3506487)) (node (lf 10805780625) (lf 5167996941) (lf 1126029664987136170) (lf 3457387)) (node (lf 783720904639398026) (lf 12470386349580669698066) (lf 68727597867093) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 7852433491) (lf 139104933028083)) (node (node (lf 11745239183) (lf 131953073193006) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 2048220) (lf 8658067553)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 696393) (lf 958565) (lf 3473723)) (node (lf 123705863938193) (lf 15906513101) (lf 62129722712109) (lf 3285391))) (node (node (node (lf 79187223900077411688054791) (lf 13087506460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189349415) (lf 48934106488855) (lf 16577880295)) (node (node (lf 114908697059469) (lf 16912449590) (lf 114908697059469) (lf 114908697059469)) (lf 170427993604118) (lf 15101304989) (lf 3416479)) (node (node (lf 10537361547) (lf 136354877866086) (lf 10537361547) (lf 10537361547)) (lf 56630151012359) (lf 135805189808295) (lf 3162439)) (node (lf 1482921) (lf 13960339654) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 1335363) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 53332287348809) (lf 1121531563521802424)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 499757) (lf 6376054863) (lf 3391773)) (node (lf 8117414155484147122316) (lf 8486430125394151096454) (lf 108807751488355205353373736) (lf 3424599)) (node (lf 127005338427527) (lf 62127843418129) (lf 132506789224625) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 16241279011) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849705) (lf 136904298930391) (lf 139105067180221)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094042145) (lf 123709823844512) (lf 3408175)) (node (lf 2214830097) (lf 14564270217) (lf 58830516477995) (lf 3408231)) (node (lf 15637749897) (lf 132505178579089) (lf 1126035163149394146) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 14832836821) (lf 139104664576181)) (node (node (lf 13892706443) (lf 548918) (lf 13892706443) (lf 13892706443)) (lf 11363716799950764785684) (lf 16779018394) (lf 1056889)) (node (node (lf 101715631349911) (lf 15705350250) (lf 101715631349911) (lf 101715631349911)) (lf 1745091) (lf 2007269) (lf 3408193)) (node (lf 352291) (lf 15906480269) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 10134610055) (lf 10469810204) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 97317584773261) (lf 14362894422) (lf 97317584773261) (lf 97317584773261)) (lf 101716906541208) (lf 14832738461) (lf 3383707)) (node (node (lf 1269899) (lf 136355146301546) (lf 1269899) (lf 1269899)) (lf 98531217821732469624815622) (lf 1108013067185733798) (lf 3244363)) (node (lf 1876149) (lf 13893157006) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 2885804043) (lf 14362001443) (lf 2885804043) (lf 2885804043)) (lf 3288719401) (lf 66526426882073) (lf 16980599019)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 8389107765) (lf 53332555735073) (lf 3195173)) (node (lf 10805764239) (lf 7047028807) (lf 136904835915977) (lf 3244381)) (node (lf 7046766631) (lf 62128917192721) (lf 132506722107568) (lf 3473791))) (node (node (node (lf 918828891648401546) (lf 16912449571) (lf 918828891648401546) (lf 918828891648401546)) (lf 797232803100295312) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 175930450870304) (lf 63229100089443) (lf 3522863)) (node (lf 53328528744465) (lf 58829174300683) (lf 1630361895557480490) (lf 3539303)) (node (lf 3154468875) (lf 132506252353681) (lf 1126035163082145970) (lf 126453501706256)))) (node (node (node (node (lf 873787397950750854) (lf 133051108442136) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 14832803989) (lf 136905641074869)) (node (node (lf 13892968591) (lf 15033172022) (lf 13892968591) (lf 13892968591)) (lf 12685090997) (lf 68725987057741) (lf 3162371)) (node (node (lf 7969822186296669536392) (lf 16242221170) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1745101) (lf 1612345848116297798) (lf 3522881)) (node (lf 1400995) (lf 52232238784583) (lf 110016824868412175078228012) (lf 3359091))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 135254427492550) (lf 1693423836756607064)) (node (node (lf 7674638247921714299016) (lf 1597541) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094058539) (lf 139103322218701) (lf 3375377)) (node (node (lf 85837127663781805736280076) (lf 138554572243056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 127008023060679) (lf 62129454243913) (lf 3440975)) (node (lf 56628003282983) (lf 44535523155985) (lf 62129454063665) (lf 3219847))) (node (node (node (lf 5033517067) (lf 1876003) (lf 5033517067) (lf 5033517067)) (lf 62125695688721) (lf 66526963769417) (lf 2056427)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 8389107765) (lf 106390194929471084095471648) (lf 3326245)) (node (lf 10738679958) (lf 14027399367) (lf 132506789159081) (lf 3440993)) (node (lf 12416524455) (lf 123709085573321) (lf 64329148555315) (lf 85771570872336))) (node (node (node (lf 25839664226311) (lf 13087653934) (lf 25839664226311) (lf 25839664226311)) (lf 63225610018867) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (lf 1597507) (lf 133606435250403) (lf 3408183)) (node (lf 10805813401) (lf 5436448843) (lf 1126029664987136170) (lf 3359083)) (node (lf 96218878664843) (lf 8855446076609772716176) (lf 66528306159669) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 52232775721043) (lf 9298276040562678857908)) (node (node (lf 44532435656719) (lf 15704342582) (lf 44532435656719) (lf 44532435656719)) (lf 16443220149) (lf 12839492372788570325020) (lf 3260675)) (node (node (lf 1946378259) (lf 16913309820) (lf 1946378259) (lf 1946378259)) (lf 1630279) (lf 135805324288167) (lf 3227973)) (node (lf 10773348927599370633250) (lf 12322848423588720623630) (lf 132507057873069) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 11677319203) (lf 22541666230281) (lf 22541666230281)) (lf 792729753094504590) (lf 135254360244374) (lf 136905775554745)) (node (node (lf 1204243) (lf 15704342595) (lf 1204243) (lf 1204243)) (lf 172627352436762) (lf 139103053652125) (lf 3293463)) (node (lf 121508719730837) (lf 127007486173319) (lf 66528037642313) (lf 3277139)) (node (lf 56628003266567) (lf 53331750412305) (lf 13577380161131920359472) (lf 3441021))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 123709622509781) (lf 14020102025498824769596)) (node (node (lf 46731190542357) (lf 131955220676686) (lf 46731190542357) (lf 46731190542357)) (lf 139100905906333) (lf 123709890961569) (lf 3162411)) (node (lf 1318945) (lf 14564335817) (lf 9150666052578913616040) (lf 3162467)) (node (lf 11879653513) (lf 123709085573265) (lf 1666395090623021106) (lf 9664118800))) (node (node (node (lf 9961593089371192508422) (lf 11677769774) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225610002451) (lf 9150593986187843240136) (lf 2056439)) (node (node (lf 118207768879239) (lf 128657893703776) (lf 118207768879239) (lf 118207768879239)) (lf 811075) (lf 1876069) (lf 3522871)) (node (lf 15100813465) (lf 6241787981) (lf 137454725906602) (lf 3539307)) (node (lf 1053937981860438178) (lf 12470512450370236071954) (lf 68727597867061) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fe12f82550fb9 0x25061de84c50739 0xeaa4a1c35f0639 0x1d924a2c3af06ae) (w 0x1ebc37449478f92 0x23f429a89049293 0x25363e4870c9297 0x24d4480845b1029)) (q (w 0x1c5e3568716929f 0x1c444a8c7af0f59 0x1eb43d7878c92a7 0x255612f82f28f1b) (w 0xc724abc4f70a51 0x1f24372446d88da 0x256e29a863292b3 0x257635787c70cf9))) (q (q (w 0x18da4afc7c90f51 0x1d4a3d6c6a90f5a 0x1f243e349618f92 0x259633e875312c7) (w 0x251c3d4496789b2 0x25ae3e4870092d3 0x14744b6c6ab0ed5 0x258e4b187a892df)) (q (w 0x1bd24b8c94d0dc9 0xc0c2ba495f92be 0x25d60ed855e92e7 0x1f1c4bbc7c90f11) (w 0xf541ed831c92f3 0x1c7c3d3878087ab 0x8ba2cbc3090b2e 0x25643c44781837a)))) (q (q (q (w 0x25f612a82f292f7 0xeba3e8c7d10cf9 0xb2441b497f863e 0x56c06981589303) (w 0x261607d815a9307 0x10f24c3c0fd0875 0x4b4245498981fe 0x26360f882309317)) (q (w 0x56a4c7c70d05e5 0x14842ae49918302 0xb2c176499386b6 0x9541178971132b) (w 0x173c1c385ca932f 0xd5c1af843c9333 0x26764bb87649337 0x267e31c878d0b75))) (q (q (w 0xd5c1a383d30639 0x268e4b5870c9343 0x17aa4d2c59b0b91 0x166c2ba49a78c0e) (w 0x26ae23c84ea9353 0x26b63dd87bd0ea9 0x1a024d7c3dd09d5 0x3f40ad49b18c56)) (q (w 0x26d607e81569367 0x25c0ac49b790f6 0x22bc42880169373 0x44a4dec08d1377) (w 0x5a4dfc46901fa 0x21c4468888d011a 0x270e35787b89383 0x1c544e2c75b0eb1))))) (q (q (q (q (w 0x1ce24e4c4d7138f 0xfa427547398f22 0x1cee3ad873a9397 0x1aa437c49cd8dda) (w 0x1eec3de870e939f 0x274e3de870293a3 0xbc24eac689120d 0x234400b49c99392)) (q (w 0x22cc00b49d790e2 0x1a9439249d990aa 0xc724edc6d70612 0x12dc25989dd87ae) (w 0xe9a4efc4e709d6 0x128c4ee49e18676 0x1f363e6867c93bb 0xc7425b83d109d1))) (q (q (w 0x278e4ef847908e6 0x12de25b84b30639 0x10da231c46308d9 0x278c469446d8c52) (w 0x1944252848c93c7 0x279e35586ea93cb 0x26fa4f4c7130466 0x23c46a49bf82fe)) (q (w 0x23c00b49eb93b2 0x130c457885111a6 0x131c47349ed93d6 0x27b64f689ef898a) (w 0x27c646a809710f9 0x130c469809710f5 0x130c43e49f393e2 0xf4418e49f590f6)))) (q (q (q (w 0x216642c801693ef 0x4bc00b49f9863a 0x21444fec12d13f7 0x1bd24ffc4c7115e) (w 0x254c31b4a018f92 0x2816500870c9407 0x143c3384a07854e 0x12942434a098a1a)) (q (w 0x1d1a506c6511417 0x1f243a247478f5e 0x5a507c7a90e8b 0x1f3a508c891108a) (w 0x19f43758a138f22 0x1bba50ac2330dd7 0x12b418e46ef8d5a 0x225422488a4942f))) (q (q (w 0x1d143a94a19912e 0x28763de87ba9437 0x56250fc4a10639 0x25c1214a21811e) (w 0x23ac42881b09447 0x289e38d8308944b 0x28a6286850f0ce5 0x21c648f88710361)) (q (w 0x1a960cf86a50dad 0x191a36bc0f702ad 0x271c1784a2b8c0e 0x23c0468878945b) (w 0x28c6180843e945f 0xbd644b8a0705e9 0x1a02519c09702b9 0x274c37b4a358ca2)))))) (q (q (q (q (q (w 0xaa451cc2bd146f 0x28f64d684da9477 0x15da51fc6070bd1 0x27a41784a4189ee) (w 0x291609681569487 0x135a523c12d002d 0x1f243994a498986 0x292e3b4851a8e67)) (q (w 0x293647283dd126d 0x293e31086070c85 0x23b2525c6a91495 0x2412528c8f10a92) (w 0x2412529c68b0d22 0x1be252ac6950d1e 0x4fc07449499292 0xd2209fc29d082e))) (q (q (w 0xb2441e4a578602 0x25343e34a598596 0xb6c4a6c67d05e2 0x2976164883294b7) (w 0x223252fc2c91071 0x14c2530c82105b6 0x146a531c3010606 0x26742df4a658a6a)) (q (w 0x210443b8016933b 0x105c09d80e894cf 0x213400b40cf819e 0x13bc47f40e99156) (w 0x142428785e68277 0x172c1b0855c94d3 0x1a3449a4a6b8b9a 0x1912529ca531202)))) (q (q (q (w 0x11fa536c50b0a1e 0x173a537c3150636 0x1e3a538c35f06ca 0x11244454a738d56) (w 0xe1c2d74a7590f6 0xc5c1fb4a778a1a 0x17cc31b4a798626 0x29f64a585b894f7)) (q (w 0x18e23bbc7c90eed 0x27ea53fc5b90f1a 0x56c0ac80fb01ee 0x2a0e19f83ac9503) (w 0xafa542c039075d 0x20b4543c2d303e2 0xaca544c11d0252 0xeba159c2b5034e))) (q (q (w 0x94c17942b5806e 0x15962b2865c9517 0x19ec12989e905e5 0x2a3e33f8490951b) (w 0x1ebc3cd4a91825a 0x1f263e487969527 0x5dc0ab4a958e1a 0x2a660ee826e952f)) (q (w 0x5a54dc3010871 0x27441774a9d812a 0xb6c550c65f153f 0x2a8e33d816b0932) (w 0x2a963cc87bd0ded 0x176c32f89c30f2d 0x270e33d827d05a6 0x1302553c33d075d))))) (q (q (q (q (w 0xc3c24384910252 0x270a554c67f061a 0x4b42484aab8932 0x2abe3d48638955b) (w 0x23c04a8a911375 0x40c08080169563 0x2ad62e6892a9567 0x249255bc50d0b59)) (q (w 0x23ca55cc62b0c52 0x2aee55c88ed0c4e 0x19ec2c1853514fd 0x34c08189fa94ff) (w 0x1eaa4fdc15b02b2 0x2a4400b4abd943a 0x2b060478095157f 0x6cc0de824510f9))) (q (q (w 0x2b1613e82a49587 0xb2c563c70d05dd 0xbbc4d182bc9593 0x5c454088089597) (w 0x2b12566c85102be 0x2b3e38686af0dea 0x2a32568c2cb05de 0x25241514a8d82e6)) (q (w 0x9f40f8823515a7 0x22454687e695ab 0x2b5e0de8ad4951b 0x1b3456cc7b50d2d) (w 0x18d256dc19f0006 0x2b544814add8a66 0x17d431b4adf80ea 0x2b8e03a8ad495c3)))) (q (q (q (w 0x21a447088c91581 0x2b7e56f84c515c6 0x2b7e56f827d1259 0x234a571c45b0c6d) (w 0x27bc03a84c3151a 0x10941534a8d8c52 0x1aa43d486f90c6e 0x1b9437485f10d5e)) (q (w 0x13e40f882350bda 0x23ec47f88e7120a 0x18845548a8d10aa 0x19fc1398adf0c52) (w 0x1b9628880750cf6 0x8d4546c1f111fd 0xa8c37c86a90dd2 0x237256fc0750dca))) (q (q (w 0x131446088611582 0x1aa4374823503e2 0x1d437282a30df2 0x1ef43cc46e595be) (w 0x24c55689d88df3 0x2b7e33f887d011a 0x21e40498a9101d1 0x210455f4ae5945e)) (q (w 0x2aa45728097012a 0x2afe56f84c5145e 0x2a9415246e58dca 0x6f455f4aa58bb6) (w 0x109415246e58dca 0x1a9c3d486f70c6e 0x19ec3cb87990d5e 0xa944af8636884b))))))) (q (q (q (q (q (q (w 0x1774214841f157f 0x9f4212c67b084a 0x2414573c5f30853 0x188c48188e715d3) (w 0x241c47e86270c56 0x22f45604aeb8dca 0x131431588db10ba 0x2bbe12485cc95db)) (q (w 0x130c2628ab111a5 0x1b963728aeb15da 0x23b42f9862311e9 0x224a575cabb11ee) (w 0x1b9444888451582 0x9241794aed898a 0x2bce0f8823495e3 0x1b963728aed112d))) (q (q (w 0x23d2576c5d30c59 0x23b257ac9270c56 0x2bd657a86230c4a 0x23ca57bc3b1074d) (w 0x23d257cc6210c4a 0x2bee57c89390c52 0x2bf644a86291145 0x2bfe118897105e1)) (q (w 0x2c0633d82530596 0x1a5c0014b0383e2 0xd5c52b4b058d32 0x140068104960f) (w 0x1eb63d687be9613 0x2bac57a865f08b6 0x136a585c8f70cf6 0x274c3b34b0d88b6)))) (q (q (q (w 0x9f428c82bb161f 0x136c22d8afb09de 0x172c2e685330762 0x19842c0858311e2) (w 0x2c4633d87530f72 0x2c443738249045d 0x1c0438186af0d4e 0x2c460f881bd057e)) (q (w 0x5723c5ca1d0f15 0xec41d54b139612 0x2c5e01b83ac962b 0x262a58cc5f10cb9) (w 0x4bc5894b1b8cfe 0x2c762f985dc9627 0x2c7e38389e7045d 0x18e2590c12d13b1))) (q (q (w 0xeaa4afc2a712be 0x3ec583c3af160e 0x2a244d182f09647 0x912592c67b04a6) (w 0x2764592887d150a 0x2c8c0ae812f025a 0x2a040be815f0fd2 0xb2c4f788d510aa)) (q (w 0x4a44164a818a22 0xbbc0af816302b2 0xa9c37a86af0e1a 0xb2c540880b01de) (w 0x225c473867b1586 0x2b0e10982029503 0x4bc0968a8513b1 0x2c963de86e6950b))))) (q (q (q (q (w 0x2c7c5444b278e06 0x91c43e81bd03e2 0x21540978ac3150a 0x2a16124889711fe) (w 0x6cc0de824710f9 0x57c5898ac305ea 0x5740ac80eb1646 0x215433d82cb150a)) (q (w 0x144444b89ef11aa 0x2aa43728a810492 0x240a17ac8ff120e 0x23f4313862315d2) (w 0x239c483889705ea 0x14ec01f81d285eb 0x67c07a86dd0fce 0x1b3435e86a90162))) (q (q (w 0x1a7438882a7075a 0x9240d980390d32 0x91c34b869b05de 0x2bec43d80030486) (w 0x7c40f681f31576 0x9f413a827b03d2 0x1bd438082bd057e 0x213c45688e90cf6)) (q (w 0x2b1a01fc8950032 0x19ec0ad803f0d5e 0x2b0c122403f8596 0x2c4443d81d3848e) (w 0x3ec01a88091616 0xb2c24c8895007e 0x4b409480171056 0x2144477811d025e)))) (q (q (q (w 0x2b344f788d311ee 0x2aa437282f50986 0x65c123403f951e 0x74e0e982f5832a) (w 0xbbc34bc9a3057d 0x2aaa34ec67b0596 0x21a440f84ef0be6 0x21b4430884510ba)) (q (w 0x2a9c4eb89d9002e 0x1b760f8888a8d7b 0x4bc09681290d79 0x18a431586250dca) (w 0x1af65478aa9007e 0x17cc2628aa31051 0x240c26288e09347 0x225c26288929503))) (q (q (w 0x241426288e2950b 0x239426289069513 0x2aae13e85da9547 0xbbc38686af0f2e) (w 0x27ec27782db02be 0x215447f88fd105a 0x2a14315867b1346 0x2a043128a890be6)) (q (w 0x4a42484acd8c52 0x1af4551867f159a 0xfe01f86e51552 0xb0235ec3d90639) (w 0x6f411a46e584fa 0x1ab63568708959b 0xb4c2ba85810cc1 0x23dc41584fb0932)))))) (q (q (q (q (q (w 0xebc19e833f11d6 0x1c26261867b0cfe 0x2a24574c5f30cbd 0x20a4312849905a6) (w 0x5c38488d31546 0x19ec554812d0252 0x174c26184c5007e 0x1264169865e8e13)) (q (w 0x1843844b0b8cf6 0x1c0435787b9032e 0x234c31288e28e13 0x2c7e27d85749623) (w 0x21e2384c709151d 0x4b400b8093012a 0x2aa402f8197151e 0x2c7a591c4c50e12))) (q (q (w 0x6f40fe890b042e 0x2aa45918225046a 0x65c01f867f0c56 0x1a9c37385d303d2) (w 0x1c2402f80750e06 0x2c8e2768574963f 0x7f457582170bb6 0x27cc1128235037a)) (q (w 0x130c262803f0cfe 0x1b9c13e81e9032e 0x1aa43cd87030d4e 0x1c2402f80750e0a) (w 0x4742484709963e 0x19fc38486e50f37 0x3ac0ae470983d2 0x5c04b8aa6963f)))) (q (q (q (w 0x2a3c030812d03fa 0x2a9e27d8575042e 0x19fc315889b1126 0x174c5548895032e) (w 0xfc38484c3098a 0x160459185168e13 0x136c58586610c62 0x57c3a987b90ece)) (q (w 0x1c0c0ad86af0d4e 0xc7c01b83b10e02 0xb4c1d783ab057e 0x26ec41580950932) (w 0x474030812d0252 0x19fc47b88d3151e 0x7a4262803f0cf6 0x130c3848afb1576))) (q (q (w 0x238448b8aa69617 0x19fc5548b0b0c52 0x14440cb84c5007e 0x1c2626187091576) (w 0x245c43484fb0afd 0x6f428e4aa78cfe 0x91c3b2887b1617 0x1ee418f80390d5e)) (q (w 0xb4c04a8661075e 0x4bc249882b1376 0x1244243812d0252 0x15fc2bd84ed0b02) (w 0x2a9c31488f711a6 0x2aec57e85111552 0x131401f867b0cfe 0x196a3b2c7090986))))) (q (q (q (q (w 0x1abc24687b90926 0x176c4f68797025a 0x22541d7827d012a 0x1604288852315d6) (w 0x15fc2bd84ed09f6 0x23ac42888f711a6 0x131401f867b0cfe 0x1d942e987090986)) (q (w 0x142427d45239552 0x25ac3dc47978336 0x18ac3cb857e90a3 0xfc33f8aa90a46) (w 0x148e3b285d30e12 0x121a384c6ab0df5 0x1ee432f87658926 0x9f415e87010d5e))) (q (q (w 0x148c483867b0cfe 0x2aa60f482be954f 0x15ec3dd85810cb9 0x1a7438781e90d4e) (w 0x2540ad815f05de 0x240c31489ef11aa 0xfc33d867f154e 0x912553c523120e)) (q (w 0x85c0fe8a770b8a 0x27bc1d788d494ef 0x27640a88103006e 0x2bf6291812d025e) (w 0x19fc2bf8a770ae9 0x57c34e890694ef 0x25bc3e0469d8a46 0x160443e8661037a)))) (q (q (q (w 0x1a740f4857b048e 0x29dc27684870926 0xc7c01c833f11fa 0x27bc46a83af0756) (w 0x215401f867b0cfe 0xfe2918897120e 0x18a448285f31205 0xfc0ad469d8c4a)) (q (w 0x1a744f788d5012a 0xb4c44b8afd154e 0x4a4097882d13b2 0x4742918907025a) (w 0xd841f9403f951e 0x15fa291c5cb0b9a 0x17cc212469d80be 0x235426188d2884b))) (q (q (w 0x1c0416482ba92df 0x18e253bc7890d5e 0x166c2bb4aa78a6a 0x24041e08a7c8aef) (w 0x29f633d85810b36 0x91a355c6ab0e25 0xa8c16081b303d2 0x912380c6f50e02)) (q (w 0xb245654afd8072 0x6f443e4acb8cf6 0x1bd413e87010546 0x1aae355878e8e03) (w 0x1e3e2f882c30ce9 0x2b2a591c59b0ce1 0x24c00b4b2984fa 0x2acc0ab812d03fa)))))))) (q (q (q (q (q (q (q (w 0x65c2d189fb00be 0x19fc3cb857f0aea 0x7f24fdc6290c56 0x2cae2bf85750b46) (w 0x13ea596c27d0bbd 0x1242597c6230c42 0x2cce33f8b31829a 0x2c4c00b8afd03f9)) (q (w 0x12a40be80b11636 0x166c2d0831d07ee 0x15d40cb850d0b46 0xd5c180867f0afe) (w 0x285a57ec3af0756 0x2c6e2438a178952 0xc0433f8afd0a12 0x2bf61d783ab06ae))) (q (q (w 0x4b425484ad13f1 0x2a3c19e8487025e 0xeac180835715fa 0xfc33f8b33075e) (w 0x2cce4fe849095fb 0x16e259ac67f0672 0x14d413e83cf14ee 0x236c41488df0fca)) (q (w 0x1c0253bc67b11aa 0x23f43f48a7d12ee 0x8dc05b8a77098a 0x10e41af83670076) (w 0x52c03881fd002e 0x124408e812f025a 0x2a043128a89150a 0x16040f484b115fa)))) (q (q (q (w 0xc7459a859b0b46 0x12b425485750a1a 0x1e5c2bf8197007e 0x2de33f86290c56) (w 0x1c0645984c51155 0x20b205bcafd016e 0x2a140af84c51652 0x4743148afd1502)) (q (w 0x19fc05b848d0252 0x25dc594882892ef 0x2dc246811d0252 0x19fc3148a851502) (w 0x25ba05bcafd02be 0x2cc405b496f93de 0x2de33f8afd12de 0xdc4dd84c313b1))) (q (q (w 0x27ec4b74977886a 0x25dc1d78a778e02 0x5640ad812f025a 0xfa4bbc0b7007e) (w 0x2caa53bc0b714ee 0x19fc4fd88490606 0x27ec55689ec93f7 0x29dc0478095012e)) (q (w 0x25dc05b803f0cfe 0xbbc50282a4816f 0x27ee592879892ef 0x285a53bc3311635) (w 0xebc24383010662 0x1e443be4a7d8cfe 0x90a57ec7070efb 0xd40e54b2583aa))))) (q (q (q (q (w 0x2cae121824703aa 0x4bc096885914f9 0xcf421a815d0602 0x74c0308246886b) (w 0xa8c384876a94fb 0x29f443e47098a3a 0xfa59bc1b3037a 0x2cd418e4435886a)) (q (w 0xc0442a88fb166b 0x213446c8b349673 0x12a42568b39098a 0xfc33f8435090e) (w 0x2c3c37244358602 0x9f415e484d8a3a 0x2ce63de8778966b 0x13140744b3b8dee))) (q (q (w 0x7b40cf4b3d93b2 0x1b9436685f70a76 0x1c0c34c8ae30c72 0x1abc35387270f52) (w 0x1c2437a86f70656 0xd9c01d81b30546 0x118c18e8807069a 0x10e420784ad0882)) (q (w 0x107433d867f090e 0x235c454884b0032 0x131446d84ef11b2 0x237413e83af0c56) (w 0x2a1405b803f098a 0x18a454086251512 0x4b459e8103023a 0x10d41d78a8f025e)))) (q (q (q (w 0x16042f886728d33 0xaf42b485db0586 0x1a9c38187790f32 0xa8c38486f70732) (w 0x2354277827d166e 0x47434c88ff11fa 0xebc5428a81151e 0x18ac05b803f0cfe)) (q (w 0x1c0234cc4350c52 0x10d621a8699075e 0x1a6633f84a9090d 0x1c0e15f8afd0ad5) (w 0xfc33f88eb1635 0xebc1d583570602 0x2c6a384c43512de 0xd5c38484c311f6))) (q (q (w 0x19fc1d783ab0602 0xfe21a896f007e 0xaea21ac5810ced 0x152c2e447098d5a) (w 0x1e664bd82308e4f 0x25ee01f8ab112dd 0x2a72558ca170919 0x22444228a85011e)) (q (w 0x2a762c085c8908b 0x237257ec4150ced 0x23042628017012a 0x131446d4b3791fe) (w 0x2b5c4644b3f91fa 0x18ac03a8017117a 0xfc59b88450c52 0x2b5c59f4b41816e)))))) (q (q (q (q (q (w 0x2cdc5a080951502 0x2114314862b00ea 0x124259bc0b7007e 0x2d0601f867f00ba) (w 0x218442e8ad710d1 0x2a444228b41166e 0x18ac01f8075016e 0x1cf205bc97b0c52)) (q (w 0x25ee38d873d8f6a 0x299a56bc30907fa 0x28bc04a8097155a 0x2dc56f84c515ca) (w 0x25ba05bc03f0cfe 0x130c45988551582 0xfe05b803f083a 0x239205bc7b50e59))) (q (q (w 0x2334523472d8be6 0x277625089dc90ab 0x1392517c4e709d6 0x25c5334a4787ba) (w 0x2544c24ac1812a 0x255633d8954930b 0x2b7e44382530fe5 0x2b7a572c44f0c71)) (q (w 0x2b7a59bc22504aa 0x19ec5534adf927e 0x2d0e0d982a69683 0x121a5a2c5830cc1) (w 0xf5c1e88b47943e 0x2d2e27084869693 0x1da42b783990a39 0x1ba435386a90ef2)))) (q (q (q (w 0x13bc0f882350dce 0xd401c843e8733 0x1aa632a84908d4f 0x1da2373c5830b79) (w 0xcec1d747698f5e 0x2d36251831c8ef3 0x10ec5a7c40f0639 0xeaa4cdc3851336)) (q (w 0xcc41d34b51812e 0x17340f0855c96a7 0x104418e4b558b92 0x117c232831c96af) (w 0x2d6e19e843e96b3 0xc725aec17b09d1 0x2d6421c4b5f88ee 0x2d8e33f848696c3))) (q (q (w 0x190c324829b0c39 0x2d9e2508b4c96cb 0x270a5b4c44f0c6d 0x4bc2444b6b8be6) (w 0x2dbe198843696db 0x121a51bca370549 0x7942ad4b718caa 0x91a5b9c6430c8e)) (q (w 0x7a42bf4b7583f6 0x2de6030849096ef 0xeba4fbc3d713ed 0x2dee180849102a2) (w 0x95c0f887990b79 0x230403a8ac10b06 0x194432b83af11a2 0xf743f188c516f6))))) (q (q (q (q (w 0xc041d383b107be 0x1e6633d8011002a 0xeba1d4c0890751 0xf741d34b7b812e) (w 0x20143fe801696fb 0x2dfe13e8a368ffb 0x2b6438d4b818dca 0xf438dc3090006)) (q (w 0x42c06f80db0082 0x2b6a01ec1610212 0x1462020c27504f6 0x19ec29a81bd133a) (w 0x4260d0801681bf 0x562085c3e90639 0x7c438141a18102 0x2676019843e8e07))) (q (q (w 0x120c275838509cd 0x1b9256cc311062e 0x131c46c46e5964e 0x131c4dd4b8391d6) (w 0x276c0cf4b8581d2 0x13a41af84e693b7 0x19c25c4c4a5170f 0x131c4554b8b8822)) (q (w 0x128c18e8b8d915e 0x131c4774b8f8942 0x131c3f24b9191ba 0x131c43d4b938fce) (w 0x131c46f4b9590f2 0x6f44444b9791e2 0xa94153827d124a 0xbcc38686af0dea)))) (q (q (q (w 0x142427c46af8cf6 0x237426288fe89f3 0x21e4262887c8deb 0x2e6e3ad87929733) (w 0x179a231c4631311 0x28aa4c4c48b082a 0x129c2454a2b8c42 0x190c0f28646973b)) (q (w 0xa9450282f2973f 0x19f44b18636940b 0x13525d0c5f312c7 0x18ac27d4ba392ca) (w 0xd5c29744fb8c52 0xb6c1774ba586c2 0x280c1774ba78d12 0x61c1fa4a038d1e))) (q (q (w 0xc5c18984e509ce 0x16b61c585ac9753 0x173a5d5c5830ad1 0x286c26c4bad8a92) (w 0x188c3224a1b885e 0x11e4239831c975f 0x2ece29985ce9763 0x2ed617986390492)) (q (w 0x42a5afc47116bd 0x8742d6410b87c6 0xc725dbc5cf0b92 0x2ee653885cb0b52) (w 0x1225ddc64d0ce1 0x12605e80b90052 0x91a5dec33b087d 0x112453d4b25964a))))))) (q (q (q (q (q (q (w 0x2f062d08574977f 0x1d625e1c17d02b5 0x2241d547599736 0x14dc1e485b89737) (w 0x2f1e0948158978b 0x54e040817d02a5 0x6c25e4c59b1119 0x2e7c5b982910b3e)) (q (w 0x2f244434bcb8c8e 0x16e25e4c68b0d06 0xee426c4bcd877a 0x2f463e5867c979f) (w 0x1f2a5e9c4991745 0x19f43ddc7bb0f7a 0x1c9639283088f97 0x14aa5eac7b90cb9))) (q (q (w 0x284c3b54bd78072 0x221c29a85170cfa 0x27464e886608ed7 0x284e165817105de) (w 0x55a5ecc5c10c85 0x25842694bdb82be 0x11c45e547c78f8e 0x1d2e3ad874a92c3)) (q (w 0x1eee33e87bb0cc1 0x1f4a5e5c17f09cd 0x19f41608bdd8d5a 0x210443b89fc97bf) (w 0x21dc4208b3293fb 0x256c3c685b89667 0x220c44385350f1b 0x2f8e0af815897c3)))) (q (q (q (w 0x1f4c37fc7190dfd 0x3bc5f2c67d054a 0x2fa6169882097cf 0x2fae21b80370875) (w 0xe9a5f6c1711745 0xaf25f7c3ab0066 0x194c3404bf185a6 0x16e43ac84d297e7)) (q (w 0xfc16987ba8eb3 0x12ac250888d1042 0x194c24386990926 0x21f234ccbf30b02) (w 0x221c5b9869116be 0x21f25fac8771102 0x166c446868712c2 0x179c2f584f717ea))) (q (q (w 0x2f2444586210c12 0x220442083170d32 0xd1c21b46998ca6 0x2243ee496197d6) (w 0xe9c5f783489793 0x2fd61de85bc8693 0x121a5fbc46709c9 0x1a6418e838b0ca6)) (q (w 0x139234cc88110ee 0x25e433e4bf997b2 0x2fee29a851692f3 0x154429581d70c91) (w 0x1c7e38f830897fb 0x14a429580390689 0x14a44ba853097ff 0x30062a4864292eb))))) (q (q (q (q (w 0x2aca601c6071775 0x121a602c8771082 0x1c8c1844c078946 0x17bc14a861e8e47) (w 0x8342cb461f8bce 0x14740e785469813 0x119c4b04c0b8a2e 0x303e0b98bc8981b)) (q (w 0x116c21d80f90ffd 0x1f1c33e4c118882 0x49404280168f8f 0x1f740938ab302b6) (w 0x5ac0b989b71042 0x107443b884102be 0x25ee4bd83089083 0x145a559cbdd0cf9))) (q (q (w 0x1dac4414bdd8a66 0x38e071841a8ed7 0x2eea609c4a1090d 0x2241fb4c158952) (w 0x2ace55982bc982f 0x183460cc4b31775 0x13a420784ea9837 0x307e1d887c6983b)) (q (w 0x1daa610c4b71775 0xe142434c238646 0x25061918940984b 0x1722613c33b086d) (w 0x13dc2ba4c298a92 0x30b618f83a09857 0x13e23cbc3030f2d 0x6540e444f98336)))) (q (q (q (w 0x186e287861a8393 0x13f230ec50f0c39 0xc041a544fd8336 0xd0e18083428697) (w 0x7f21a2c3010689 0x65c0ff41fd832e 0x80e0cb820283ff 0x72a100c1970401)) (q (w 0x66414241cb832a 0x264e2858992850b 0x18621a3c301068d 0x66414146198a1e) (w 0xa060cc82808507 0x16aa102c1970409 0x142c2ad45ab8a1a 0x157e285855e8ab7))) (q (q (w 0x15722d7c50d0b5d 0x23c560455d8a16 0x2cbe0cd8b2e9583 0x2902561c1971585) (w 0x66c27d4a418ca6 0x30063118c0089f7 0x7d25dec62b1779 0x1a2c4ad41f5831e)) (q (w 0x150e281854292b7 0xcba301c5070c05 0xbec1b9432f85f2 0xdc617d837086e7) (w 0x151a2a2c5030a89 0x141c30245478a06 0x180628386008c0b 0x16522ccc5050b31)))))) (q (q (q (q (q (w 0xbf41ff45958a0a 0xff617e83fc87ff 0xcb20e1c18d0385 0xbe4195432d85f2) (w 0x13ce0c984f28657 0x13d2278c19309e1 0x1a3457144f58326 0x2dd60468b7495c7)) (q (w 0x2caa4d0c3011341 0x21b442a42f585ea 0x2c4e0478b1290ab 0x2ff24c4c6551311) (w 0x28c44cd4b2b8c46 0x2ea625a8ba89337 0x286a4cbc693132d 0x1a443ac4a1b8986))) (q (q (w 0x296e3448a5a8eb3 0xa350c6a10005 0x1a6c00146a38d46 0xe34f80028d37) (w 0x67a013c6b1004d 0x1b3c0cf469f8d9a 0x1b36368819e8d63 0x67a367c6d3033d)) (q (w 0x1b8c108419f8daa 0xa3e379828e8423 0xc22368c71d0611 0x1f4c33e43098e42) (w 0x19f63e7867c8da7 0x842363c7bd0d8d 0x1ef414742118f7a 0x1b063d786c0851f)))) (q (q (q (w 0x1b2235cc7910d71 0x1c6401346c98eb6 0x1b563da875e804f 0x1b0a35dc7b50d75) (w 0x1ed436c46c38f6a 0x1b7e3da86de8db3 0x1ac234dc7b70d35 0x1edc36846b18f6e)) (q (w 0x1b363d386cc8da3 0xa371c7a70e3d 0x1e1c36740038f0e 0xc263c383088d9f) (w 0x1b2a35fc7510d7d 0x1d443a046cb8ea2 0x1a863a886a08de7 0x1aca38cc7510e45))) (q (q (w 0x1c2c35146b38e16 0x6560ca80168d47 0x5a0d1c1a3002d 0x65c00b419b8336) (w 0x6660cc8016832f 0x5a385c847002d 0x21a400b471d90ba 0x1c8643280168e3f)) (q (w 0x5a391c81f002d 0x218400b474190da 0x5e3ed80168ea3 0x6c2004c0090361) (w 0x4c0d8400f801e 0x6c642481b08027 0x13c2279c2ff09e5 0xbfc27a44f185fe))))) (q (q (q (q (w 0x13ce28084f289eb 0x13d2278c50109e1 0x22e442c44f58a02 0x1d7e18184f88eb7) (w 0x264a27ec50909f9 0xc0c597478783b6 0x13ee18184fa8f23 0x1c2a0cdc3030335)) (q (w 0x22e40d8470b85ee 0x1e9e4f789f28363 0x1c723d7c657090d 0x232438f471d917a) (w 0x1c8646287208e3f 0x1d02391c8270e45 0x23043a84741919a 0x5e3f180168ea3))) (q (q (w 0x1c623dac6891329 0xe9a3dbc44d088a 0x15742e747bd863e 0x2d5455b821d034a) (w 0x1f4e32a8c128f9f 0x1f6e43b8881063a 0x207e00780090331 0x276a423c2c905dd)) (q (w 0x197a424c5390a76 0x2574386485997d2 0x21864bc85bc90bb 0x120a432c4a316e1) (w 0x21943ed486982fe 0x219608e81588fb7 0x21b643b8881168d 0x17242e7821d156d)))) (q (q (q (w 0x19d411085aa9327 0x16f24f7cc19132b 0x27ce1d883df127e 0xbc216cc2d90d49) (w 0x3002597c93f14c2 0x1aac1784b478c12 0x24fc4f98be98596 0x113c5da49f387be)) (q (w 0x29cc2de4bfd8ffe 0x27464e882f09833 0x514066829d01cd 0x13a2066c1570282) (w 0x39e25c83e5030e 0xbca617c05f0401 0x254c31c4c3190ba 0x1724124853305e6))) (q (q (w 0x1a8c3a14c338b9a 0x4c0048a66986b 0x160c3dd4c37801e 0x2eda3ddc885110e) (w 0x160c4434c398a92 0x21862c188609877 0x30f62b5805706e1 0x10fa61fc2cb05dd)) (q (w 0x11c45a34c418682 0x31162c0865a9887 0x92433085810b99 0x311e5e88a5b143a) (w 0x287e43b8881143d 0x16ba624c5810ae9 0x15d42bf85af842e 0x3136077842c9897))))))))) (q (q (q (q (q (q (q (q (w 0x2f862f9858317c1 0x1dd2627c7190ee5 0x1dc42a14c518d46 0x2f844434c538d62) (w 0x3156042815a97c3 0x26ca62bc075075d 0x257456449b382fe 0x27ca62cc15f1593)) (q (w 0x291c44389f38b06 0x194462c888c98b7 0x31764368a1f09ce 0x1d462fc0eb02b5) (w 0x16442c789da98c3 0xe84630842e98c7 0x1f6c5d0888898cb 0x27f42444c679116))) (q (q (w 0x2f844ba833f18d3 0x1944633888c97c3 0x317662e844110da 0x2232633c2cb1405) (w 0xf7444284fd17c2 0xec45ca86570ca2 0x139c274844108be 0x220418e87db1112)) (q (w 0x19fc4458a1f10ee 0x2e525f0cc5d10da 0x2e9a62dc15f18b6 0x5ec4108873159e) (w 0x316c21d80eb02be 0xb6c5014acf89ca 0x11040bd882118b7 0x221444685f3159e)))) (q (q (q (w 0x2f840af86570ca2 0x222c436867f18ba 0x2b3e50f87db1112 0x16e25f0c9790b71) (w 0x26543384c5d8b06 0x31ae3098670932b 0x16fa636c54917fd 0x31c61798c6f8d56)) (q (w 0x139a639c95d158d 0xc742388a1f18b2 0x223456788771102 0x14aa436c86d0ca2) (w 0x13f42a48b2b0392 0x121c32b896117d6 0x2e540c0862507ea 0x11c427284e70fb6))) (q (q (w 0x31d643b8881063a 0x2232637cc6f05e1 0x195c328888513e6 0x1394273815f090e) (w 0x31d42388a47110e 0xc7450f8acf10da 0x19da436c8771102 0xa7c30d49f3853e)) (q (w 0x30da50fc6710cee 0x7c1974c379102 0x14cc0d9852a803f 0x1f1e1de87c6865f) (w 0x12fe25e84bf0639 0x210426b4c758cee 0x103c5c54c77877a 0x7a63cca1f1717))))) (q (q (q (q (w 0x1b441cf839d0e52 0xbba00fc4570996 0x160c32d44cb82e2 0x31f642087fe98f7) (w 0x196c32f820f0b29 0x18ac2a585288b2b 0x14cc54e4c7f866e 0x3206319865b153b)) (q (w 0x14a263ec17118f9 0xd5c2e44c83866e 0xd842e54c8586b6 0x13dc30f4c878b9a) (w 0x121a644c6530c4e 0xde41ce4c8b8ca2 0x6c3514c8d86fe 0x323e1d0839d00a2))) (q (q (w 0x10ac21780c507fd 0x324e2498c8a9923 0x3141ff8c8f0e85 0x222264ac42b085e) (w 0x152c4ab4c9796e2 0x221234cc6270d32 0xc7c1ca86990ad2 0x1d8439e84f31922)) (q (w 0x21fc1dc8719144e 0x22242c0888310ea 0x3266094848c8d33 0x327624c8c9b9042) (w 0x223264fc493192d 0x222c64f8c8b1742 0x328653a8c9f8926 0x3242651cc8b1119)))) (q (q (q (w 0x124c6514ca592f6 0x32a632b8764994f 0x127e371874f093d 0x176c2ec80cb07f9) (w 0x32ae2ce85748e9f 0xe841ce805106e5 0x32be165865c995b 0x2214277801f0ac6)) (q (w 0x21d443f87650cae 0x17cc24b8451083a 0x2a4c50e873b0e9e 0x1cf43e68bd10fa2) (w 0x21fc24b85f3144e 0x114422b841d10ea 0x32844458c9f194e 0x16fc1c18c08803f))) (q (q (w 0x15a22b1c5350b72 0x2222604c38306f2 0x7e2498b71003e 0x1f344a88bbf1945) (w 0x208264fc87b1116 0x328e2588ca182d6 0x2e8c4a88bbf111a 0x21ec4458c9f0f9a)) (q (w 0x1a943ba4bbf803e 0x17242998638993f 0x222c4b185fd0d32 0x2efc3e3888710f6) (w 0x2ce43e689510e8e 0x134c1d983b117a2 0x1a6600f87d1138a 0xc8c4b185fd1949)))))) (q (q (q (q (q (w 0x222c43a887f0d32 0x1f343a38bbf10f6 0x271426983b30772 0x325a34cc01f0fa2) (w 0x2e8c34c888d1946 0x1a0234cc01f177e 0x19543404bbf8cae 0x1a02652c629192f)) (q (w 0x32944444ca78c52 0x2c6a652c9630be6 0x328c6454c7f98fe 0x32c619b84369947) (w 0x2e8c6528ca31119 0x1a6634c801f1116 0x271e17789c709a9 0x116c3ff8441130d))) (q (q (w 0x1652652c62b1947 0x15d22cac7190f06 0x17cc32d85810cae 0x16244bd874e8f07) (w 0x196c3c1888509de 0x1f345e88a93143a 0x17cc65288830f2e 0x115c43a887f1112)) (q (w 0x328a2c4c4510892 0x29d400f85890c52 0x7222c4c88b0d32 0x321c231852f03aa) (w 0x285c25683370a96 0x220443b862b0f5e 0x1e5c2ba43378b36 0xcde328859b066e)))) (q (q (q (w 0x1944440887718fd 0x1d3c0658c3488c7 0x18c40e085d90bb6 0x21cc28b851d0096) (w 0x10dc5f5831f14ce 0x110441f88751822 0x15a2065c4510892 0x289c34f836d0b1a)) (q (w 0x9fc0258b048a5f 0x3e407f8be514ce 0x10e441f887501d6 0xc7c19381b90a5e) (w 0x18c42fb85170a32 0x220c27788731556 0x1da45498b3908c6 0x221427e87cd17a2))) (q (q (w 0x21fc43b8889066e 0x115c220883f10ea 0x116c3ff8a7508a2 0x1624446888b0d32) (w 0x118c314898688c7 0x116c3ff8a750882 0x29d2231c88b0d32 0x1a6422d87ff18ee)) (q (w 0x7c3e889c51116 0x31ea00fc463110e 0x2140aa44638be6 0x14aa297c0fb0252) (w 0x10da2c4c53106b6 0xd944d24699990a 0x166c34c878386be 0x3fc07c8a668d33))))) (q (q (q (q (w 0xb4c3e5865e92f7 0x17cc24984a71042 0x121c00f887d1116 0x13a2608c88d1112) (w 0xc5c62c8c358216 0x7c43e888110ee 0x124c253885898b3 0x13941b2899290b3)) (q (w 0x21f462c8acf07d2 0x304432b888d003e 0x221c2c18cae959f 0x223444485f3159e) (w 0x22145e88a1d1116 0x287442c8c110cae 0x17cc00f887d17a2 0x2166445888d1112))) (q (q (w 0x1ed2567c15f187d 0x2b3c5c34c1184ba 0x21f43ed86d30e2e 0x189c3404acf803e) (w 0xbc263bc65518b3 0xd9412484eb02be 0x19842c085c9190e 0x1b4c5e88717143a)) (q (w 0x220443b810b05a6 0x208424987db0626 0x21f442c8acf094e 0x220a63dc88d003e) (w 0x1d8427a8c591846 0x197c2c785fd0e32 0x15845e88a1d0cc2 0xb4c63d88870f76)))) (q (q (q (w 0x2b3c24984a71042 0x222c43a887f0caa 0xd342e9887b111a 0x7c43e88590fb6) (w 0x308e165894c959f 0x296a624cc490cb5 0x10ba52dc821127e 0x59c5974c7b8646)) (q (w 0x255a597c7dd1042 0x97417649578c4e 0x197c2ff85fd18c6 0x163c2dc4c7f8cc2) (w 0x117c2734ca5876a 0x195c6034cb3986a 0x32de1ab8436996b 0x13941f483e310d9))) (q (q (w 0x32ee5b888589973 0x1f6c2328629196d 0x21643ed846509d6 0x1f6e00f887d159e) (w 0x129c410885d174d 0x32ec3ed815f111a 0x264a3edc01f10fa 0x320242cc3110a96)) (q (w 0x1f6a567ca1d12a2 0x21f43ed84a51916 0x3ac63d401f803e 0x258c3c782ee8fb7) (w 0x31ee32b848a8f1f 0x326a524c9c51491 0x1a02640c65702d6 0x2144fe4c9b8c46))))))) (q (q (q (q (q (q (w 0x10c4075815702b6 0x1dcc0be8c0b0baa 0xefc38c85950fba 0x111c26b87ff0766) (w 0x28744e2844b0886 0x1f445d187470ed2 0x220c19187cd17a2 0x21d443f85b11936)) (q (w 0x195c2b0801f0c5e 0xef452487d08b2b 0x326a2cac595110e 0x12ac18e4a498cae) (w 0x134421744af895e 0x55c03a80eb0742 0x5ac410812902b2 0x1f3433e87470e72))) (q (q (w 0x7c52488830646 0x2234249859502be 0xe2c2d745959112 0x1eba2d7c5750afe) (w 0xbba2cac87d0b2a 0x259426b4cbb8e2e 0x32fe3128bbe997b 0x16562ca887b003e)) (q (w 0x1ffc040816f0fb9 0x55c4db8159180a 0x27f24dbc15f10f6 0x30164db8beb97d6) (w 0x26a2660ca49003d 0x2dc5134cc38cae 0xc8c1bc8cad995a 0x10241de8941088e)))) (q (q (q (w 0x18945f58c7a8813 0x1364220840910f6 0x330c44383bd09ae 0x19f43e88739138a) (w 0x21fc66088830f2e 0x320400f856110ea 0x221c2a989a48813 0x135a4a0c3b1077a)) (q (w 0x1f444e2894102d6 0x124c50b84b11042 0x220443b85950812 0x1512204c87d003e) (w 0xd5424a8497189e 0x16f426b84d903a2 0x1f4453989c50b72 0x221c1de85830cfa))) (q (q (w 0x22345308c468b2b 0x327464c89419042 0xef4443888d0762 0x1f444e28c9d09ae) (w 0xe46344beb911a 0x7c2a4852b0a52 0x165433f887709fa 0x18bc43a887f0a22)) (q (w 0x2234442887d003e 0x299c080887a8b2b 0x302c01780810646 0x5e43b9815702b2) (w 0x126424a88210e32 0xef41dc887510fe 0xee61df87dd0766 0x3dc43d844b0ffd))))) (q (q (q (q (w 0xbc0408a670202 0x25023b9c15702b2 0xee45d1877302f2 0x1da4446801f0c5e) (w 0xef444383b10f9a 0x311a1dcc3bf0fba 0x4a4410849905a6 0xec41de88870772)) (q (w 0x4a42444773911a 0x311e24c88211283 0x1f444e2877309ae 0x2fac2ca888309de) (w 0x1024442887d1112 0x25046504595911a 0x2fae03a83a08ee7 0x14a4094831f02b2))) (q (q (w 0x57c0b585491042 0x27f403a815898d3 0x14a418f80390742 0x160c2dc85330a56) (w 0x1ce45398c69110e 0x1dcc2ca4c6982be 0xe40e4459590fa 0x31ee328848a8ee7)) (q (w 0x1dce29587730a51 0x1652640c27d10e5 0x30e444345959916 0x327644083b1077a) (w 0x1f444e28c6909ad 0x7c31188850cfa 0x2234249801f193a 0x32763cd82bc98d3)))) (q (q (q (w 0x4a44108c8117e1 0x135c1dc8bf1823a 0x27145e889d3111a 0x1f6c0ab43b98fa2) (w 0x5ac4108129136e 0x2faa3edc15f09a2 0x57c4db81590646 0x1ce41dc87db17e2)) (q (w 0x2f4433e874713a6 0x31a444184ef0f9a 0xee62498885111a 0x154c3edcaf10b9d) (w 0x135c1d883bd110e 0x1f444e2801f0926 0x20840b586d30e2e 0x16541dc8a170962))) (q (q (w 0x220443b840909fa 0x30b21dcc87d1112 0x10260ae843d00ea 0xc722cac6571955) (w 0x118418e4af18aa6 0x153c294446188d6 0x188c2a78c8297d7 0x125422184d297e3)) (q (w 0x14a41ac8bfe985b 0x11f423a831c98d3 0x328620a8b649907 0x32ae2a486231802) (w 0x250e20783851285 0x3306189855316c9 0x2d92662c59d0b91 0xb2c1784cc78a9e)))))) (q (q (q (q (q (w 0x5ec0c08a5a9993 0xd845b24a5b82be 0x296c4464ccb8626 0xee465c888709ce) (w 0x32e63118cc694b7 0x173c0af82491861 0x21dc2a9810b1396 0x7c2d78cc79102)) (q (w 0x1e5c251886d0942 0x1284251886d1972 0x220400f83b914b6 0x333616987ba9973) (w 0x2084249888d198e 0x1284251886d094e 0x296e00f83b914b6 0x283452d86571971))) (q (q (w 0x2a4c2ec4a5b8772 0x301c5af45d98f9a 0x7c52d88771102 0x2e9c4104c078772) (w 0x1c34274815f02f6 0x14a265cc88d12ba 0x160c44185b90a66 0x3194443831f0646)) (q (w 0x32e41d884e30216 0x11c443b88810882 0x1d2c39d895d0f12 0x119c43d88850fa2) (w 0x301c33f888d003e 0x2d7c65a84fd0946 0x7c52d88771102 0x2d7c2518c8b0772)))) (q (q (q (w 0x220443b83b914b6 0x77432443b9803e 0x296e2cd85550b96 0x21b2603c21304dd) (w 0x16fa632c313062e 0x42c4d24be997d2 0x33160858cc49973 0x1a02663cb2b0ee5)) (q (w 0x9ac2e84ccf8c42 0x334e1c5848699a3 0x118266ac4ad1805 0x333a66bc65519a6) (w 0xee400f8cd98caa 0x118466b8cd4803f 0x335631085e68773 0x1a8266bc5a70ce5))) (q (q (w 0x13dc5f84cdb8182 0x13d436a869e97e3 0x337e25284e499bb 0x3386044817902b1) (w 0xeaa671c5af090d 0xb9c2dd4ce5981e 0x339e44387bb0b06 0x14a2674c59d0639)) (q (w 0x339443c4ceb8676 0x134c1d88ba3003e 0x1104676c95d0ea6 0xd641a44cef90fa) (w 0x2fbc5994cf1874e 0x33ce10b81fc9667 0xc7c44184ef0a2d 0x1bc267ac3a713c2))))) (q (q (q (q (w 0x221a130c2610d62 0x331c299854918ba 0x317664085de8de3 0x7c43c8c2710f5) (w 0x33e620a87ae99ef 0x1a92626c44b1899 0x82c2fd8cfb84ba 0xf0c2dd865b0e4a)) (q (w 0x152444387bb0b06 0x111c2218cc70a66 0x1ee441f887510fe 0x22144ae87890de2) (w 0x14cc2a48ce68de3 0x1e243788ba3198e 0x28d4446888512ba 0x21dc67b8bbf09fa))) (q (q (w 0x1bc6677888910fa 0xc5c32d89931875 0x22043218b650be2 0x10da3ddc88d110a) (w 0x14cc3dd865114ee 0x2214440887719ea 0x301426b4a779112 0xec453b4c0590f6)) (q (w 0x1d4c3dc8769180a 0x21ec5df895d0f9a 0x145a53bc01f10f2 0x1eec29987bd8f7a) (w 0x1ee4277801f10f2 0x22143e6876912ba 0x31ac18e47bb9112 0x1eea602c651142e)))) (q (q (q (w 0x16dc17947bb946a 0x220c5df87ba9877 0x17c464085da8f77 0x108428b85330c86) (w 0x1eec1d884d318ba 0x1f343a987691526 0x2efc44284ef12ba 0x21f4378888314ee)) (q (w 0x21e2378ccef1112 0x27423ddc01f1666 0x17c0fe49d194c2 0x15fc2ba82170756) (w 0xebc4c28a5683fb 0x1ffc49f8c0f07b6 0x134c26b844b02be 0x257453987530b7a))) (q (q (w 0x21ec00f88790cfa 0x188c44383b10c4a 0x1e442ba8581127f 0x30fa53bc67f1102) (w 0x5cc26b875d0e2e 0xf842cd87dd111a 0x15d40fe83b114ee 0x1e4433f801f10f2)) (q (w 0x1d7643e86f11102 0x1f7253bc4b11931 0x12c41ed882102d2 0x160c4468487142e) (w 0x21e44408877127e 0xec426b867f003e 0x2214443895d0ea6 0xf840b987dc87b7)))))))) (q (q (q (q (q (q (q (w 0x1eec1d884d707b6 0x19fc3ae895d0ea6 0x21f400f88790de2 0x10ac011832c87b7) (w 0x168450f432d885a 0x1d5a216c64f063a 0x11fa378c755159e 0x11fe2cd87831716)) (q (w 0xeaa3aec333074d 0x1d641d883cf1792 0x1d6629a85750b02 0x116c21e897b0ffd) (w 0x26b432f443d8882 0x10f400281c88f77 0x22343288b8a887b 0xc7431985f3184e))) (q (q (w 0x1d5c2e083d312a2 0xec41b084d312ea 0x14cc0ed843d13c2 0x220419d8ceb0a62) (w 0x22241ed888b10fa 0x21e443b8bbf09fa 0x28d4446443d803e 0x221c4ae87b908c6)) (q (w 0x303c26a493f910a 0x194444685f30de2 0x21e41d5893f0d02 0x29d460f8889003e) (w 0xf6c445887d087a 0x27f44db443d977e 0x21e45d183a7067a 0x1b42378c41d003e)))) (q (q (q (w 0x1bc249fc7290786 0x2a4c3b484ef0196 0x222444588830f9a 0xec465184d28197) (w 0x222c4ae87530196 0x1ea455388868197 0x134a378c88312ba 0x15c38d497b95ee)) (q (w 0x16042b4856b06ee 0x8429985390b92 0x10bc28b83f907f6 0x25ec18f851d0856) (w 0x29d426983b10de2 0x21d443f80cb10f6 0x13bc00f8879107e 0x1f443a5895d0ea6))) (q (q (w 0x2f4459c87cd0ed2 0x2224442888b1106 0xfe636887288197 0x14e626b893f0655) (w 0x21f45df843d0195 0x31f45d140cb87b6 0x21e43ac8886887b 0x7f2378c883003e)) (q (w 0x13ec0fe471b8762 0x22323acc67f1102 0x223249fc5f31352 0x1ffc19b8575188a) (w 0x28744a8893f15c6 0xec426987550eae 0x222c31586f10eb2 0x13ec43e888907b6))))) (q (q (q (q (w 0x21e4065867f1102 0x96467d46f1803e 0x210438d84d68eab 0x271463e84d68e37) (w 0xec42c085b90f26 0x221c29a81fd0aea 0x13ec33f801f10f2 0x7f631588831102)) (q (w 0x1d6644585f31891 0x1d643e189c50e35 0x19fc00f8879111a 0x1ffc19b888109f6) (w 0x222c37881fd08b6 0x32c43e888907b6 0x94420853883fb 0x221c3b585350a32))) (q (q (w 0x107400f887510fe 0x1da44ae875309de 0x1ffc22884570f9a 0x18ac441843d08b6) (w 0x14ec0dc8518866f 0x135c1d887da8a73 0x1c3431a85331082 0x116c3ff87a90ea6)) (q (w 0x1bc64ae843d066e 0xf8403a80a30fb9 0xdf410483a7075e 0x10c2b4856b06ee) (w 0x1b4435886b30b1a 0x9419587290e56 0x18c428b8519063e 0xcdc29c86f10bee)))) (q (q (q (w 0x10f422b845108b6 0x2f4435b87691672 0x2214277895d0f9a 0x18ac439888303fa) (w 0x20fc43a887f083a 0x222c43e801f10f2 0x10e065888907b6 0xf6c0218a7519d9)) (q (w 0x28e64b804390fa 0xe9a065c64d0d01 0x57c62f41fd86c2 0xcde61e8baa8413) (w 0x7f21bec35b074d 0xf4c35e41fd86b6 0xf642a9899287b7 0xc441a4443d863a))) (q (q (w 0x1e0c5c5831c8b1b 0x7742e746b38b36 0x1af61ac83a68d6f 0x10ba378c3d9074d) (w 0x2241d68209063e 0x1ec43a289c509aa 0xf3c3ee86390f52 0x21ec00f88790762)) (q (w 0x221c29a862914ea 0x188444586271106 0x1d5c4a886388e37 0x221c29a871b09a6) (w 0x18a453a86271106 0x2e8a38dc6211116 0x1d5e310862914ea 0x5cc3ee83e119c9)))))) (q (q (q (q (q (w 0x10c051871b0eae 0x10e43e801f10f2 0x1dca051c33f075d 0x2cac38dc6230a92) (w 0x10c2498c468eaf 0x15ba3acc87d111a 0x18ac613476b83e6 0x14a41b289748f27)) (q (w 0xc5c2d28a1e8f63 0x154415686488f87 0xccc5f547db8c46 0x124c64587588667) (w 0x4b456040438086 0x136461d86388eb3 0x25744e289510e1a 0xc72420c7d10f9a))) (q (q (w 0xf841d5493f8eba 0x26a6092815492f7 0x2d724d6c5f31405 0x21e40218c6513ee) (w 0x129c43b8881003e 0x1d6424449b78086 0x27dc5ac84a30756 0x7c43c804318ca)) (q (w 0x21b24f0c8771102 0x27dc2518a758d7a 0x7c43c804318ca 0x2cba553c8771102) (w 0x10c36987170302 0x2a9c2748887136e 0x21e40218c6513ee 0x2a9e43b8881003e)))) (q (q (q (w 0x220463289f714e9 0x7541374a7590ee 0x173c29585a90156 0x128c27485490b92) (w 0x13f433f88690756 0xd2465a84e9090e 0x2a9c53a83110946 0x10c63289f713c2)) (q (w 0x21dc440801f10f2 0x27dc5a948698ba6 0x220400f887918ca 0x10c251886d10ee) (w 0x29d632b8ce293c3 0x26dc4108797199a 0x27dc27284930ba6 0x21e443b888118ca))) (q (q (w 0x22344348043003e 0x1394251886d0eba 0x220463289f710d2 0x10c00f887910ee) (w 0x160412489d0954f 0x22342a985c90b9e 0x1c5c4a88bfc93a3 0x196c3e287bf02fe)) (q (w 0x27dc1d38c850b02 0x57c43b888118ca 0x21ec4e8888b0be6 0x128c4368aa713c2) (w 0x13ac272815f0926 0x10c63289f710d2 0x21dc440801f10f2 0x124232dc88d136e))))) (q (q (q (q (w 0x31944fb83ab0eb2 0x10c32a88771102 0x196c444801f10f2 0x10b625b842c803f) (w 0x7e0218a0d003d 0x10e33889430c85 0x13ac2748477096d 0x1d6630786728cb7)) (q (w 0x17223e2c6ad057d 0x7a434c31d0716 0x1524294486d8d2a 0x1a24506888c936f) (w 0x7e436887d003e 0x2d92436c3d116bd 0x291a4e8c67f0caa 0x19042e449e1894a))) (q (q (w 0x562320c5a50ce2 0x2b3e0408aa7825e 0x145a57bc4110c39 0x4a46704b2f89ea) (w 0x2d963298c589667 0x2f262ff85fd18c5 0x15ea5f5c12f0921 0x4945084bfd83f6)) (q (w 0x307e07e8800981f 0x307a613c061032d 0x13244528a1908b6 0x307e42e87b49433) (w 0x1b9a607c127181d 0x116c4e346ab8d56 0x92c127869e938f 0x12e425a831c9877)))) (q (q (q (w 0x31161c08598987b 0x67a623c2c505dd 0x2842624c24b049e 0x2444d8013001e) (w 0x3196276852898bb 0x572635c2630485 0xeba63ec12d01ee 0x72c1234c818122)) (q (w 0xe41234b25964a 0x2d362078b4c9933 0x2d7a3ddc5f30f75 0x2c8a651c471198a) (w 0x193c3404cc58c9e 0x33360bd8158998f 0x18b2670c0970759 0x338e33f84f90bda))) (q (q (w 0x3172672c26914e1 0x22c1224c5d9136 0x33b629381ca99cf 0x25a631c89690a35) (w 0x2f40f383690091 0x33be0ed81ca8093 0x1ba67bc2190b99 0x87e0a08143043e)) (q (w 0x1c0a58dc6511635 0x21445a2470385a6 0x2ac2428c2d3150e 0x28f45a24ab18ca2) (w 0x32843214a3d879e 0x33ee2c085bc9943 0x33f60d2826314d5 0x2f7267fc5f31549))))))) (q (q (q (q (q (q (w 0x17c437d864312da 0x20b2552caa5054a 0x124c255865f05a6 0x34060d9824697bb) (w 0x1b9a681c6ef0461 0x2d143e08a7304be 0x1fa44f8867b0782 0x195c37a8493010e)) (q (w 0x2ac4551849105a6 0x4b424484af105a 0x40421d843f06b2 0x24c0468b3d007e) (w 0x23ec04b82250f4e 0x30cc54447c19166 0xe2c3e089011872 0x195c4cd840f063a))) (q (q (w 0x110433d84910912 0x4b4558815702be 0xd641a388fb1166 0xfc080843f0876) (w 0x1e9c04b808d167a 0xfca3d3c093044a 0x5723e0c5cf1332 0x74a4cdc101025a)) (q (w 0xfc35389f1977e 0x266c0978b3d1a0b 0x2a8a683c7a712de 0x19ec4bb4d098596) (w 0x9f40af80eb12ef 0x342e54286551502 0x1a02686c2c912ed 0x34246854d0f807e)))) (q (q (q (w 0x5640ae8d0f0ca2 0xbca683c7a71a0e 0x5f41fb4d09940e 0x148455b85cb020a) (w 0x295c121824503ee 0xa141504d0b86ae 0x62c00782e5021e 0x2c453c826704c6)) (q (w 0x190c67f89049a23 0x23f4677827d09de 0x914685833b112e 0x130420a84171a22) (w 0x12241c28943095e 0x194447f8903120e 0xd5c24886570caa 0x4bc5bd8b5102b2))) (q (q (w 0x22cc47d803f13b2 0x105e0758d070f4e 0x80a01bc03716f5 0x74c59281cb034a) (w 0x328421289049a17 0x240c483852104fa 0x19444a18a5703a6 0x12241ab86570caa)) (q (w 0x225c5bd8b510922 0x3408080d311ce 0x23ec01f8037082e 0x105e68387a71166) (w 0x17bc2f382950501 0x27c401c8b7a8503 0x4bc09689d9084b 0x1e9c01f841702ba))))) (q (q (q (q (w 0x18468544179a0e 0x281c17747a7964a 0x281e33d82c913e3 0x564081812f1679) (w 0x341e4b7899b02b6 0x2cf4685c1011489 0x25bc683808d0126 0x344e1ac83469a23)) (q (w 0x39268ac43f0876 0x3412072c2a10826 0x24c26188d3000a 0x2812682c417098a) (w 0x5740758a058cf6 0x91c074824900c2 0x1314469899b048a 0x34440af84170986))) (q (q (w 0x11bc5444d179a0a 0x1314469818b1346 0x12bc244446f8986 0x2ac45518a8108de) (w 0xd6426288d90e02 0x5340a7843f0876 0xfc13e8d17010e 0x105c26184c511a6)) (q (w 0x11be3548a811a22 0x268e097812d1679 0x1aae12f86ab1991 0x345e0af867b079e) (w 0x1bd468b87c111bd 0x148455184910cae 0xd643f283471562 0x10fc21d80870476)))) (q (q (q (w 0xfc0ca81011336 0x130c26288d311b2 0x11bc6888701082e 0x2a2211dcd051346) (w 0x17221a3c67b14f6 0xe2c1c28c3919de 0x1ea41a384610912 0x2a0413e82a91402)) (q (w 0x6cc38088d90caa 0x110432c80eb08de 0x105c26184c511a6 0x268c11d808d02ba) (w 0x34144d184911a0a 0x10dc29284f88f83 0xd1a27cc6550502 0x25821a3ca8908b6))) (q (q (w 0xfcc4c984370a42 0x33ba292c701007e 0x149418b89d10a92 0x1ea434083471982) (w 0x2a0413e82a91402 0x236401f87c109f2 0x3423781b30e02 0x57407e880701d6)) (q (w 0x34144d1823b011a 0x105c26284c311a6 0x345c46f43478cb2 0x131468887e5068e) (w 0x20a21a3c6f5082e 0x13e60af8179140e 0x2392292c4b10919 0x13e401f8347146a)))))) (q (q (q (q (w 0x8ec046815d01d6 0x34144d1846f0366 0xd1e20b84c51a22 0xe2c10e813d00e5) (w 0x15ec121848d00c6 0x13e41a3865703f6 0x3ac23781b31a22 0x268c11d808d02ba)) (q (w 0x2a1420b84c51a0a 0xd1e1c284888477 0x1aac29585c711e1 0x195432884fd11ee) (w 0x295c47787e70922 0x105c261803f0cf6 0xd5c1d8801102be 0x9140588b7516f6))) (q (q (w 0x8ec04b815916a2 0x13e613e8a0488df 0x62c25789171136 0x11bc07e86a90912) (w 0x57c12282490162 0x25c0ae80eb02b2 0x2dec5a883570022 0x19ec4f8446f8476)) (q (w 0x227453f88a08e03 0x229c4528a19113e 0x1f0452c87008f83 0x16b42578ca10b96) (w 0x7dc11b81a90ca2 0x72c248848903f6 0xcec2198b2519de 0x3ac0ac815f0d52)))) (q (q (w 0xec4008809702ba 0x6cc5bd8b5106ae 0x29642f98aa08f83 0x23cc47b849911ea) (w 0x1954328882b0c92 0x5dc088810f0a42 0x1f040828a570922 0x2dec5a8835708de)) (w 0x130c01f867b001a 0x5640af815d082e 0x82c23b012e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,11677712430),(19,130868802688602808906743815),(27,113811198763143),(30,381132868086438622483239765877504878977034),(31,16577724511),(32,2028404385074964498368057458114566),(33,42041906585667374903288646729167675586),(36,70427603630808318149271692),(81,127007485706375),(91,3187019),(101,16980558067),(102,66498742218954119836795020),(103,121508115734677),(111,2454451367624186462040841685172271),(113,9003002018649833971865),(114,4949445266094360177438531419046034),(115,123708816728209),(116,927821796849270862),(130,8264929559628393529439),(132,873791246241448070),(133,8892357587952331268290),(157,8634085096041432768608),(159,121508719665298),(169,693638465322098827),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(207,14905419600110310195234),(208,87971266175115),(209,873797843311214726),(216,107214464712872),(225,10847144907794660253702),(228,95668787273862),(229,126455112851590),(233,1053938531213361290),(250,10994736874783114616842),(254,15638061257),(255,128654538801323),(256,1053937981860438154),(257,128654404575370),(258,128654538793098),(260,9529729047),(264,126034501461787381667807244),(271,544755278406032920444406988938),(285,123159128170591),(304,2271877479334687806636249575604240),(320,1126035163082145938),(321,16241819827),(322,16241811602),(327,15385107008019447037972),(345,16644513944),(346,113809588076679),(364,123617277192007761833295906),(378,1035924132972388494),(388,14794739153262386675778),(405,12027664488512367419398),(406,6937391252185562137352696987500616),(407,1108012517093613607),(409,9187586561224451154121),(411,7343049354730934358015748661166156),(417,1035945575865450695),(418,963883583378350214),(419,14027432090),(420,8486466158589753491650),(421,1035945575865442438),(440,1486230763086635018),(441,1486246156249423882),(446,128107064975561),(460,284758551601769319139853516814),(468,114363102445713),(476,76473745663674070997852354),(490,8412670175645416308881),(493,8892357580805304344770),(508,12064621030353373036610),(510,1522263958689046546),(511,1522279351851835410),(516,6774933939408913381472115136004175),(523,123157047148639),(530,9076730425604763107463),(532,4464634546622781120567),(534,5132063721132041249219137427275970),(538,1139548159443697773),(542,5111783787106199801156788100366530),(560,9187505488733838868674),(561,940873120095347694268727517276),(566,133605160050886),(575,626473226892798890700160311510),(591,307039356319737415769300418588),(599,1026942224498704541),(603,9335079445721964413122),(607,9335079443521531822237),(613,1441222256012787737),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,4243179009157588320278),(637,135804988711127),(638,133056612294850),(657,72846488503903778604712080),(658,139104999415962),(663,720662262310903943),(668,13208413748962376736809),(673,13282160193960348811304),(674,13282196222757367775272),(675,13282196226605859799080),(685,1080992019110232232),(686,1117020816129196200),(687,1117024664621220008),(689,33615965075103633936962293803352315611877976113218),(690,940873120095325171871604244523),(699,9335178533710799323306),(708,1108012517094400166),(710,8486466158589753532610),(714,132506923581645),(715,2515288693821595292415957181939756),(716,13429788193594314162220),(725,1080994218401956012),(726,9298226494919463903404),(727,9298285045013624406237),(748,4722888963654916227154),(768,13724918087124272185396),(769,13724936101522781667380),(770,13724936103172250435636),(780,1135043461982863540),(781,1117027414004367540),(782,1135041812513849524),(783,623997346814250652546813935828),(800,626473226929692370600772370637),(813,76473745596118426715701408),(830,28455207006),(843,176475643133978),(844,9335160519312289751241),(845,14499438098204019736582),(846,1126029114626662539),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,135254359990407),(852,1990810),(853,38690238422652148112424977),(854,3547451),(855,599232498668646704084037140502),(856,14499591230488700059682),(857,626473226634517448221701800130),(859,1085495067505270953),(860,3481873),(861,3186967),(862,119310971953353),(863,3318039),(864,3449113),(865,3186971),(867,3416349),(868,3514653),(869,3318049),(870,14647165183078376472610),(871,14794739135668052885538),(872,14499591248083033849922),(873,28992077918),(874,3187043),(875,87971266240659),(876,3186983),(878,1116988373153439787),(879,3186987),(881,14647165200672710262850),(882,1364653912703189018),(883,111225898334040836727767088),(885,20335034462),(887,3547439),(888,132505044328646),(889,3318099),(890,1053965471932301407),(892,3416435),(895,3547447),(896,3505151620221577199638),(897,37782916841616122325475354),(900,238048294354986),(901,80273610948675),(907,3547457),(908,14942313105852063088706),(909,9187564043226314031272),(910,1035908187906162790),(911,1089951383434608754),(912,1080944184179867760),(913,702641815480746012),(914,15052993570294320398402),(915,1085497268072218825),(918,9298086821201158496334),(921,3383631),(924,3481935),(925,3514703),(926,3187027),(928,1116972981198831736),(930,3383639),(931,3449175),(933,3514711),(935,111838108835827811588161620),(936,1053922586415644778),(938,15089945614031377539106),(939,9187564043226314375342),(940,9335178534810377748661),(941,125903880405126),(942,127007553347785),(943,15705358563),(946,2048093),(948,3449191),(949,1630361895557480459),(953,9076843046387410387112),(955,3383659),(956,127008023109774),(958,3481963),(960,11142297321521979711530),(961,1139543212648243401),(963,136355079839911),(965,3121521),(966,2596448045819939095722619451408464),(967,6490997546394393807916254056087584),(968,136905775415523),(969,127008090284239),(971,16242229475),(972,1013423728699301983),(973,2048027),(979,8634112150628035838086),(982,1715941834893459544),(983,1925340),(984,614092617278932528298211352774),(986,21475860528),(987,122408203798455938494070850),(989,106692426510490375906099260),(990,13208805619304965660770),(993,76473782579687914745856205),(994,238048294289434),(995,38689795628729639025442895),(996,3383667),(997,25569525854),(998,28186771550),(999,5111781311226121239412233716990152),(1000,28723642462),(1001,16309297365),(1005,1121523315305160857),(1022,684627416971264024),(1039,68915929865480813025755282),(1056,38690090848694061817856032),(1058,1008886590477164598),(1059,175930450640925),(1060,20106703344301110340738612848971055138),(1062,284757342491369660588423954458),(1064,316950433158366403935061909530),(1066,1116977929001156728),(1068,9298244509318174605513),(1070,21542994014),(1072,38690238422652149052342320),(1074,10738581531),(1076,596757225045801650684908077250),(1078,75264044999737504878420162),(1080,1135006073687965820),(1183,69823878752919930499858626),(1184,1802397),(1185,1026942225639678146),(1186,13893181582),(1187,3383655),(1188,2548015),(1189,9150621011627119288416),(1190,576512433376854048),(1191,9150666047626010296409),(1192,3449209),(1193,3088705),(1194,1441214009541132305),(1195,1094503917638443206),(1196,3383599),(1197,13872496542763753201752),(1198,27717009502),(1199,38690090808156714751541270),(1200,74357424381469331476250818),(1201,576527280542302296),(1202,23690477662),(1203,4722803383716452892704),(1204,38690090808164963303604262),(1205,3383611),(1206,3481959),(1207,123159665295455),(1208,2629935),(1209,137454793089219),(1210,614092617278932528298211213510),(1211,3505151620222382506006),(1212,24764219486),(1213,132505043869838),(1214,1441222257086423072),(1215,13892698183),(1216,131951865233469),(1217,10738622606),(1218,113810192146567),(1219,135254427492505),(1220,1108019114164265114),(1221,16779018387),(1222,1360145914559586318),(1223,226507985649696),(1224,123705125642382),(1225,9298244509318241714380),(1226,76473782561672416254984396),(1227,563012078982742054),(1228,132506722082992),(1229,14429610126),(1230,1108003715900629127),(1231,38690090848700109802897456),(1232,72846267160992591470190726),(1233,1008919576631623775),(1234,1139543212648366288),(1235,9335178538109584171186),(1236,720662262109593742),(1237,1013424278857842841),(1238,4612231017210124402720),(1239,1085491219751624864),(1240,16779108567),(1241,123709487784078),(1242,118208238665881),(1243,9187586566722344992966),(1244,113811198836890),(1245,963850593868234838),(1246,7895994673756424421462),(1247,1013428123927216264),(1248,9297816617319285096494),(1249,309520072913306434920503500829),(1250,3514721),(1251,316949223642192432152898175001),(1252,316941969976585266139268251680),(1253,1085491219751575712),(1254,2744623),(1255,3449143),(1257,3416379),(1258,138553498542176),(1259,1134987379708313724),(1260,1008886590141939808),(1261,2028448957264014187371642338213922),(1262,8412728729037776216258),(1263,76472970819351584162988192),(1264,1139543211977146575),(1265,5132014198391760184236746249781326),(1266,16980385946),(1267,3481903),(1268,1445681871819423758),(1269,8264798949191549976654),(1270,8265105195616082903135),(1271,42041906573287067668487169370536714444),(1273,9335178535909889638581),(1274,1008923975952883758),(1275,8412728724089973891266),(1276,64080595611984007657504902),(1277,3039535),(1278,95667914588206),(1279,963855541401804879),(1280,3383607),(1281,544999332492312608),(1282,3505129099475332366358),(1283,3505129092877188833302),(1284,139105000005852),(1285,16980590817),(1286,2072801),(1287,3088727),(1288,80273610948662),(1289,4722929492203204739097),(1290,4722789847626051534862),(1291,1139536064882999490),(1293,316941969755201819257287737366),(1294,3416445),(1295,76473782579687914410311892),(1296,113810192154763),(1297,113811266068650),(1298,963869287847886934),(1299,14315123807345938333762),(1300,139105000005820),(1301,1139547611231617208),(1302,1589841041232887840),(1303,8412728726288862822560),(1304,135254360219798),(1305,113811198787734),(1306,2072822),(1307,173176772771862),(1308,170978085060634),(1309,2213857014314992615446),(1310,21270183513565901648517269676431245329),(1311,76473782584193713530749106),(1312,1094504467595583658),(1313,38687840053155601924227086),(1314,10738647187),(1315,1085491220020134095),(1316,16712032487),(1317,1896072624640409638),(1318,9298172437973059895374),(1319,1139547611231748312),(1320,9187528005075795230806),(1321,136355549806721),(1322,16644833409),(1323,1035945575462789254),(1324,16912711741),(1325,76473745677192017913512105),(1326,126454307012669),(1327,133051376877629),(1328,1135002774078464046),(1329,135255433961638),(1330,13208413754460270542886),(1331,783706608773414958),(1332,137455464243429),(1333,74962293209726508034556072),(1334,136905708314808),(1335,1117018616703426774),(1336,132505715417264),(1337,3481969),(1338,138554573152482),(1339,16980590749),(1340,1080987070167130256),(1342,1053938531213467790),(1344,1089994268951330911),(1345,1040445877024571527),(1346,123159127515190),(1347,11585118287070046167066),(1348,1117015866715603039),(1349,1441222252657115153),(1350,1053965464549842987),(1351,2023578),(1352,2023571),(1353,3449203),(1354,3039553),(1355,86321998798998),(1356,833263249520951440),(1357,118761685803158),(1358,132505110683753),(1359,209465555517472),(1360,4722929496600915443744),(1361,1135030265225117791),(1362,41377211376392862244124155554484862998),(1363,10738581643),(1364,172634801668122),(1365,1666395641519816759),(1366,2048147),(1367,1855553423341846616),(1368,1139536063473664154),(1369,576512433376870426),(1370,8707917159464734425194),(1371,1135037413930401964),(1372,135804115370086),(1373,135797337276502),(1374,3121529),(1375,38690090862199910280085526),(1376,113809252540462),(1377,128654740119690),(1378,170432020275222),(1379,226507985748000),(1380,70377133555744),(1381,427869454538612762),(1382,11142297321521912561678),(1383,10738606219),(1384,4722929496048676372502),(1385,166579703005222),(1386,4243233052353049706510),(1387,247614002861624614445631684626),(1388,9150598488137598763160),(1389,2028404384168011861222355525255174),(1390,1693481561586868340),(1391,131953073455153),(1392,13872528070710057959509),(1393,1693419988130209817),(1394,13872528070709319753753),(1395,4612231017210594385975),(1396,114852675792889122835365948),(1397,9298271519913171271766),(1398,1117028512710705267),(1399,132506990542897),(1400,75264524651118265860980930),(1401,1360145914492403726),(1402,135797739929686),(1403,1135041812513890484),(1404,136905774481494),(1405,135797740027990),(1406,9335178535909889581244),(1407,38687840053155602192662542),(1408,37782436956023440902594574),(1409,37782879894056740824686606),(1410,14351864145614343323654),(1411,1035945575932084358),(1412,117657945956491),(1413,13208332681418425950255),(1414,871548477747684347247044329497),(1415,2941243),(1416,1112502365711941710),(1417,117661636952203),(1418,13892698193),(1419,936862532081139847),(1420,14020628948305098670140),(1421,139103523373250),(1422,13651153631026661179442),(1423,10335928343),(1424,1008891537944264800),(1425,9335178535360469491932),(1426,1035924132972314758),(1427,2580783),(1428,4243179009156514553882),(1429,1121523315976634537),(1430,1666395090623021111),(1431,108211921663782136115421254),(1432,16778535055),(1433,13892821137),(1434,1414193508939915290),(1435,131951059410991),(1436,3416427),(1437,2974007),(1438,8265069166818728394847),(1439,1035951073422786655),(1440,13872496541113814605912),(1441,170435509936150),(1442,114852675792884724251983932),(1443,9187573055923462799573),(1444,9224398981278901854402),(1445,137454054678689),(1446,8412728729038313029826),(1447,8412710712439907877058),(1448,13960339631),(1449,118211460325577),(1450,74962293209726508034818248),(1451,9039931536143424225474),(1452,8412728726839155589314),(1453,1108003719725891719),(1454,123709823778973),(1455,9187505493132019597506),(1456,68917073721253115616313494),(1457,2023644),(1458,16309379303),(1459,1026944424931295426),(1460,13872528070710125060121),(1461,309521584070580953206971883549),(1462,1802379),(1463,1108004270019043529),(1464,1990876),(1465,616568497505117774933978185928),(1466,129204361674891),(1467,137454725906475),(1468,16778616971),(1469,13893157039),(1470,132506252337350),(1471,173180799344662),(1472,517944196536156182),(1473,125908444364895),(1474,7896134285344537362527),(1475,123709823721632),(1476,139103322054816),(1477,1139548160517677269),(1478,117661570195551),(1479,68917073748280211475595359),(1480,1053959974374162527),(1481,963883579619401744),(1482,963883581632667694),(1483,1080981572138434655),(1484,1008919577906372654),(1485,13960339601),(1486,137454054252698),(1487,1121531563521802409),(1488,4722929499351238295640),(1489,4722803383716721393696),(1490,1108012515953549478),(1491,175930249314333),(1492,8855450584058294812829),(1493,13356005721448725102666),(1494,1121528813870252208),(1495,1121530463204991160),(1496,8412728726838417309849),(1497,132505111232617),(1498,931027632500442599685479923744),(1499,76171219020335037466517712),(1500,596757225045783636285458874541),(1501,1139544862452711644),(1502,127008023109782),(1503,2015467),(1504,1139548160450642125),(1505,84122707042446),(1506,111225898279994892151955529),(1507,10738704526),(1508,20771641895413477735266988153133924386),(1509,123709823844505),(1510,111225898279994892219064399),(1511,871548476862227118711013711904),(1512,27918336094),(1513,38690238350587407785787421),(1514,15200693646216236204092),(1515,9076843046387410591879),(1516,75264709168105747360973009),(1517,10335993889),(1518,940902137857207645834503422048),(1519,576512432705716250),(1520,4722875449008146071632),(1521,10335928353),(1522,576512433041326102),(1523,4722789869067065245721),(1524,38690238422650498845114400),(1525,2048139),(1526,4722803383716721393689),(1527,13960339591),(1528,9187573052624927908041),(1529,16510771435),(1530,111225898279994891749154864),(1531,1121520017039089872),(1532,616568497505122282381694959832),(1533,13208413754460270772294),(1534,1126029664986718347),(1535,609136625549358436973670891714),(1536,1121530463808970968),(1537,1139547611231781084),(1538,76473745632148872733720770),(1539,797232803033186448),(1540,1630361895557636173),(1541,7302553858654636807934968194465862),(1542,616568496988541378627886448834),(1543,86322065752118),(1544,175930249977897),(1545,16779059413),(1546,1139544862452711637),(1547,72543814259588907627249807),(1548,15680308985535077679152),(1549,1139544312227045589),(1550,123709354016928),(1551,70377133555760),(1552,626471413319579506172942155970),(1553,576529478088785952),(1554,16778928333),(1555,873792346357121158),(1556,1121528814205984976),(1557,1126033513345016039),(1558,871548477895258300936702566480),(1559,1053937981860438159),(1560,70375052804128),(1561,72846488431803298042544160),(1562,72846193360509895997669536),(1563,810743601982406702),(1564,623997044324487282064988283088),(1565,14315123789751940145186),(1566,8412728729037172129949),(1567,175930451402784),(1568,1108012516355784839),(1569,9187573055923462873301),(1570,13429788193594314203180),(1571,175930450812960),(1572,14905419600110645796898),(1573,9298285045013624406220),(1574,103366736668787293322403865),(1575,13318999627365622546498),(1576,13318846477486608433158),(1577,2271889873848535090615370251567138),(1578,87970997739655),(1579,13893156879),(1580,16779206887),(1581,4612231017759879987229),(1582,98967590600758),(1583,10738581527),(1584,10737606671),(1585,20771479616325677961960456857401491490),(1586,1108013067185733731),(1587,563016481660141600),(1588,609136625549358438623475253442),(1589,1085463729074946190),(1590,5050929130654898388132754884198594),(1591,38689795660247137687830560),(1592,4722875446807511826464),(1593,70375052902432),(1594,626473226450018466892508266653),(1595,1990887),(1596,76473782579687914410311897),(1597,16980344986),(1598,10268860558),(1599,4237577170420660731499775367793933014593404962),(1600,113812742463627),(1601,9187505488733100589209),(1602,132506990485703),(1603,132506990485680),(1604,76171477315286115515400404),(1605,2072796),(1606,12322848430735546228806),(1607,67963555842068352477073370509482319890),(1608,846853145309238579751365017670),(1609,2072669),(1610,3813882065134348635331333489214382666066444322),(1611,2015475),(1612,896312544523829383),(1613,16779256039),(1614,172640103268402),(1615,13318999609771288756258),(1616,623997044508990752148858577112),(1617,616566986015765833424005963970),(1618,111225898334040836526432333),(1619,16779206871),(1620,1925213),(1621,623997044361412295409798979800),(1622,454634856505791655805331191643960242651202),(1623,1711438235534524524),(1624,1108012516423426249),(1625,72846193360509896198996128),(1626,15772426445),(1627,1108004270019059913),(1628,626470506330048875623198916802),(1629,238052857839648),(1630,4722803383716721328160),(1631,16712032471),(1632,623997044508990757096660861129),(1633,139104396075234),(1634,1139544862318485724),(1635,16980558059),(1636,1441222257891737632),(1637,623997044508990749949029916873),(1638,123705595478158),(1639,16779256051),(1640,8892393620597372199057),(1641,16779157709),(1642,1126036812416835810),(1643,9335178535360469106861),(1644,2040051),(1645,122406174359336165880971270),(1646,282282369181081190045405478946),(1647,139103322177744),(1648,114363102445743),(1649,614092919657974896442769686706),(1650,1085486820698218641),(1651,932341891634348177),(1652,72846525446943617089863874),(1653,9076843046387410723023),(1654,1112498520643133574),(1655,128108541042822),(1656,8486479672687237652674),(1657,130303806234762),(1658,7261635015195971080988119685464110),(1659,1085497266528559277),(1660,16443597013),(1661,13577871061738244931632),(1662,74962293209726508034547885),(1663,37783396492990836329824278),(1664,96218677100583),(1665,1950085030084952078),(1667,1008919576967233631),(1668,4722614207239980056598),(1669,14429716627),(1670,3505129099474258599958),(1671,16779051103),(1673,1035947225132884102),(1674,9076834030390720249990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2393486,get4 s2393486 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2393486 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c088c27d12ed 0x1f06328849088df 0x5640af846f11ee 0x25c0ae889501d6) (w 0x105c26188f30476 0x65412344178d52 0xc045bd49d1832e 0x105c4cd89d093e3)) (q (w 0x8ec4f88097020a 0x8ec04b815d006e 0x274401f8424806f 0xdc09789f1025a) (w 0x172a01bc23b012e 0xcec5bd4105842e 0x14c40ed81c88477 0x40c0ad41c98a52))) (q (q (w 0x10960b18a06882f 0x2866164816705e1 0x1fa253dc16d12a9 0x954129890107c2) (w 0x341604483ae94ff 0x4b44ec80950145 0x28e32b8491025e 0x564590c12f1641)) (q (w 0x2862688c33f074a 0x4a441682c90d2e 0x1fa4248867b023a 0x14c427e86551a0a) (w 0x6f447e80a31a22 0x29fc0d988b3007e 0x2a3234bc03710fa 0x6f447e86970146)))) (q (q (q (w 0x28e01b887d112e 0x124434bc6571519 0xbcc38689590462 0x55c07b880b02da) (w 0x2544f580750cf6 0x2243f482530726 0xeac4f5c03710fa 0x2545414a7f8146)) (q (w 0x28c53f8b211507 0xdc43e81bd11fa 0x109440540a3912e 0x2540ad80eb01f6) (w 0x225c0948b21105a 0x27ac0ac40a38146 0x5444ce40a38146 0x27ae4b7803f1346))) (q (q (w 0x94c0b684f91501 0x2cf404087e90d52 0x3f40808a851016 0x27ac0ab80eb0206) (w 0x21f4051896f1a0e 0x2c9c15d40a3806e 0x1b9411844f98462 0x15fc67985748dcb)) (q (w 0x2b344a482a893d7 0x26744d14949837a 0x1314261803f11a6 0x55a0a8c1510146) (w 0x94c5024a7f8202 0x202408087fc951b 0x28d416989d6964f 0x1c8c13e8a3b167b))))) (q (q (q (q (w 0x28ee0ac8bc7023a 0x512679c301075d 0x1f9403488e50962 0x2a3441482c30596) (w 0x26ea546cd0d12ee 0x56c097812d056a 0x5bc58042b582b2 0x4b40ab80f71012)) (q (w 0x22404a87e713da 0x23dc0f882b500ea 0xdc4b7887b11de 0x194432b80a30986) (w 0xcec0e442b59a1e 0x211413e89490e3a 0x1d401b803f01d6 0x7c432a871f0336))) (q (q (w 0x23c56086570ea2 0x343c15a8d0b012a 0x211412986e49293 0x7c44a48157023a) (w 0x2543a880170e3e 0x195c560808f0112 0x343c15a8d0b0caa 0x5460a886e580ea)) (q (w 0x9f43f2816f1519 0x3a442288070102 0x55c075802f01fa 0x1b9443c8a8102a2) (w 0x195405184c5006e 0x28e68782b51a16 0xcec51d81bd0e39 0x299c1d78a110e3e)))) (q (q (q (w 0x56c09780eb0206 0x342c0518d0702b2 0xfc6878655056a 0x195c2bf40a3806e) (w 0x25b428e84ef0ea2 0x66c59e82bd0e0e 0xad6587851c82a3 0x1b960f884ef1099)) (q (w 0x5460de827d02a1 0x1c72383c6550501 0x10fc18f833b02a2 0x65c50887070e3e) (w 0x4b44fe87230336 0x28c408e8129025e 0x1b960de86e482a3 0x211601b825510f9))) (q (q (w 0x28c0a5803702a1 0xfc0a58b5b007e 0x19ec68441518146 0x6f442280a302be) (w 0x3ac01b887d112e 0x1242422c15102ba 0xfe4195484d82a2 0x16442de43f985f2)) (q (w 0x1c4c3508a73033e 0x9dc13f81c10372 0x281468489551112 0x299c025825f0d52) (w 0x19ec43f8875107e 0x95c684427f82be 0x19ec1e7827f037a 0x3ac051815f006e)))))) (q (q (q (q (q (w 0x342213fc1030202 0x19ec41fc1bd04aa 0x9f4444494982be 0x5e453086a912ee) (w 0xdc13f89490fba 0x9fe07580a302be 0x12222bec6570af9 0x9fc42249498926)) (q (w 0xfda13fc15102ba 0x20fc44643f7870a 0x28c0af80370cf6 0x9fc0a8815d01d6) (w 0x160c33d8a1284ff 0x227c24488a70926 0xfc07e8801177e 0x5740a8827f108a))) (q (q (w 0x5443e0427f82a2 0x95c06f427f84fe 0x20fe377822e81bf 0x242a422c27d0545) (w 0x25be284850b19d6 0x3ac0af82550d5d 0x1de43548883113a 0x28c13f815d006e)) (q (w 0x25c4117427f82a2 0x12bc503883693db 0x9fc051815f1226 0xc040a8848901d6) (w 0xaea4fec3af0662 0xb4c277827d056a 0x24f449789390dba 0x240c2f98bdc856b)))) (q (q (q (w 0x271450e8b0d120e 0x19ec15386fd0dee 0x1b7624980a302be 0xaea15ac2b5124d) (w 0x249416981f104fa 0x146c44189291242 0x1bec37b896d13a6 0xad43218533054e)) (q (w 0x13bc13e8aa4856b 0x20cc41c88351076 0xdc01f86dd056a 0xc7c4d084af082a) (w 0x18a36ec3b10602 0xc6c0ff84c1027a 0x4f60518037035a 0x1fec2778b6b0569))) (q (q (w 0x204440b881b1026 0x3f407589fd0dba 0xdc5df81030ef2 0x124c3288655007e) (w 0x10542578433063e 0xcc41d58385063a 0x122442683af0602 0x9e456d41ff82a2)) (q (w 0x9341288077018e 0x8bc11a8a870576 0x14743b786ef0d5a 0x7c427782d30fbe) (w 0x228c453882307c2 0x21cc450889d113e 0x7fc421888f1132 0x12c18f86550ef2))))) (q (q (q (q (w 0xeac1c2813d095e 0xdc13f8bbf0ca2 0xcc40a88489007e 0x1de42683af0602) (w 0x31c13c858b15b5 0x2ce454382bb0ad6 0x7c43b787670d5a 0x1eec58640c785a6)) (q (w 0x145c2998ca1114a 0x6dc27782d3018e 0x228c4538823037e 0x21cc44e8801113e) (w 0x19ec44b888f1132 0x28c0af8037007e 0x222a063c18d0926 0x13bc13e8cff154a))) (q (q (w 0x6f44428889111a 0xb4c51b82ba836f 0x249441981f104fa 0x6dc44189291242) (w 0x1dc0638037007e 0x3ac025813d095e 0xfc5df877901fa 0xc0418f86510caa)) (q (w 0xec41d784330662 0x122442683ab070a 0x6f40ff407782a2 0x299c508875b0e3a) (w 0x404081877900ee 0x1de0a8815d006e 0x31e3868a010545 0xc7c1a086e5167d)))) (q (q (q (w 0x195437a8a81087e 0xdc5cc803f0cae 0x2a1468789a3023a 0x124209ec07702ba) (w 0x4f405181518296 0x57c1658976836f 0x131446f41bf8146 0x6fc55141ff9202)) (q (w 0x1954540865104fa 0x4f40758a85036e 0xcc689407780ee 0x1dc0a7843f0876) (w 0x14c209ec03f0146 0x1f920dbc0310066 0x33220dfc7e9098a 0x94c051815f0cf6))) (q (q (w 0xdc5cc8081037e 0x1c344ac898c849b 0x2040df8253049a 0x2a8c01b8b9900ea) (w 0x1bd401f8077146a 0xb2c4d68a88837f 0x1aa454085cf0a92 0x2b4055843b0882)) (q (w 0xdc0df899d0132 0x2a8c0a7814d02be 0x28c03b813d146a 0x195c59840ad807e) (w 0x2b60518077015a 0x4f60518b3100ed 0xb2c0f8825515fd 0x195c32886f51546))))))) (q (q (q (q (q (q (w 0x1dc03a815f0cf6 0x7fc01b8b990146 0x1dc0a68491015a 0x340c3b740ad8146) (w 0x1d4458189d6837f 0x5c5608bbf0ca2 0x28c03a815f007e 0x2b404a8089011e)) (q (w 0xf3c49941ff80ee 0x240c3fa8bb709b6 0x146c2778533122e 0x1bb43b489c50a3a) (w 0x19ec0f88acd0dd2 0x22403a80a302be 0x6f42498077015a 0x94613e8ad2849b))) (q (q (w 0x8cc12482571569 0x1fc418e838b04a2 0x1d4126890f125a 0xfc051814f1462) (w 0x195403b80ad0112 0x2b5a126c1bd0ca2 0x1be426d85df0796 0x33d43b68767138a)) (q (w 0x28f44438bb70a66 0x20844e182d30bf2 0x12bc277827d06ea 0x222444687dd063a) (w 0x21d443e8881110a 0xdc33d824d10fe 0x53c518841d02be 0x2b4044803f0146)))) (q (q (q (w 0x124c328865500ee 0x13e45778922849b 0xe2c41982d3147a 0xc7425781f104fa) (w 0x1fbc4908929124a 0x9344b788fd1106 0x1d40af80370cf6 0x195405f80891462)) (q (w 0x122420784930ca2 0xe94198831f029a 0x10ec22080ad087e 0x1dc0a7803f03fe) (w 0x6fc28b41ff8146 0x2edc2e685330492 0x208c1698a3d1142 0x12bc0f884ef0716))) (q (q (w 0x229c4518897063a 0x21cc3ef889d113e 0x57c01b867b1136 0x19540448a3100ea) (w 0x122420784930ca2 0xe94198831f029a 0x10ec22080ad087e 0x28c03b814f007e)) (q (w 0x332201fc13d03fe 0x195c01f41bf84a6 0x28c0a78bbd027a 0x27d201fc077015a) (w 0x179a01bc03f006e 0x194453b40778c0e 0x4f632b8490815b 0xeaa0ffc0ad11ed))))) (q (q (q (q (w 0x2af432e424d9662 0x9e60de88fc84a3 0x343c32882cb120d 0xad62a4852a84ff) (w 0x273c47380ef0549 0x1a5c13f82bb0e0a 0xcc601f8d0f006e 0x1fa21bac1b3045d)) (q (w 0x202c386817d037e 0x9f415d833112d6 0x1a5c051815f0cf6 0x241c32a8903006e) (w 0x6fe13f8d0f0ca2 0x225a13fc08912f5 0x9f444a41bf837e 0xbbc386896b0576))) (q (q (w 0x23cc051815f0cf6 0x195c47781f10caa 0x130c47b82cb006e 0xfc6878651037e) (w 0xfe1d88bb2806f 0x28e13a82cf0575 0x5b433d80ef1a11 0xb3e5388ce8837f)) (q (w 0x21b427443318b9a 0x34321e5c03709ce 0x19ec57244db84fa 0x1a5e1ad8a5689f3) (w 0x113c17989531681 0x19c56d46dd8cf6 0x13bc2ed406580ca 0x1b962a985c880cf)))) (q (q (q (w 0x16fa03bc62100ed 0x9e444b46e98782 0x1bb6349893684f3 0x16ea37ac6850b71) (w 0x1a445e646fd84aa 0x1c2638486d28e0b 0x2438f47bb8596 0x56a3eec917001e)) (q (w 0x210e07d88218126 0x902426c12d0dad 0x3c0048197032a 0x18d2436c0130362) (w 0xe1c55b425184a2 0x21fe2e585cf10fb 0x220e04680930345 0x902442c5890689))) (q (q (w 0x3152443c1dd03ae 0x2bf430d489982fa 0xf3c46f46198c32 0x5fc0ad461b877e) (w 0x267608585ce92f7 0x72a4d0c59b0b95 0x90c120809303ae 0x1a943b184f29347)) (q (w 0x27f653e815893eb 0x29fa065c6290195 0x110431c4a05824a 0x1841014a0789ce) (w 0x21c04680169427 0x1cb44704a3b8126 0x28f62f9892c8e5b 0x295e3fc85f30fe9)))))) (q (q (q (q (q (w 0x1f7a533c6070ce5 0x75c1224a7780f2 0x2a063138ce294ff 0x6de0db81c70489) (w 0x139a063c0c705d9 0xfac18e4a8588f6 0xd41224a8787ca 0x194c3cb4a89805e)) (q (w 0x172a2bcc57b0af2 0xef426b4a8d83ba 0x91402f82029547 0x75c0d28887154b) (w 0x14d42dd488783ba 0xc2c08588588b77 0x27cc59148598626 0x285c33b49f38b36))) (q (q (w 0x2b062a485ca956b 0x302a566c3b11979 0x42c27244218842 0x2b5e2cd867295a7) (w 0xc722e0c5c10ce1 0x160c5f04adb87da 0x13415f4ae58d0a 0x7c44ac896b0462)) (q (w 0x2bf60f8856a95df 0x180a4e6c9cd0465 0x22c1d54b018f4a 0xb92587c3df161b) (w 0x2752171c2e30356 0x193451f42e58d2a 0x5c434a8c3093ab 0x2c8e01c8436947f)))) (q (q (q (w 0x2cf6224844f1015 0x2cf440c844b1209 0x239c22d8808967f 0x2dae2a98b6696b7) (w 0x6525ccc14d0911 0x23d25d9c12d025e 0x12225decb3f16b6 0xd6c4b04bcd8946)) (q (w 0x112c4814bdd886e 0x17c1204be1902e 0x12cc2d5867880bf 0x17c12245ab862e) (w 0xe3e1c7806e80bf 0x338e1888bb11395 0x21fc3228411059d 0x194c66a42cf8c92))) (q (q (w 0x7840ed824499d3 0x33fe2aa887e99eb 0x189421b835b0c91 0x299e3268a669a0b) (w 0x341e34887390cf9 0xdcc4f380570461 0x30b451380b70cfa 0x140c2c7896505f6)) (q (w 0x25e434885bf0b7a 0x341c1cf83a10642 0x15e1de8691098a 0x1e2424984350b79) (w 0xc865ac84ea816f 0x36413985f10541 0x287409a82bd0cbe 0xa8616986c713a6))))) (q (q (q (q (w 0xdce164816b1391 0x28421cfc4651699 0x2a9a4b2c0f701f6 0xc0c27e4979811e) (w 0x1e46284879089fb 0xda27dc50909f5 0x14342d647998f32 0x27263298c2a8b5b)) (q (w 0xcca615c62b19d5 0xe467643338c46 0x2cf659e8b5a985b 0x30524eac62113a9) (w 0x1a246644b5b8c1a 0x2f0632b8bc0982b 0x207a373c6850dcd 0x193403b481f8026))) (q (q (w 0x33261ec86e480ef 0x2d12574c68315d1 0x3ec44c4b458d0a 0x27ce32789f29133) (w 0x2dba660c3151981 0x18a43834b6f8c52 0x2a8e3488aa28e0f 0x3412265c6950995)) (q (w 0x29a430f4ceb88d6 0x30363128c0c8c3f 0x11fa625c6571895 0x193c359447f8c9e) (w 0x214634288508d67 0x136a355c6930d55 0x69467f44db82c6 0x2e863418ba099db)))) (q (q (q (w 0x1f1a5dcc1ad1771 0x1a2455047c78d22 0x2fa63428be89543 0x271a631c50518c5) (w 0x14145e449c78d1a 0x212628188489793 0x2fb24f7c64d13dd 0x1a3c6194bed8d2a)) (q (w 0x2ed63478bb49867 0x2f1240fc1b1103d 0x1a146524bc58d22 0x31362618c4c994b) (w 0x118a551c4c51545 0x6b467e44638d16 0x25f6349897c99fb 0x271a3e3c4c50f8d))) (q (q (w 0x1a2461149c782e2 0x1eee34487ba9847 0x25322b1c68b0ac5 0x1e41d04cff8592) (w 0x130e2618323077e 0x56a682c2db1541 0x1d458f4d07806a 0x13dc5eb83449a1b)) (q (w 0x90a1a2c9570c4e 0x13bc28c4bd7829a 0x161c2c289da9a1f 0xe42908cee9a23) (w 0x23941df87f88a43 0x17c10b82029a27 0xc4455b4d178482 0x3466191851a956f)))))))) (q (q (q (q (q (q (q (w 0x346e285850d0b95 0x347647283231251 0x2d1255bcab70ab9 0x16242af4d1f943a) (w 0x14d449e4d218a56 0x49c0ac4d239252 0x327c2a24d25811a 0x2a9e0468aa68a8b)) (q (w 0x327e3f483c111a9 0x220a4c8c0871321 0x14d449c4d27955a 0x14d44974d29924a) (w 0x4c4e84d2b9242 0x3c00987409a5b 0x14c2697c91b0012 0x145834885910a))) (q (q (w 0x23cc2f988f69a63 0x169c30c8cd69a67 0x34de25c8b589a6b 0x247a1fcc45507f1) (w 0x34e648d89170be6 0x1d044eb85f30fb9 0x34e4004800f0026 0x3c009819a9a77)) (q (w 0x65269ec5090012 0xf044704d3f8026 0x17cc4994d418fea 0x31643af4d43926e) (w 0x7f42ad4d458bda 0x351e18083a683fb 0x14d431a4cf199e2 0x36c06e80649a93)))) (q (q (q (w 0x179a06dc137026a 0x1e2c37341358c52 0x9a41214137968a 0x352e53986e68f17) (w 0x2d3a6a6c7550e49 0x10ec21f8a3106b2 0x2ade55b887e969f 0x1f2e34187cb15d1)) (q (w 0x192264ac3231929 0x3bc4af4d4f95ee 0x19fc4db495f889e 0x131c6788806936f) (w 0x203c4ee4d519012 0x24fa6a9c037100a 0x203c6a984a10946 0x204a49fc037100a))) (q (q (w 0x17242bc88150b06 0x1c3c50e86610b02 0x94c57f82f103d2 0x1f54275815f05b6) (w 0x1ffc1ad80750112 0x124c5a883a70756 0x129c3fd893f0cf6 0x201440784a1063a)) (q (w 0xdc252881b0946 0xc745a9893f1aa2 0x128c402880f0942 0x34143fd493f806e) (w 0x205c0af817b0be6 0x206401b862909d6 0xb6c12f8c6e95ff 0x24fa637c67b02ce))))) (q (q (q (q (w 0xdc402880f13ba 0x19fc5f58b26927f 0x2d645b084370206 0xd5c4048805101e) (w 0x203c25184a1063a 0x201c2638805006e 0x189457f4b61927e 0x57c6824aff9012)) (q (w 0x190c27585f11aa3 0x17cc64b88169aa7 0x206401b84eb1aa2 0x2bfc21b835b1aa6) (w 0xc745ac881b16c2 0x128c25288090ff6 0x201c26384a70942 0x20144078037127e))) (q (q (w 0x40c593493f8926 0x27a41764aff883a 0x2d863288674964f 0x4c00780090ea1) (w 0x25c41764d51921e 0x240cb49718462 0x240744d538026 0x355646c8013001e)) (q (w 0x355e46d81bd1125 0x8ba2bbc64f0aed 0x19124fdc5db13f6 0x42a6acc6210c0e) (w 0x2cec1514d5b8c26 0x9f427781bd15fa 0xdec2038c4e9677 0x176c1a781d10a8e)))) (q (q (q (w 0x146428e856f0bbe 0x13bc0f88b3b045e 0x1bec3be896d13ce 0x9f415186f70df2) (w 0x1e44704547837a 0x1a3422d8ba28df7 0x2cee01b8903102e 0x3c009800913b1)) (q (w 0x5a40b287d4989f 0x357e34689669abb 0x1401882030485 0x358e00780169ac3) (w 0x1c72627c8fb189d 0x242c00780130012 0x1f7600987dc9acb 0x249a41fc83f0da5))) (q (q (w 0x173a6b3c8a5037a 0xd7c2364d6987c2 0x1a1433e446d86ae 0x35b6097848c9ad7) (w 0x35be0ac802f02ad 0x3046b8c27b0551 0xaf402981f49ae7 0x3fc0cb4d758576)) (q (w 0x185452a40f981f2 0x12c45b040ff85ca 0x67a6bbc8f71056 0x23b40dc80670bf6) (w 0x14c0f685310d42 0xaec0d980210182 0x9f44228ac51652 0x23a442788f31056)))))) (q (q (q (q (q (w 0x1f244ae84c7115a 0xbbc3868a0112d6 0x22141a540678d12 0x7c40ae8b950126) (w 0xaec0d980eb023a 0x25744228ac5057a 0x19c3868a0112d6 0x1a24165839305de)) (q (w 0x19e33f88f304fa 0x2a61b180a9008d 0xd2e287850b0c85 0x6f44904b958cfe) (w 0x35e6119898d113e 0x307a6bdc7b51261 0x1a3c49a4c1f8d12 0xc3c30f4d7d8d26))) (q (q (w 0x5fc01b461f8606 0x1e2e043878a9aff 0x26aa6c0c3230741 0x71412249ab82fe) (w 0x360e3448660838b 0xeaa6c2c2730bdd 0x17fc66e4d878106 0x197c330820d0be6)) (q (w 0x83426682ee841b 0x1b4c5e88717143a 0x133624a8718841b 0x26ea16bc2d705b1) (w 0x90a16cc843024e 0x1e9266ec1e9010e 0x12543924d898eaa 0x115c5e74495892e)))) (q (q (q (w 0x125e24b84cc88af 0x13362f985ff13e9 0x846ba819d0385 0x2804562827d108a) (w 0x840e1419d92d6 0x2f3e0fd857e93eb 0x1b5a6bac0750755 0x34cc55546d7824a)) (q (w 0x21c0ac4aab91e6 0xe0e1c185969b17 0x260a2cbc77d0ad5 0x2441214983812e) (w 0x363e36b882a9b1b 0x234a0d0c1270341 0x15245d74d9196a2 0x156c1f185cc975f))) (q (q (w 0x19143238b5f08ee 0x160c2cb8d6a8ab7 0x1f163e286d29b27 0x6726cac59f1449) (w 0x14c35086db0dc2 0x139c25a8a86833b 0x47451946db89d6 0x25ac56282bd01d6)) (q (w 0x672370c27d1402 0xaf415d80c10042 0x28044b58ac5108a 0x67613e82ef0e1a) (w 0x23c429a825f17d1 0xec41ef83dd0fce 0x1c344ae803716a2 0x2fa6165868905de))))) (q (q (q (q (w 0x25ac6cbc70d0f69 0x7a454482bf0492 0x34c17a811d1376 0x2fa40af815b02b2) (w 0x25c47682cb1a62 0x2fa62e9868115f6 0xe5c19380650149 0x18c412485390a2e)) (q (w 0x17b461985cd09da 0x42c2f885ff0b02 0x128455086611056 0x2fc2458493094e) (w 0x2343f389bb13fe 0x22b403a80870126 0x22bc42788eb11d2 0x251c2e9868115f6))) (q (q (w 0x1c4c35c870f143a 0xbbc386895d006e 0x117439240a58d12 0x8442c9803d08aa) (w 0x1a8c58282490d3e 0x7040dc824500ca 0x57407587010366 0x1c3c08e82b90242)) (q (w 0x1a2417787110d82 0xf613d82750596 0x110450185f101c9 0x4cc29c8064817f) (w 0x106c2f680d909da 0x124c05f8ad30c22 0x289409680ed0542 0x754131815d054e)))) (q (q (q (w 0x91c12182f50366 0xb8c01e82bf03d2 0x1f9c40482b31056 0x22b40c08d7f02f6) (w 0x22bc42788eb11d2 0x1a0457d86210cb2 0x251c4b58a010ba6 0x29401b870f0d8e)) (q (w 0x1a24177870d12ba 0xb2c4768be911a6 0xf644a827b04ea 0xbd4032c11d1551) (w 0x57205fc15b02b2 0xa9415e80eb023a 0x234c05280bf007a 0xbbc386896b1402))) (q (q (w 0x225447686890596 0x97c374403d97d2 0x21c0c080be814b 0x23c429a80a50fce) (w 0x25745398037007a 0xbbc386871312d6 0x234c47682cb0d12 0x174c3408afb17d2)) (q (w 0x59c6c78808807b 0x2343f389bb02da 0x3660af80870126 0x26ec3da82491511) (w 0xbd4069870d03f6 0x2fc0ad815912d6 0xb2c01e815f01b2 0x39603089ba817f))))))) (q (q (q (q (q (q (w 0x34c4fe82f5006a 0x57c06c815b02b2 0xf662c80bf007a 0xbbc386896b1939) (w 0x23cc13e82cb0d12 0x7a45c040bf912a 0x56407582f5023a 0x57c44a80d902b6)) (q (w 0x2aaa05fc8f3017e 0x1f2450e82bb0aca 0xbbc386870f12d6 0x1a2442788ad033a) (w 0x2bac479827d0596 0x2b12099caf50cb2 0x564075811d1472 0x6760af80d902b6))) (q (q (w 0xb2c11286810266 0x2fc28888f304fa 0xf644a803d017f 0x34c1218a8901c9) (w 0x202416c882a81cb 0x564069816d02ce 0x4ce06c815f02b6 0x19a108c6550079)) (q (w 0x5ec32b88ef09fa 0x9041248c1f006e 0x6cc08e81e902ae 0xaf415d88d301d6) (w 0x25ac3708ac5108a 0x1a24177870d1402 0x2254479827d0596 0x23cc13e819d00cf)))) (q (q (q (w 0x2254165803d0422 0x676621810a807b 0xdc47a8bbd1abd 0xefc6c8421191ce) (w 0xaf408e86a88543 0x9cc177870d12d6 0xace1658689007a 0xaf216cc087178d)) (q (w 0x56c08e80eb146e 0xacc0af80d902b2 0xb2c01e8273112a 0x57c03380be81b3) (w 0xa1406a80d702ae 0xf601e889501b2 0x2b72033c54d1341 0x172c47a80bf8be2))) (q (q (w 0x239a06acc031776 0x23ac1e783c113c6 0x1f9c53985bd115e 0x289417982650e26) (w 0x19dc3078581043a 0x1a4c124864d0cea 0x99656685ce81b3 0x31ca159c3c31a99)) (q (w 0xb8e4738695006e 0x33ba193cc87142d 0x6cc12043978062 0x101c30243c383d2) (w 0x122e36c869e8837 0xe3a2a6c0750485 0x50c0a386790306 0x35c06881ab052a))))) (q (q (q (q (w 0xa0e1428283001a 0x51c0c18223071d 0x3406b80d10286 0x19dc2f285e30502) (w 0x346141864d0cea 0x333a0c1c03d03fd 0x3dc4de41ff8c9a 0x139a141c15702b2)) (q (w 0x3312142cc3508e2 0x3940ac42958be2 0x104c0a440e582b6 0xe3e3268c588293) (w 0x9240c18cff1055 0x164e08e8c7a8acb 0x2864386803712b9 0x1a54124817d0fce))) (q (q (w 0x60c415817f11ce 0x159427480368bc7 0x23d42dd88f10b8a 0x2eec0ff88ed0b02) (w 0xf447b864d18b2 0xb24178871314e6 0xb8414f82491056 0x2cd447982190306)) (q (w 0x924178870d12d6 0x22540c1882b0592 0x179613388f08acb 0x183c10e80d9144a) (w 0x19342b286750cee 0xa0c08e8b3511e6 0xf447b88951086 0xbc4386896b0bc6)))) (q (q (q (w 0x9240c1882b0592 0x239c54288f481b3 0x178c06c86950d1e 0x13a42398a8681b3) (w 0x1596473828389ce 0x57c099816b0fce 0x20ac45788eb01b2 0x166c6a240d98306)) (q (w 0x23d42c085bb11e2 0x31640ff8bbb11da 0x29cc01e88f70c9a 0x20240b182eb0e26) (w 0x92441582c901b2 0x60c1708293053e 0x164c59a42938432 0xa4c2f1c8f3053f))) (q (q (w 0x1c344b5803d11ee 0x20240b1889505d6 0x60c41582c901b2 0x16ec2f242938492) (w 0x160410e88f5144a 0x19dc47686070c1e 0x9243268c590cea 0xf447b82930bc6)) (q (w 0x1c4c539870d12d6 0x20240b1889505d6 0x60c41582c901b2 0x7fc2f142938492) (w 0xb2434788f512d6 0xf447b82931056 0x58c44a82eb0e1a 0x20ac16480d91012)))))) (q (q (q (q (q (w 0x72a06cc2490306 0x345c6b082e1034e 0x3542cd82938442 0x3640c1803d11ee) (w 0xbae01b86d281ab 0x160431a85f11775 0x23d22f1c5bb0a6a 0x1f9c12f85e303fe)) (q (w 0x35447882eb0302 0x23dc3268c5911da 0x1c444a88717007a 0xb24177871314e6) (w 0x1f022f1c1831056 0x178c4798b35023a 0x2254177870d12d6 0x20ac164803d11ee))) (q (q (w 0x32ec3d945e38306 0x60c41582c901aa 0xf447b864d18b2 0x254450382ea81ab) (w 0x14d417787110e2e 0x35447881ff11ea 0x23dc3268c5911da 0x60c41582c9007a)) (q (w 0x2ca455940d58bc6 0x354479827d0b26 0xb2401e88f7112a 0xb8a06ac1831056) (w 0x18d429a88f115a6 0xbbc220871112a2 0x183430388f51406 0x316433a88ed0be2)))) (q (q (q (w 0x23dc45788eb0c9a 0x60c41582c9007a 0x25ac14f40d581aa 0x35447982ef0e1a) (w 0xb2401e88f7112a 0x172a06ac1831056 0xa4a0ffc66b0c76 0x188c0ff8671198a)) (q (w 0x85417041ff8d02 0x15542ad82971346 0x199c33285cb1582 0x19d20ffc1ff0cfe) (w 0x2b4a10ac64d0c0e 0x19d434086130c7a 0x19e46ad85cc8527 0x16945af8bf8853f))) (q (q (w 0xa4c33f829f0cc6 0x239c47a88f103fe 0x23ac34a868f0d26 0x60c01e88f7115e) (w 0x159440440d981b2 0x4cc0b1816b0fce 0x23ac06c80d502be 0x3560c1882b115e)) (q (w 0x36645788eb064d 0x1f9c04b817d01c9 0x135c55183cf11a6 0xbbc4048715138a) (w 0x1f9a072c8f5138e 0x1ab412f82bb19ba 0x2be413e86d3129a 0xa843f341338d02))))) (q (q (q (q (w 0xdc1b983b104d2 0x20ac47380d50926 0x234a0ffc2490306 0xf3c1de87e7161a) (w 0xdcc1d881ff11e2 0x354249803711ce 0x129412481831056 0x7fe06a803d11ee)) (q (w 0x173c6b0851f19dd 0xec42cd85a71a2e 0x194426b80d90d02 0xbbc4788715138a) (w 0xdc473816b01ca 0x354249803d11ee 0x7fc0c1882b0592 0x35401e88f7094a))) (q (q (w 0x3584677826481cb 0x3642cd85a71a2e 0x4cc34088f10c46 0x124c01e88f7112a) (w 0x3940ff82c901aa 0x20ac473816b006e 0xf447b86510306 0x35401e88f7094a)) (q (w 0x1a5425288e681b3 0x35401e88f701b2 0x3563348642807b 0xeaa06cc2d10d3d) (w 0x3522072c94507ee 0x10445dc41338d16 0x2b045d782cf0c92 0x22bc47588f114a2)))) (q (q (q (w 0x60e3178af511da 0x2c620ffc4ed15f9 0x194c5208cd50b02 0xa4e5f589ea84cb) (w 0x8d428e81f109e9 0x1aec07a801b0046 0x9d413d8c3b0daa 0x6f415182a7108a)) (q (w 0x2aac1068ba08047 0x23a42b08c7711e6 0x2a4c47382cb109e 0x23dc60f86890f9a) (w 0x325a106c8ed006e 0x1eec13e88f31576 0x93c10688ef03e2 0x239c38b84cb0046))) (q (q (w 0x1bfc3e687690596 0x213c34486d30dde 0xdc47b8c1f11d2 0x225401e887b11ea) (w 0xa7e3448ac8841b 0x6f41198075178d 0x8c34486d30dde 0x57c0b581711056)) (q (w 0x1bfc377884f11d2 0x1a243e687690da6 0x2aca150c8ed053e 0x1b4c37f827b1ae6) (w 0xa7e14f88f685a3 0x3652171c2550f69 0x60c56082ad0556 0x307c124825511e2))))))))) (q (q (q (q (q (q (q (q (w 0x144414f81711012 0x2bf20c1c8f70542 0x1b5456084f30b02 0x92412a8c3b11e2) (w 0x1eec051827d183e 0x2ce40c188ef03e2 0x23a43698bd10d5a 0xa842888689109e)) (q (w 0xdc473820d11ee 0x60e01e887b112a 0x1a7c3b084f50a71 0x7ac00d8b050d42) (w 0x251c11782a703de 0x9d413d89591402 0x31c593870d04fa 0x6f416586890f6a))) (q (q (w 0x307419884ea841b 0x23c43f3818107de 0x23ac124825504a6 0x7bc351429f915e) (w 0xaec0dd80c10ec6 0x21145628b3509e2 0x22b44798aab04fa 0x361415d42a1909e)) (q (w 0x194c27b8b770c4e 0x28044b587c90542 0x1ed4106870d11da 0x23a44568561053e) (w 0x60c43d8895109e 0x23d401e88f70596 0xa864f687b4841b 0x29c4175c38b0639)))) (q (q (q (w 0x88c2d643278b9a 0xd941b385d1017a 0x307461a84eb169a 0x94c3f3818107de) (w 0x265c47882a10492 0x23dc45788eb037a 0x2bf205ec8ef03e2 0x1a7c3b0858b09e6)) (q (w 0x9f413d8b050d42 0x1ddc57782bb0146 0x1c340dd81b512d6 0x7c416587b50542) (w 0x30741758c348663 0x21640c083ef0b9a 0x95412988f10fce 0x2f447683310492))) (q (q (w 0x23a4456820d11de 0x2254457884f11d6 0xf447b818310f6 0x14f41cd832a817b) (w 0x1cac27a85190a3a 0x1a84351869f0ec2 0x251c153801b160a 0x9f413a827b1402)) (q (w 0x2c9c38681ef03d6 0x307c3da82a1018e 0x31e0de82cb0d12 0x31a106c4a10215) (w 0x23dc42788e9115a 0x2892063c29f0ac2 0x14ac103860b0aa2 0x1a8427b819f19d2))))) (q (q (q (q (w 0x6d413e827b11e6 0xafc02681b30376 0x25c415082bb0146 0x225442788e9115a) (w 0x1c344b582cb0d12 0x13dc13242078f6a 0x13c42fd85da84cb 0x1a8c3508763033e)) (q (w 0x2b140dd81b50182 0x23cc59a827d108a 0x7a40f781eb04ca 0x25ac3e48a1d040e) (w 0x1ed4386870f1402 0x225442788e9115a 0x23b42b082cb0d12 0xa7c063862f15ea))) (q (q (w 0x1742063c8f7112a 0x11ec1c5838d0092 0xfbc27584e916be 0x94c47887e70302) (w 0x22bc475824904aa 0xa840de83308093 0x31c47781f10092 0x23a44568183017a)) (q (w 0xf443d8895109e 0x6d4151404991ee 0x31e2518b5e817b 0x272a0c1c1f10e11) (w 0x2d7c275420796be 0x13ac25c8b5e84cb 0x8c176429f89d2 0x1bbc37f87690996)))) (q (q (q (w 0x1a5436987cd0e2e 0x4a46438ab08543 0x5ac478882b0b36 0xbb4177824904aa) (w 0xbae34a88af11d6 0xdc42788e90541 0xf443d889511ce 0x23bc2cd8a408543)) (q (w 0x6c11a81e903e2 0x23c40cf86bf01ea 0x954127824b04ea 0x132c17682a3054e) (w 0xb4438b86ef0dfe 0x225442788e90da6 0xdc024803d10f6 0x1b4a168c8e70d2a))) (q (q (w 0xb4447988450dfe 0x239c34a8037112a 0xbac2b788ee85a3 0x30ec02a86d509e6) (w 0xaec15f82750082 0x1c5c176824b044e 0x2f4436989d31672 0x213c47488ad0ba6)) (q (w 0x239c34a80370092 0x21ec44a81b50376 0x89c17642eb807a 0x1b4c4e987170576) (w 0xbac479827d17a2 0xf443d889505a2 0x23b44738695006e 0x184c1ed42a18542)))))) (q (q (q (q (q (w 0x176c20d85de85a3 0x2fb4206860285d7 0x1e94011845b15c6 0xadc117824f0d4a) (w 0x25443b482a3108a 0x1b4c3e686ef0dfe 0xb141638695037a 0x116c1f08bb48047)) (q (w 0x1aec03d80f511a6 0xb9c02088f10fce 0x954129824f1876 0xadc11a822f0036) (w 0x22b415182a704f6 0xb14163884f11d2 0x17a405f852a8657 0x263205fc62709ee))) (q (q (w 0xdec028859904aa 0x2fc477856f0ad6 0x22b413982b70082 0xb1c47486a50f0a) (w 0x2ef2198c2c5109e 0x14cc25f863901a2 0x13dc05f852b0b12 0x239c34a88af11d6)) (q (w 0xa84164882b0586 0x189c024864d11ea 0x2f7c02a8cda817f 0x2fc47781f10ade) (w 0x1b54279833117ca 0x6ec0da819f0d3e 0x1bfc4a8832b0366 0x1f3459c87170dde)))) (q (q (q (w 0x174c3268bd10da6 0x23b416282c70d2a 0x239c15088f50046 0x21ec0248659006e) (w 0x23a44278895007a 0x3141fe40bf915a 0x1be42ed85df0bea 0x15b2068c6f317a2)) (q (w 0x154108897d188a 0x3d4350810702e2 0x13c40f88bdf0182 0x1afc36a878501a2) (w 0x6ec0cf869f0d4a 0x1c5c37f8845017a 0x2f443698be51672 0x8c05f88f304fa))) (q (q (w 0x225442788e9115a 0x12432c803d10f6 0xb1c4738695006e 0x8e47a82a1058a) (w 0x35da05ec4b10429 0x23ca05fc5dd0be2 0x1b4c37f80bd108a 0x239c34a8037037a)) (q (w 0x346164882b0586 0x15b432884b10869 0x32405f421180aa 0x7c45ef82110d42) (w 0x1b543d282eb09e2 0x6d40cf869f0d4a 0x1be437f88450376 0x9f45e886d31672))))) (q (q (q (q (w 0x22b406880bd11e6 0xdc32c884f11d2 0xb1c16188e70d2a 0x18bc164882b058a) (w 0x21ec44a82a10046 0x1c9a011c049007a 0x183433a403d974a 0x2fe2cd85cc817b)) (q (w 0x3460c083ef09d1 0x173a108c40f064d 0x283401142a187ba 0x2de42bf40238092) (w 0x173c2d48af08093 0xf9c56d43278b9a 0xaea193c3270657 0x954611433183e2))) (q (q (w 0xa6c14b867286cf 0xe361f6872686e7 0x18d431c840b0c05 0xfde1bd85988737) (w 0x106e2a583ed0b9d 0x14aa1c6c38d18e9 0x139a1bac1f106ea 0xf945af443596be)) (q (w 0xa0e0c4828287cb 0x26aa25ccd4b0e25 0xb3c2e5453987d6 0x31742aa88a0859f) (w 0xbe417e84308a7b 0x8ac122801e8aa3 0x8ae12480750366 0x2b022adc3231615)))) (q (q (q (w 0x1fca2b2c2210432 0x162630d87e5077a 0x164e0d8800f1aa5 0x1dca2ccc1bd1429) (w 0x166c49745dd83aa 0x29a448b45e3926a 0x17d648b87dc8bcb 0x24da302c25517e9)) (q (w 0x45a308c83705b6 0x1a5447340f981f2 0x6f44e68d808c37 0x141c28186328c7b) (w 0x198e2a486488c67 0x199618183010a51 0x199e00480131ac5 0x722023c0470235))) (q (q (w 0x46e181800b0602 0x299a335c2c90fad 0x30c22d1c5a305be 0x2d235cc68f04aa) (w 0x9f455940b580d2 0x5ac0b987d68d7f 0xaac30586468d83 0x1b1e0de8d188c17)) (q (w 0x1b8634a84490c71 0x1c72380c3230a39 0x237a384c011002a 0x502395c8dd0b06) (w 0x4c39147b39286 0x54a3e0c00f0012 0x4c3904153824e 0x20a23eec00f0012))))))) (q (q (q (q (q (q (w 0x88443f47e782d6 0xc7c0e4484f8b96 0x22be2d28c2890f7 0x24e2474c2130b25) (w 0x232c48c892f0a8e 0x25c60f8892e92d7 0x1f924cbc1f11255 0x1f724dec8df04ae)) (q (w 0xc8c49147dd9226 0x201c22d88e2938f 0x199e3f68666939b 0x35743fd816f0fad) (w 0x206c22d893c93c7 0x206c22588f693db 0x27341de894e93fb 0x273626484d509ae))) (q (q (w 0x19824ffc72b11c9 0x2752503c8e50e56 0xef44b34a15903e 0x4ae09584889433) (w 0x1fd220ac4150c39 0x24ca30ec8e1077e 0x24c2512c9371742 0x1ec43c94a3783e2)) (q (w 0xcee288833b12de 0x24d24b7c50b0a51 0x2469f4a25944a 0x2aba51cc00f0362) (w 0x294629a8a4192ba 0x28f2542c3bd100d 0x65c2bf4a3d8b06 0x1f0641887c09553)))) (q (q (q (w 0x2aae1d883ad0b11 0x1c82510c1271441 0x2abe38e874114a2 0x2aee3fb807911c5) (w 0x57237dc6fb0fe9 0xa40544ac9811e 0x4d632a81348153 0x1b5a566c0fd15fd)) (q (w 0xc5442c4adb82ee 0x2b762638d8090b3 0x682052c6930149 0xc342c641a182f2) (w 0x2bae1858ce28b1b 0x16ea22bc4c508ad 0x346c53544c58d16 0x12ce25989ee8b77))) (q (q (w 0x15124f7c3151995 0x6ac69a45458a06 0x13360c984cc94d7 0x9421c1c5050705) (w 0x64402042518d06 0xc9e0d683268083 0x36a167cd1b059d 0x1a4c63f40db82c2)) (q (w 0x2bae18a8aea95df 0x12ca22bc68d08ad 0xd7c4f744b38c1a 0x133628384cc8c1b) (w 0x2a2a302c6930c09 0x1a3c61849ef8d1e 0x2186342886095e3 0xc9a108cd1b0421))))) (q (q (q (q (w 0x18ac19d432784d6 0x2bfe2638c948677 0x237c46d872d12b5 0x2c6610b859292b7) (w 0x2b72593c58311fd 0x30742414b298e72 0x2b641fa8b7789d6 0x29045d08d2296f3)) (q (w 0x12d40a484e69703 0x139c2398c348293 0x2e961e08adc896b 0x34a25dcc4a51411) (w 0x20425c0ca411702 0x16ea476c8ed089e 0x2e045124ab7956e 0x2e061e68718944b))) (q (q (w 0x2fa6483844911ed 0x35925fac4a709cd 0x1f7469d86350a6a 0x16fc58a872a8fbb) (w 0x1ba629a84c50dd2 0x1b36366872f06e1 0x122258ac3c71701 0x2a941204b81823a)) (q (w 0x23c42248900954b 0x22ec4ed4bf9926a 0x3741474c1d90b6 0xa3e5d9815881bb) (w 0x28ea60fc3bd15b9 0x21c5e14c3182e6 0x31164f889d09787 0x149262ecd890735)))) (q (q (q (w 0x217454545258ca2 0x1ce1e9807290bb 0x194c0cd81990bdd 0xf4e2cf8cfc8333) (w 0x167e4ae870d0f1d 0xe9a3c7c657179d 0x1745834bcf87b6 0x35e06b85ee98e7)) (q (w 0x17be0b981710fa9 0x361a63ac16b0e45 0x28bc01b4c7b87c2 0x20a40b38aca945f) (w 0x206a565c023098e 0x1f0a63fc93d0dba 0x2c0c3fa47c38ca2 0x1bee496893b0df6))) (q (q (w 0x23943fc80790731 0xb2c4d643999262 0xe6637d8399192b 0x22244468a611359) (w 0x8cc03c8a56911b 0x2564446895b0c6e 0xbcc38889510e1a 0x18e24adcadf0cf6)) (q (w 0x251c4a8851707f2 0xf1c1e6870d0e22 0x14d412f8c7112aa 0x168461043c78cf6) (w 0x2a5458e43cd8622 0x298604b8c4487f3 0x31c254aca591541 0x1392610c67b0a6a)))))) (q (q (q (q (q (w 0x327601b8c45896e 0x19ae17789550cd5 0x247c69c85830f19 0x1e3629a867b121e) (w 0xda21bc301086d 0x1b744034cbb941a 0x335626388069997 0x23d466dc4c711c5)) (q (w 0x236c66588e291eb 0x29744d64ccb898e 0x19aa66ec929124a 0x142c3e7466b8cf6) (w 0x14342e447cf9326 0x17cc62d4ce38a16 0x238447288e31052 0x57c0bd8023098e))) (q (q (w 0x113c66d4c5b806e 0x8c66a8c5b0046 0x2eda62dc03702fe 0x27a266ac65717ba) (w 0x1ec24f4c97d04aa 0x2e641d547b192de 0x2e6604783aa92df 0x1d8439784f3066d)) (q (w 0x1b9c24e8b150dc6 0x1ddc50e8a73140e 0x1c3c389853f0bfa 0x26b44cf8a030e1a) (w 0x113c16d825f12aa 0x60440388291726 0x19ec0af817f02f6 0x22a446b8b97006e)))) (q (q (q (w 0x131c472872b1722 0x2d641c38c78866f 0x2db44fc46e388ce 0x19ec54f865c8e57) (w 0x1dde65a8b588e5f 0xfe613e83f90f69 0x1e36485878d1225 0x119448d88cd0639)) (q (w 0x359c521499f88ce 0x24f441d888b05b6 0x2af42314a078cf6 0x245c48d890f0fba) (w 0x6a40d68913123e 0x2dbc18e47dd835e 0x19543148a6916b2 0x19ec22086369487))) (q (q (w 0x1c7c64a89d6953f 0x1224096812f10aa 0x2af6220885582be 0xdc5ac87c309d2) (w 0x1bec55d8ad4962b 0x24bc01b818102be 0xd04081843e8df7 0x3374493443f962a)) (q (w 0x25ac0de839895ab 0xe6601b818102be 0x2b541cc888d1115 0x21cc27787028733) (w 0x228c411889d113e 0x57c08e8399114e 0x21ca381c03702f6 0x229c44f87df1606))))) (q (q (q (q (w 0x25ae01b818102be 0x1c0c0ae80750732 0x2d542c08abd0206 0x5ec0af8441087e) (w 0x2d643e185b109d2 0x1a9c0e94399806e 0x5744cd812f13a2 0x11040818854887f)) (q (w 0x10fc04988548d4f 0xe6421fc4410d4e 0xdc5ac87c309d2 0x21cc03c896a8733) (w 0xdc0c088930fbe 0x1c0e0a584888d4f 0x338c1cc47c39462 0xe6601b84e90f86))) (q (q (w 0x11044ba834110a9 0x6f4446434189fa 0x6040bd815f12b6 0x359c37d4873806e) (w 0x1a9c56a88731116 0xd0401b817b02be 0xf0435543418882 0x229c449889f0fbe)) (q (w 0x184450146a79142 0xdc0bd815f1a86 0x1f0c21f83408df7 0x19445044341946a) (w 0x1c444a886371a72 0x244c48d87ed12aa 0x110433d83990682 0xdc274818102be)))) (q (q (q (w 0x164036434196e2 0xf0412f8c1880b3 0xbbc3968a570e26 0x1f52036c67b1406) (w 0x40c62a439982ce 0x195c5048776887f 0x2d8c3d783408eef 0xb6c0b18a028683)) (q (w 0x247c69c88310f87 0x1c8c2f987c290e7 0x4400a88c911a2 0x11044398b4d0016) (w 0x1f0e01b84a7094a 0x195430f8a691699 0x11a449f87c3094a 0xdc22f84a3133e))) (q (q (w 0x223431487c2911b 0x24fc22f84a3133e 0xd043e1c03708d2 0x280c51e806c8683) (w 0xdc0c0815f05b6 0x16f42fb8d10911b 0x150429f863715c2 0x1c4c638895114e6)) (q (w 0x97c53d83c10e22 0x233c48e87f911ca 0x223449d893110de 0x6040af867b0df6) (w 0x1d3c49646fb806e 0x1b5439e858309e2 0x18c429a8a270e5e 0x35042dc473d8a06)))))))) (q (q (q (q (q (q (w 0x19ec31a8a3d0be6 0x1cf645f873c8b73 0x97c53d83c10971 0x20a43eb87fb106a) (w 0xda4adc837107a 0x203a4cfc34109ca 0x34e45508163130e 0x247c418813505b6)) (q (w 0x129c18e85090a1e 0x267c24984a30942 0x261e1a08437006e 0x12943288a091939) (w 0xd0401b8437130e 0x2a6c0a58a8e930f 0x12843e787dd063a 0x13ac24984a50946))) (q (q (w 0x261c314862b09ca 0x1f761a080370cf6 0x18c439680a514ad 0x6040af806d0e5e) (w 0x342c3ad406d806e 0x2a840af84ea8e5b 0x247c4188d3905b6 0x136c566472f806e)) (q (w 0x23243918a1101d6 0x2c00880151536 0x2582397c72f063a 0x18a430f8a691912) (w 0x128c25084a70e5e 0x195c01b899f0926 0xda397c3410fba 0xd0439787dd99be)))) (q (q (q (w 0x1cbe07e8bc28683 0x2e4c36ec25f0db9 0x5fc0c08337100e 0x131c5cb803702be) (w 0x261e5b38b70866f 0xd0401b8b83171a 0x28d612f8cca933f 0x239251ecb67090d)) (q (w 0x194462d4a69898e 0x2e345b384e9090e 0x267c01b83411706 0x267e22788068683) (w 0x2af60b1816d0fad 0x2e9a56ac7991461 0x1e9c5194ae182be 0x25c670833d0866))) (q (q (w 0x7040768d08867b 0x203c3f6825f078e 0x19ec0af817f0302 0x3b644d84ff006e) (w 0x1fea1e3c1010875 0x5b440a43998732 0x34143eb44338fe6 0x341252bca570ff2)) (q (w 0x290c418891f1a72 0x12842538b6702be 0x139427584930946 0xd046a380370fba) (w 0x11045f788549487 0x13a4243865116e2 0xd046a38037169a 0x173c4894b039486))))) (q (q (q (q (w 0xcf427780ed04de 0x6a420e8393121e 0x142c615890b035a 0x1ddc01b81810a12) (w 0x245c274817b10e6 0x246c40781350f86 0x11a458185090a1e 0x351c01b8a430882)) (q (w 0x351c1a0433d8682 0x9cc32a85ec8eef 0x113c16d897710e6 0x226c48f883101de) (w 0x142428788eb1236 0x24fc3ee877716ce 0x13ac0af817b02fe 0x1dde19e803709ca))) (q (q (w 0x13a45b88a8310a9 0xdc1a08d4716ce 0xcf467887770882 0xdc50683410eee) (w 0x195462c8cf08f87 0x34e43d6846290ab 0x244c4878855122e 0x110433d8ce31896)) (q (w 0x124c48d83190a12 0x13a41a084a5123e 0xcf418d848302fe 0xcf63e180370eee) (w 0xd060ca81091a41 0xdc232862b1961 0x120e12f813688c7 0x24a44908a5d0782)))) (q (q (q (w 0x1dde46d87ef1246 0x24dc3088d430cbd 0x1ba405288e48f5b 0x287453987ad0a6a) (w 0x19ec179870f0e26 0x1f0e26d89328dd3 0x21561e082db026d 0x1ba4471893d125e)) (q (w 0x5ec4ad815f04be 0x1ba601b817f0302 0x1ba4439ca570fed 0x3ac0a787770f86) (w 0x33543538b4f12b6 0xc44185867f0caa 0x5ec0af87dd062a 0x5fc49f84930302))) (q (q (w 0xdc23284e508c6 0x17cc550414f867a 0x20cc55c892905b6 0x10e2353c41d15ea) (w 0x11941ad86e982a2 0xce40ca4777806e 0x57421c812f14fa 0xdc232830b1336)) (q (w 0x27fa0cac1511662 0x1eb42628535014a 0x29cc3878a1d14ae 0x29633d82f30e26) (w 0x2944458abb140d 0x18a4353819515be 0x53c3bb8bb70d02 0x5ec0af87dd062a)))))) (q (q (q (q (q (w 0x139423184930302 0x29619e803708ca 0x195c0a8414f977e 0x274419c8438832b) (w 0x1194185812d029a 0x195c3c78491006e 0x195c09789ea88c7 0x26419c86e8898b)) (q (w 0x604262815d0d3a 0x53c0ca84fb0cae 0xcf401b8465014a 0x57612f8c208133) (w 0x65427d84630131 0x26619e80a5029e 0x13aa052c19b1551 0xcf401b84650132))) (q (q (w 0x53e32a8c5a8133 0x257a0a8c09902a2 0x131c01d88930366 0x4bc0a68023170a) (w 0x544248867b025a 0x2edc299835b06d2 0x23d40bf893f062a 0xdc04c814f067a)) (q (w 0x234c42a88f682a3 0x2e5c19b895b04be 0x6045c9817f02f6 0x23d40a88b91006e) (w 0x1c520a8c4930132 0x10940dc80db0d92 0x236c07782db15c2 0x22a444988e51052)))) (q (q (q (w 0x644263801911ae 0x4bc5658023170a 0x6045c9817b023a 0xdc0bf893f0926) (w 0x2ab45b2814f0922 0x660a88099029e 0x316a06dca6911ed 0x20a200cc0990032)) (q (w 0x121a0a8c82b098e 0x32ec00c8099029e 0x53e68f870e8033 0x58c5db8ba7172e) (w 0x26ac275893f06ca 0x36c00c833d062a 0x129c0a884931722 0x129c52c8099006e))) (q (q (w 0x6401b84e9006e 0x16442a08c1c832b 0x30cc5cb8b410b1e 0x254433086390b02) (w 0x17fc3878711143a 0x280c5d385070bfa 0x2d9449f844102c6 0xd3433d89ab09d6)) (q (w 0x124c00c88f5067a 0x26401b84a702a2 0x36c01b84a714b2 0xdc27481950132) (w 0x131c47041958032 0x2a7c275433791e6 0xb6c57487bf12a2 0xdc24984a702a2))))) (q (q (q (q (w 0x26447a85f30032 0xdc0ca833709d2 0x2e2404c80db0032 0x6619e80370032) (w 0x2eda04cc33d16a6 0xdc252831506fa 0x9320cac33d0032 0x20ca126c0190caa)) (q (w 0xb6c308882b0dba 0x1f5c01b817b02be 0xdc0c0817b05b6 0x24dc12f8c7e8673) (w 0xd963fc835b9252 0x24ec1b4c0ef09b5 0x1d7419e437d907a 0x34a427c44258032))) (q (q (w 0x17cc6998d4312a2 0xce41778aa10e22 0x23da19cc15f0cf6 0x57c52b833906b6) (w 0xdc0bf818102f6 0xb6c0a78ae08673 0x24f441d892f126a 0x18b45df81950672)) (q (w 0x124c252893f084a 0xdc0bf817b0132 0x1af4272414f849a 0xdc00c833d029e) (w 0x5fc0af8364829f 0x620cac0370302 0x13ac212809919e2 0x224a00cc14f006e)))) (q (q (q (w 0x202204cc895098e 0x620a7c807098e 0xabc536424d99b2 0x2f7219cc1af0352) (w 0x328421b8b670a9e 0x5fc26f84a50672 0x6e40df433d806e 0x236c46981bf98c6)) (q (w 0xf0433088a91096 0x1c3c12f8c6f143a 0xbbc5cb85f90bf6 0xd34660854f1542) (w 0x26419b8b6705b6 0x2e340a88b9301b6 0xce46508533067a 0x6040bd815f0cf6))) (w 0x5fc49f84df0926 0x19ec037094a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,16644702303),(15,11677712430),(17,1753174),(19,130868802688602808906743815),(27,1835103),(30,9076883581533171556518),(31,132502963167313),(32,247607957162471252242194317318),(33,42041906585667374903288646729167675586),(35,4381495706021261492624337325392006),(36,137454725906571),(43,2535581006945450578930107907694606),(44,774704908217745549),(47,96768768655499),(50,172634802446396),(51,9335137998015349260457),(54,500937519698341847111850181835391125676092),(57,72845492303143909704466573),(59,139104933011682),(76,117661569376310),(81,1414199006162493482),(82,9224430489429634793606),(84,114910240563337),(86,2072733),(90,62870046285209169762017416),(91,8356979229929166895294285649412144),(94,9335178534809304211644),(95,1139543212648169648),(99,9187505493132288139458),(101,16980533463),(102,66498742218954119836795020),(103,121508115734677),(104,132506252443793),(106,76473745677189818688970968),(107,9224480055968939597971),(108,117269494126181939113377821),(109,1135024767666978911),(110,126034796609695310135140377),(111,2454451367624186462040841685164049),(113,9003002018649833971865),(114,8855446083207043350670),(115,123708816728209),(116,927821796849270862),(118,4645070452503057890960273020993614),(124,4381532847245344948419111842562184),(127,134705208270977),(130,1085495065357689003),(132,873791246241448070),(133,8892357587952331268290),(136,4243179011906837151766),(141,135255433961646),(149,14765236363),(153,1693419988130340967),(154,134156727894231),(155,37783101309053563100954672),(157,8634085096041432768608),(158,1925274),(159,121508719665298),(164,8301994203254759858316),(167,963883580156272664),(168,963883580424708124),(169,707149264204210315),(174,36574175471426184683978769),(193,4722848419710847303727),(202,623996742056120837371878694999),(203,873792345753075846),(204,74357904082372091945500806),(205,124804368777350),(206,616567590700032066023480500418),(207,14905419600110310195234),(208,10537279627),(209,873797843311214726),(216,107214464712872),(219,9076838540035648512135),(223,766332337029302367914666051630695335353464036816274530321),(225,10847144907794660253702),(226,792729753027199111),(228,9076838540037124898950),(229,126455112851590),(233,1053938531213361290),(250,10994736874783114616842),(254,1080992019110289576),(255,1630427866926506031),(256,1053937981860438154),(257,128654404575370),(258,128654538793098),(259,616566985757479877998930313376),(260,9529729047),(262,8892357587952935248066),(264,8892326058356624605360),(266,1139547611231649980),(271,544755278406032920444406988938),(277,51680335159311),(285,127008023109807),(294,16309157983),(296,4612231017761222754364),(304,2271877479334687806636249575604240),(306,75264044999732556740444320),(316,1035951066040360999),(319,16174932113),(320,1126035163082145938),(321,8412728728487013326993),(322,75264524628598618993475744),(327,873790147669377158),(329,137454725906606),(330,1139543212648267893),(335,75264044999732556069077149),(336,1085495068646301872),(345,18777373921608059924081185396179214370),(346,9187586566722344992934),(359,5111783788617615348096607863570604),(360,626472924550663518751311913154),(363,15089999657227509891106),(364,96218006134929),(369,175930249977903),(370,16913268865),(373,921139219441970303187357696050),(378,1035924132972388494),(388,14794739153262386675778),(400,68917073721255315042222240),(403,9187564032778806075537),(405,8892357580805304238225),(406,6937391252185562137352696987500616),(407,1108012517093613607),(408,1414189110893363247),(409,1121523315976560841),(411,1089988771393192031),(412,136905708314776),(413,9150666051479267893455),(414,75264709159087550909128799),(416,5030646720749015262794151195918470),(417,1035945575865450695),(418,73450914556265487358607560),(419,14027432090),(420,8486466158589753491650),(421,136905708314840),(435,563012082136899616),(436,4243179026750244102169),(440,1486230763086635018),(441,1139548160517415093),(442,747790141226605691700464975919),(446,623994925567860993198043619353),(449,307042076882487431396084695084),(454,42041906565857311480522130150971908241),(455,16980533479),(459,128108541042831),(460,702645114417455128),(461,931043344366755122988932988980),(463,8412728729038313152706),(468,114363102445713),(476,76473745663674070997852354),(481,96768767647783),(483,135254427492499),(485,75264044977214008176410719),(486,626471413319575002573314826434),(489,9150670557278186627245),(490,8412670175645416308881),(493,8892357580805304344770),(498,75264044999737504878313617),(507,13429788193594314154028),(508,4612231017209721708592),(510,1522263958689046546),(511,1522279351851835410),(516,6774933939408913381472115136004175),(522,1135041812513923252),(523,118208238567559),(525,1085494517279621265),(528,490066093753129244513101901416082075967560),(532,4464634546622781120567),(534,5132063721132041249219137427275970),(537,1080947483117223969),(538,75264044999739153810210976),(539,135254427492547),(542,5111783787106199801156788100366530),(543,118208238592135),(555,12987052816778052313120),(560,9187505488733838868674),(566,133605092892873),(567,4612203984615029080086),(575,76473708761182573084483798),(577,37783101309053563100954641),(581,10884029392041627942946),(586,123315045737123898500644930),(587,122408351372412926619615298),(591,307039356319737415769300418588),(599,1026942224498704541),(601,76473524289237686672859340),(602,72846193360509894789431449),(603,9335079445721964413122),(604,11843372707404541722672),(607,9335079443521531822237),(609,100949106403997718168330257),(613,175928370495513),(614,37783396502000237560561704),(621,4243179009156313194518),(632,194620672491619),(633,194621209362531),(634,194621209395299),(637,16577749207),(638,16242262243),(656,15637995687),(657,72846488503903778604712080),(658,16979828890),(663,720662262310903943),(668,123708548259985),(670,9187527986388124172342),(673,13282160193960348811304),(674,297137347494716228791800496162),(675,2434173912501107104704029318897711),(678,96768768688143),(680,1540282755446235158),(685,108202661326189092844003375),(686,1117020816129196200),(687,1117024664621220008),(689,4103505916690493054526937070523963172245274690),(690,1121528813870096557),(699,1139543212648317098),(700,129758144544938),(702,129758144512170),(708,1080977169931051089),(710,1035945575999725773),(713,1026919682631098536),(714,132506923581645),(715,1914089222441812010),(716,38689426680315922522431502),(719,626473225859272253133644562464),(721,9335174031210683146397),(725,626471413208890032881357258924),(726,1135037413930541228),(727,9298285045013624406237),(732,511845829245820097466151720729152194412639),(733,9150670557827942449320),(736,76473782561672965943689425),(748,4722888963654916227154),(750,74357498236005666092597415),(753,9335169524304802873450),(754,137455464128626),(759,83572548182049),(762,1089970077414260850),(768,13724918087124272185396),(769,13724936101522781667380),(770,13577312604388260962351),(773,9187586567820849619097),(774,9298280544713001541833),(776,1135039057962598461),(780,75567014414489848808702132),(781,123159664664662),(782,8929151952371149709393),(783,9298285049412409254083),(793,1693423836756484184),(798,2089320948200596116642836349575182),(800,626473226929692370600772370637),(813,76473745596118426715701408),(817,9187586566722344911032),(818,135255501365443),(819,810742502202146832),(821,11806618847888404111392),(830,28455207006),(843,1049465171377447046),(844,9335160519312289751241),(845,14499438098204019736582),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(852,1990810),(853,4612194984014521827345),(854,3547451),(855,599232498668646704084037140502),(856,14499591230488700059682),(857,76473450479740094625972418),(859,1085495067505270953),(860,544997683627417632),(861,3186967),(862,119310971953353),(863,4722884448507866308634),(864,85771571437601),(865,3186971),(867,108202698242195238399959087),(869,3318049),(870,2028434101983653380217992707850250),(871,14794739135668052885538),(872,14499591248083033849922),(873,28992077918),(874,3187043),(875,87971467567251),(876,3186983),(877,68917073725751215135105169),(879,3186987),(880,1693419987324903511),(881,42041906568330773486056716407083245762),(882,1121528814205796553),(883,13577366650333239574576),(885,20335034462),(886,138554572284028),(887,3547439),(888,132505044328646),(889,3318099),(890,13577366650333306880080),(892,3416435),(893,343044839871536187956643510903713529307161),(894,13577380161132188991535),(895,3547447),(896,13208332681419566997542),(897,14765269143),(898,13577312604388730871887),(899,133605831139474),(900,126456924520550),(901,80273610948675),(907,3547457),(908,14942313105852063088706),(909,9187564043226314031272),(910,1035908187906162790),(911,1089951383434608754),(912,1080944184179867760),(913,702641815480746012),(914,15052993570294320398402),(915,1085497268072218825),(917,66498742417136145625399430),(918,1031442522906378374),(919,118209245290641),(921,3383631),(924,3481935),(925,3514703),(926,18581704767539140737600201831164309459205126149858447396929568),(928,1116972981198831736),(930,3383639),(931,3449175),(933,3514711),(935,111838108835827811588161620),(936,1053922586415644778),(938,15089945614031377539106),(939,9187564043226314375342),(940,9335178534810377748661),(941,125903880405126),(943,15705358563),(946,2048093),(948,3449191),(949,1630361895557480459),(953,9076843046387410387112),(956,127008023109774),(958,3481963),(960,11142297321521979711530),(961,1139543212648243401),(963,136355079839911),(965,132502896590993),(966,343045836833112709596349828557832050114640),(968,16712130787),(969,127008090284239),(971,16242229475),(972,113812540940383),(973,2048027),(979,8634112150628035838086),(983,1925340),(984,74962477695182193261486278),(985,4624926718783162843926515575586956),(986,21475860528),(987,122408203798455938494070850),(989,68725785378858),(990,13208805619304965660770),(992,810742502202245148),(994,576512433376804890),(995,508960090381549647),(996,3383667),(997,4612231017210527318076),(998,28186771550),(999,623996742093032377856596476104),(1000,28723642462),(1001,16309297365),(1005,1121523315305160857),(1011,927827291655487521),(1022,684627416971264024),(1039,1026919683100868776),(1040,96218006077575),(1055,4722789847626051567654),(1056,38690090848694061817856032),(1057,96218006102151),(1058,170432020275238),(1059,175930450640925),(1060,2454431560583041301546289728946210),(1062,10738671763),(1063,9298244509318241558704),(1064,37783101309053560886108186),(1068,9298244509318174744777),(1070,576512432504307729),(1072,4612194984015461744688),(1074,10738581531),(1076,596757225045801650684908077250),(1078,8412526042313250930856),(1080,1135006073687965820),(1081,623996742129574537946294648848),(1085,9076838540035513958471),(1086,1135037413930442924),(1087,9298244509318241452204),(1089,873797845257437327),(1090,74357461319992925412966534),(1091,128655277023401),(1094,343044839749772392090789870836646442369053),(1100,10268844167),(1111,9335174030110903369933),(1140,1026919682966642856),(1142,8486466127797655748697),(1146,1117010369157464159),(1183,121506236194840),(1184,1802397),(1185,1026942225639678146),(1186,13893181582),(1187,3383655),(1188,1261661),(1189,9150621011627119288416),(1190,576512433376854048),(1191,9150666047626010296409),(1192,3449209),(1193,3088705),(1194,1441214009541132305),(1195,1094503917638443206),(1196,3383599),(1197,5111761502068839138025948377243676),(1198,27717009502),(1200,74357424381469331476250818),(1201,576527280542302296),(1202,84122774093878),(1203,4722803383716452892704),(1204,38690090808164963303604262),(1205,76170960495662986300932110),(1206,3481959),(1207,120960239394977),(1208,1117021358501781547),(1209,137454793089219),(1210,614092617278932528298211213510),(1212,13892845707),(1213,123705327009934),(1214,175929444130848),(1215,13892698183),(1216,131951865233469),(1217,113811198836883),(1218,113810192146567),(1219,1094500068877729986),(1220,1108019114164265114),(1221,16779018387),(1222,1360145914559586318),(1223,226507985649696),(1224,123706803404945),(1225,9298244509318241714380),(1226,76473782561672416254984396),(1227,1080992560945946667),(1228,132506722082992),(1230,72846340947976033335263408),(1231,7600743172038122463310),(1232,1139543212648366256),(1233,1035929630933377194),(1234,1139543212648366288),(1235,9335178538109584171186),(1236,720662262109593742),(1238,4612231017210124402720),(1239,1085491219751624864),(1240,16779108567),(1241,123709487784078),(1242,118208238665881),(1243,9261387053816065310918),(1244,113811198836890),(1245,963850593868234838),(1246,8855364976073895190575),(1247,1013428123927216264),(1248,9297816617319285096494),(1249,309520072913306434920503500829),(1250,3514721),(1251,8855473044873370263623),(1252,133606502392039),(1253,1085491219751575712),(1254,58491062446391488167112047417361137696),(1255,3449143),(1256,7158124910807975280774),(1257,3416379),(1258,1139547611231699122),(1259,1134987379708313724),(1260,1008886590141939808),(1261,2028448957264014187371642338213922),(1262,8412728729037776216258),(1263,76472970819351584162988192),(1264,1139543211977146575),(1265,702645114417979425),(1266,16980385946),(1267,3481903),(1268,508932598966517774),(1269,1126029114626916490),(1270,9298275989428407902297),(1271,1441218404366417937),(1272,13893132463),(1273,1139543212648267957),(1274,10847144907794660253719),(1275,8412728724089973891266),(1276,64080595611984007657504902),(1277,287236849347309189185243791398),(1278,9298122867041077305433),(1280,3383607),(1282,118208238690451),(1284,139105000005852),(1285,16980590817),(1286,2072801),(1287,3088727),(1288,80273610948662),(1289,128654404575387),(1290,626472924476817994559859818664),(1291,1139536064882999490),(1292,38689795628729638756933664),(1293,316941969755201819257287737366),(1294,3416445),(1295,76473782579687914410311892),(1296,113810192179339),(1297,113811266068650),(1298,5111781311528574055189794104524888),(1299,14315123807345938333762),(1300,139105000005820),(1301,1139547611231617208),(1302,1589841041232887840),(1303,8412688188943541469279),(1304,135254360219798),(1305,113811198787734),(1306,5030607096388973569376172651053073),(1307,1135035757279698987),(1308,1026919682631073959),(1309,96217066496016),(1310,1126025266269323458),(1311,53332622573593),(1312,576527279736995928),(1314,10738647187),(1315,1085491220020134095),(1316,16712032487),(1317,1896072624640409638),(1318,9298172437973059895374),(1319,1139547611231748312),(1320,4722911480553876996184),(1321,136355549806721),(1322,16644833409),(1324,16912711741),(1325,76473745677192017913512105),(1326,126454307012669),(1327,133051376877629),(1328,932341339932147846),(1329,135255433961638),(1330,13208413754460270542886),(1331,1139547611231781052),(1333,76473782579687914745594029),(1335,1117018616703426774),(1336,132505715417264),(1337,3481969),(1338,138554573152482),(1339,648561780674912271),(1340,1080987070167130256),(1341,1441214009541074961),(1342,1053938531213467790),(1343,833262699832221838),(1344,614092919658015431038439276722),(1346,7600743167640612773912),(1347,8412728724089973784721),(1348,96768768532615),(1349,1441222252657115153),(1350,1085497268139139241),(1351,2023578),(1352,2023571),(1353,3449203),(1354,9297861643418745929760),(1355,86321998798998),(1356,833263249520951440),(1357,118761685803158),(1358,132505110683753),(1360,563013731270230048),(1361,12987016787981905813536),(1362,1053939081573400742),(1363,11745362059),(1365,8855328947281171587153),(1366,2048147),(1367,5030631862443092946351995080130648),(1368,1139536063473664154),(1369,576512433376870426),(1370,76473782525637019884339388),(1371,623996742093032377854448730280),(1374,85771570913305),(1375,38690090862199910280085526),(1376,1121528814205984944),(1377,128654740119690),(1378,170432020275222),(1379,226507985748000),(1380,113809789468811),(1382,118207634554904),(1383,10738606219),(1384,4722929496048676372502),(1385,72846193360509896266252482),(1386,1108003719726260319),(1387,9335178535360469491900),(1388,9150598488137598763160),(1389,10537345171),(1390,12322888959833724805134),(1391,131953073455153),(1392,175932665995293),(1393,1693419988130209817),(1394,4612194984016132948048),(1395,4612231017210594385975),(1396,14020088512500852293692),(1397,1085491218744606873),(1398,1117028512710705267),(1399,517282369375258677201055587897399556145186),(1400,66526762106912),(1401,1360145914492403726),(1403,1135041812513890484),(1404,136905774481494),(1405,135797740027990),(1406,1630362445917470767),(1407,465561775529117575319551556915063255744546),(1408,15053101674829869383732),(1410,14351864145614343323654),(1411,1035945575932084358),(1412,117657945956491),(1413,13208332681418425950255),(1414,114363102257297),(1415,123708951093393),(1416,1112502365711941710),(1417,117661636952203),(1419,936862532081139847),(1420,1067478468093370536),(1421,139103523373250),(1422,13651153631026661179442),(1423,10335928343),(1424,123155705282656),(1425,1108004270018715783),(1426,1035924132972314758),(1427,8634085101539662078048),(1428,15680196381248863199246),(1429,1121523315976634537),(1430,1666395090623021111),(1431,108211921663782136115421254),(1433,13892821137),(1434,1414193508939915290),(1435,131951059410991),(1436,3416427),(1437,73148276912643758413807648),(1438,1008923974476701785),(1439,1117015863091470423),(1440,13872496541113814605912),(1441,170435509936150),(1442,14020088508102268911676),(1443,9187573055923462799573),(1444,9224398981278901854402),(1445,137454054678689),(1448,13960339631),(1450,74962293209726508034818248),(1451,9039931536143424225474),(1452,8412728726839155589314),(1453,139104530301141),(1454,123709823778973),(1455,9187505493132019597506),(1456,139104597278908),(1457,2023644),(1458,16309379303),(1459,1026944424931295426),(1460,13872528070710125060121),(1461,75264524651118266733535426),(1463,1094493471136932041),(1464,1990876),(1465,616568497505117774933978185928),(1466,129204361674891),(1467,74961702814824861019668632),(1468,5030631860934444735308793803636880),(1469,13893157039),(1470,132506252337350),(1471,173180799344662),(1472,1802267),(1473,125908444364895),(1475,123709823721632),(1477,1139548160517677269),(1478,117661570195551),(1479,68917073748280211475595359),(1480,1053959974374162527),(1481,963883579619401744),(1482,138005421269208),(1483,1080981572138434655),(1484,13960339595),(1485,13960339601),(1486,137454054252698),(1487,1121531563521802409),(1488,563016481593081944),(1489,4722803383716721393696),(1490,100949475365900790123339790),(1491,175930249314333),(1492,8855450584058294812829),(1493,13356005721448725102666),(1494,1121528813870252208),(1495,1121530463808970936),(1496,8412728726838417309849),(1497,106663836344454),(1498,113650834045464184061886496),(1499,76171219020335037466517712),(1500,139105000005857),(1501,1139544862452711644),(1502,1117015867252736089),(1503,2015467),(1504,139103993348301),(1505,96217536315537),(1506,13577312604388663763017),(1507,10738704526),(1508,2535600817311215543840439949131810),(1509,123709823844505),(1510,15101173914),(1511,8892357580805170053314),(1512,27918336094),(1513,38690238350587407785787421),(1514,15200693646216236204092),(1515,792729753094463643),(1516,75264709168105747360973009),(1517,10335993889),(1518,74357535124984718876590274),(1519,576512432705716250),(1520,8929233021562488823895),(1521,10335928353),(1522,576512433041326102),(1523,4722789869067065245721),(1524,9298167937122211668057),(1525,2048139),(1526,436900847076179993),(1527,13960339591),(1528,9187573052624927908041),(1529,16510771435),(1530,123709554950301),(1531,1121520017039089872),(1532,9150666047630171045977),(1533,13208413754460270772294),(1534,1126029664986718347),(1535,609136625549358436973670891714),(1536,1121530463808970968),(1537,1139547611231781084),(1538,76473745632148872733720770),(1539,797232803033186448),(1540,1630361895557636173),(1541,7302553858654636807934968194465862),(1542,75264118786712700003614914),(1543,86322065752118),(1544,175930249977897),(1545,16779059413),(1546,175930249445408),(1547,72543814259588907627249807),(1549,1139544312227045589),(1551,100949475365906288218857486),(1553,68725785362464),(1554,16778928333),(1555,873792346357121158),(1556,1121528814205984976),(1557,1044962122311327951),(1558,135803042070695),(1559,1053937981860438159),(1560,788210208736026657),(1561,8892393607397393498144),(1562,72846193360509895997669536),(1563,810743601982406702),(1564,623997044324487282064988283088),(1565,14315123789751940145186),(1566,8412728729037172129949),(1567,175930451402784),(1568,1108012516355784839),(1569,9187573055923462873301),(1570,76472970819351584230146242),(1571,175930450812960),(1572,14905419600110645796898),(1573,1135039063265132748),(1574,12618009843415447429145),(1575,1008905284121591904),(1576,13318846477486608433158),(1577,2271889873848535090615370251567138),(1579,13893156879),(1580,16779206887),(1582,511805950012342414503751356693258778845218),(1583,10738581527),(1584,10737606671),(1586,1108013067185733731),(1587,563016481660141600),(1588,609136625549358438623475253442),(1589,1085463729074946190),(1590,5050929130654898388132754884198594),(1592,4722875446807511826464),(1593,8486466158036507517062),(1594,5756041752418271895585),(1595,1990887),(1596,76473782579687914410311897),(1597,132505043869835),(1598,10268860558),(1600,113812742463627),(1601,9187505488733100589209),(1602,132506990485703),(1603,132506990485680),(1604,76171477315286115515400404),(1605,2072796),(1606,12322848430735546228806),(1607,67963555842068352477073370509482319890),(1608,846853145309238579751365017670),(1609,2072669),(1610,563016481593032736),(1611,2015475),(1612,896312544523829383),(1613,16779256039),(1615,8265069165717538734161),(1616,623997044508990752148858577112),(1617,616566986015765833424005963970),(1618,13577366650333038239821),(1619,16779206871),(1620,1925213),(1621,623997044361412295409798979800),(1622,454634856505791655805331191643960242651202),(1623,1711438235534524524),(1625,72846193360509896198996128),(1626,15772426445),(1627,1108004270019059913),(1628,626470506330048875623198916802),(1630,4722803383716721328160),(1631,16712032471),(1632,76171514222288910778302665),(1633,139104396075234),(1634,1139544862318485724),(1635,16980558059),(1636,1121528814205788361),(1638,123705595478158),(1639,16779256051),(1640,8892393620597372199057),(1641,16779157709),(1643,9335178535360469106861),(1644,2040051),(1647,139103322177744),(1648,114363102445743),(1649,16175112400),(1650,1085486820698218641),(1651,932341891634348177),(1653,136903627710648),(1654,9298280541963685331113),(1657,13893132430),(1658,128104850071694),(1659,1085497266528559277),(1660,16443597013),(1661,13577871061738244931632),(1664,96218677100583),(1665,1950085030084952078),(1666,563013731270000669),(1667,91819959500935),(1669,14429716627),(1670,10334953487),(1671,13208386729564038815782),(1673,9298086833846011830353),(1674,9076834030390720249990),(1675,1067481766359851174),(1677,16175112368),(1678,9298194954321929101383),(1680,74962477695182193261084838),(1681,9298276032309361516649),(1682,96218006134923),(1683,1126006571618656399),(1684,9150675058121249792105),(1685,9150639029324163661929),(1686,4624869764775942602002249773301894),(1687,1116991675178483832),(1688,1035945575932084363),(1691,68917073748281861346967709),(1692,1135043461781430389),(1693,76171477310752275358351477),(1694,124806650757288),(1697,9298249016208954138736),(1699,13960339651),(1703,623997044509004268445566959796),(1704,1053941280395296874),(1706,927840490828922958),(1707,1035941169227751463),(1708,1139547611231748280),(1711,4464548966684519170080),(1712,8633868956249298886791),(1714,1035926881885814886),(1715,1117019159478525991),(1716,1085495067438088337),(1717,233104854622302),(1718,16779018379),(1719,10738679943),(1720,1396146123604934675),(1722,13960339471),(1724,11142887389280432676878),(1725,1441290434928001072),(1726,16644964481),(1729,1711436585126035516),(1733,96218006110353),(1734,932341891634380939),(1737,4612194984015730294826),(1739,27649876016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2393486 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c58881bf11b5 0x8a0dfc25f1152 0x1b945cb81bf098e 0x1c3c50e86610b02) (w 0x2a8417785f90bf6 0xcdc5b382db069a 0x5445c980db0132 0x18943118b83171a)) (q (w 0x124c49f84a5067a 0x57c00c862f0cf6 0xdc0c0817f02f6 0xda401141bf849a) (w 0xd6e19b833d8132 0x6fc5fb8151029e 0xdc0bf817b0032 0x351c21e41bf849a))) (q (q (w 0x153c2ac81fc86cb 0x9346508d4716ce 0xce45df836509be 0x129425184a102fe) (w 0x7f600c81bf006e 0x10f21b2c0ef0d5d 0xd944b5436999c6 0x57c0c08adf00ea)) (q (w 0x9341d58023006e 0x188c312817f127e 0x12840fe8d4706d2 0x640df84a50946) (w 0x9360df8b51006e 0x1e441268b5113d5 0x7f433f86251626 0x6fc01b817f0032)))) (q (q (q (w 0x14ac0ea8cec83fb 0x6fa126c71b0a92 0x2e3a0dfc1fd12de 0x11dc23384e91706) (w 0xdc00c81bf09d6 0x13a419c8b6683fb 0x6fc275847b08ee 0x7f46a38019006e)) (q (w 0xda66a3834886cb 0x119c0fe83650c46 0x640df84eb08ee 0x78c0544019806e) (w 0x3f44d989bf022a 0x6401b84dd09c2 0x641d8815c837f 0xdc26e843882bb))) (q (q (w 0x12e453d41e38032 0x7f600c83b104be 0x2544422832f0c71 0x19ec38687111402) (w 0xdc2348bca865f 0x185c157864886cb 0x10966008b2b0a92 0x7f4497815d1241)) (q (w 0x19ec12f8c711a46 0x5760b680190762 0x12cc3268a0913ed 0xdc00c83dd07a2) (w 0x118e3cc8a9a887b 0x37e00c83b101bd 0x1c24508801709de 0x233443b88c11192))))) (q (q (q (q (w 0x2c008801513e2 0x12e600c803707be 0x1b9c3ca871712a9 0x131612f80190762) (w 0x138c27cc7030875 0x138e01b801909c2 0x1954236861f1479 0x32ca2acc019006e)) (q (w 0x6401b83e916ce 0x17e60b38d048b23 0x129c54388370fe6 0x6401b84930942) (w 0x18b627380368c3f 0xb0c30881290289 0x2a1c1c48433135a 0x1104234845f16b2))) (q (q (w 0x24cc6a1861f0c5a 0x6401b8591126a 0x18b60b68c66828b 0x2b342f983ef002e) (w 0x28c446488c50882 0x4400a8437119a 0xdc2ac81450016 0x20c20a2c4e30032)) (q (w 0xdc24984a70bf2 0x1104316880e8bf3 0x1fb42fc84e706ca 0x244c09a83ef1a72) (w 0x514284850f1236 0x51600c803709c6 0x20f440d80eb09b5 0x2d640bd817f0876)))) (q (q (q (w 0x15641f185911276 0x234448f88a7126e 0x51600c8037028a 0x136e00c8b4b006d) (w 0x1c8a271c1450cfe 0x17cc24984ef1386 0x121c3848a110252 0x23344608a8f1192)) (q (w 0x1a7633f800b0022 0x24d46a1861f090d 0x138c685869d0b22 0x51431586290cfe) (w 0x24dc609810a89c7 0x6401b84e311a2 0x121a271c1450cfe 0x34e41f787ed0bf2))) (q (q (w 0x18a4271891f1226 0x6401b81450cfe 0x17cc13e8abe828b 0x2324508844101d6) (w 0x4421b88cd1462 0x2d9a271c67b0016 0x6401b84dd196e 0x1fd4355892c8b23)) (q (w 0x160c24d873c8bf3 0x1b4574853f0b1e 0xb6c0af85b9111a 0x6040bf817b12b6) (w 0x1fda036c5b1006e 0x1b424dc92f098a 0x57c00c83b10bf2 0x1c3c50e870d0f92)))))) (q (q (q (q (q (w 0x1c4c539871112a2 0x5fc0bd895b15c2 0x10742d880370302 0x7f440b406d828a) (w 0x32ba2c7c7f5125a 0x17cc31b87ab143a 0x20622dcc5830cf6 0x16e62dc87f703fa)) (q (w 0x204c3f885f30c59 0x2a1c2c785b9125e 0xd94273844108be 0xdc68584e30b22) (w 0x97c1fc44e38032 0x156403684e287f3 0x23442c844e3828a 0x9dc16a80dc8c5b))) (q (q (w 0x161c2c287250d4a 0x29cc2a086310b7a 0x1154387871318e2 0x1bec53d845d04be) (w 0x60441e881b0ff2 0x19ec0af817b02fe 0x16c400c83b1006e 0x2474467886f1262)) (q (w 0x57206ec8a71276 0x2a1c3fc8a7b065e 0x139c40d844108be 0x234400c803706ca) (w 0x24ec453862d127a 0x138c49e80dd09fa 0x21ca06ec1450ab2 0x3f449f815d157a)))) (q (q (q (w 0x2d9c543835703c6 0xdc24984a1094e 0x1a740aec4870032 0x19fc0a2806d1a16) (w 0x1b606e862b0c52 0x18a433f815d0289 0x1b446880dd0c56 0x2b3c21f872c80db)) (q (w 0xc641fa80370302 0x5142d8806d062a 0x1b601b8a0d0032 0xf5c26e846316cd) (w 0x28ba06ec019006e 0x2d6421d84890296 0x6401b83d115aa 0x1b406e8b6301ba))) (q (q (w 0x56c08187a681bb 0x37c440809702b2 0x30ac48584ef01da 0x244c3f681350bea) (w 0x142c48d889b121e 0x14240d4850f035a 0xf741ef80dd035e 0x6401b806d0726)) (q (w 0x11b4306406d883a 0xd2c00c84a516ce 0x189401b8467086e 0x139c31284f881bb) (w 0x1b401b846701ba 0x37e16d848280db 0x42c5438b971726 0x5445c88b8301b6))))) (q (q (q (q (w 0x124c03683b1171a 0x129c25084a50032 0xc720a2c03701db 0x1c8a0aec913118a) (w 0x2344460801701be 0xec40058011002a 0xf7c25384a50926 0x5141ee83d702ba)) (q (w 0x641c280370942 0x247c06f883083c7 0x277406fc90f0fda 0x129424983b103c6) (w 0xf5c0ae83df094e 0xdc250814507ba 0x8a0a2c019070a 0x26432a833715ce))) (q (q (w 0x23d40a2848700da 0x322c06d415d80da 0x5760a2806d02ba 0x24ca0f1ca810bd5) (w 0xf74450865515ce 0x29342438019006e 0x1b447889350726 0xdc0ae83dd028a)) (q (w 0x17c421442d58032 0x194421e89951266 0x24d446288a105aa 0xf440a2806d11e2) (w 0x6401b815d07ba 0x1f5420f83f885ab 0x17cc5b486371002 0x254403680230cf6)))) (q (q (q (w 0x5fc0af866b0e22 0x640ae83df05aa 0x163c24d803702f6 0xb5400c815d07be) (w 0xdc0bf815f0caa 0x654227832e86cb 0x24f4453881b1276 0x5ec0bf866b06ca)) (q (w 0x5741ef83dd02be 0x19fc16a8019006e 0x1b4011865509fa 0xf7c573858e832b) (w 0xb5400c803702ba 0x3582197c06d0046 0x1cac690877304e2 0x6a40d6850b0f1a))) (q (q (w 0xf741e883b11762 0x640ae83d707be 0x110432a84fd0cfe 0x51401b84e708e6) (w 0x12e2138c195109a 0x2c18089f10392 0x13f433f82d502ba 0x9c419743658caa)) (q (w 0x16e2138c3650caa 0x227c451832f9762 0xf7c1e882711136 0x195416a801902ba) (w 0xdc0ca84e70882 0x24e2138c365028a 0x9c448d892f065e 0x640ae83df07a2))))))) (q (q (q (q (q (q (w 0x139c220865505aa 0xd940a28037032a 0xe9419f828e84e3 0x24a429987b10a56) (w 0x28043d48b410c72 0x2ec440d80ef158a 0x247c49e88a71276 0x139c220836504e2)) (q (w 0x195427e8023032a 0x514036867b0cfe 0xdc0ae83dd07a2 0x13120aec2d50032) (w 0x6563ea87fb02ce 0x322c0ae8145090d 0xf945c94145828a 0x4440bd816d09ce))) (q (q (w 0x3bc19e82cb1052 0x53c06d833716ce 0x8c2638b8d0132 0x1954306833900da) (w 0x19fc00c8037028a 0x27743cc81568133 0x6401b84e1090a 0x24cc077811082bb)) (q (w 0x57c45088150c22 0x204a088c03702f6 0x3bc2374195832a 0x57c0368023032a) (w 0x1f7a0cac03702f6 0x17e40ca889f0d56 0x6560af80190762 0x654453837d1035)))) (q (q (q (w 0x1b4011817b0222 0xf7c1ee86550223 0x65600c80370132 0x231440281fd002d) (w 0x4400a88d11182 0x5740ca83cb0016 0xce404c83dd07be 0xdc0a280190cfe)) (q (w 0xdc1f489868133 0x1b45c18b8d0032 0x2e4c3e98a86832b 0xdc0ca8b9703fa) (w 0x2e0c5c88b8d0032 0x4a45ce419580da 0xcdc19e882903fb 0xdc0a780db032a))) (q (q (w 0x2640368023098e 0xc0c00a828080db 0x6564ee83ca829f 0x188419c84db029e) (w 0x9c601b81450032 0xdc1ef83dd0221 0x26403682710032 0x244c46281948223)) (q (w 0x6401b83dd028a 0x142c157864a832b 0x9c60d781a90a1e 0x230456f82cb026d) (w 0x9c44fb89f111a2 0xec424984dd0942 0xdc1ef83dd028a 0x1b408881950032))))) (q (q (q (q (w 0x572036c099090e 0xdc26e8145172a 0x283403640998032 0x3b4273406d806e) (w 0x1b40bf814508f6 0x47442840ed806e 0x230424888770e46 0x4400a89f111a2)) (q (w 0x129c25284930016 0x139c0768099032a 0x1b40bf814508f6 0x37c5174099806e) (w 0x3b41ef81950132 0x139c24984a5094e 0x514036817f08f6 0x1b600c83b1006e))) (q (q (w 0x2af401189571469 0xd841ab8b971726 0x2d9c0858a8708da 0x128449f806d0032) (w 0x2e3204cc037094e 0x37e18180150e0e 0x142428781351705 0x187a04cc0df0132)) (q (w 0x42c49a89371a86 0x37e00c80370942 0x195c2c884fb0ae9 0xd6c0a840ed80da) (w 0x29cc67d80ec8223 0x19ac439871304be 0x19ec54380df157a 0x24fc24980190762)))) (q (q (q (w 0x37e01b84a1094e 0x34e441881631529 0x58c68240ed923e 0x234446487230be6) (w 0x2c0088015119a 0x26408880ed01be 0xdc49f84a70926 0x190c2f88d048133)) (q (w 0x16ba06fc01906c2 0x2e4c0b080df0f22 0x5445b3810b150e 0x3745c68b8301b6) (w 0x26432b84a1094e 0xdc24984dd127e 0x1b204cc06d0032 0x26604c80db8f5e))) (q (q (w 0x28f206ec9f113d5 0x195c62583030a12 0xf5c1ee83d100da 0x26600c80370132) (w 0x10e406780330345 0x25ec0ab805d037e 0x3f454d817f109a 0x26406d803708d2)) (q (w 0x36e32b8bea80bb 0xa6406740df80da 0x3ec0ab81130232 0x2d9c1b180df01d2) (w 0x213465a8bb109ce 0x2640bf806d0032 0x131c5c18b8d006e 0x2d2202ec05d0046)))))) (q (q (q (q (q (w 0x195c62583030a12 0xdc02e83d107ba 0x282a00cc06d0032 0x64036805d8c9e) (w 0x2af41cc4019806e 0x1a2c3418936806f 0x26668b85cc80db 0x37e34186851269)) (q (w 0x3b646a81730fc9 0x204a088c1730fe1 0x5ec4e5413582e2 0x44447f4137987a) (w 0x202c0b687e88223 0x1bac11a41458bde 0xa9a0a8c019037a 0xd2c5b9415d8372))) (q (q (w 0x656593890082c3 0x23fa0dfc2491a35 0xb245634135826a 0xb56134841a851f) (w 0xb82197c59b190d 0x9541764337834e 0x1a24347893c867b 0x1fbc0de87de867f)) (q (w 0xd8e67a855e86b7 0x1bb20cac195120d 0x103c4b043658d12 0x248c0de88a086fb) (w 0xe963f388d48733 0xf2e41b816b1201 0x10aa1e8cd3d1429 0x6426c43d78032)))) (q (q (q (w 0x107e00c84d487f3 0x134a214c01909ad 0x64217442b8032 0x10c600c8430885f) (w 0xe721d0c0190741 0x641d1439d8032 0x10f600c8ba28747 0x2f9222ac0191741)) (q (w 0x645f3445d8032 0x11be00c895c88c7 0x1b4a241c01912c5 0x643e644858032) (w 0x12e600c8bd08937 0x19f2262c0190fa1 0x6464744c78032 0x135600c8bde89a7))) (q (q (w 0x323226bc0191921 0x6420444d98032 0x136e00c8cac8813 0xcb200fc019003d) (w 0x64611432d8032 0x138e00c896689c3 0x2b9227cc0190f75 0x642ec45598032)) (q (w 0x163e00c8bec8abf 0x32f22c8c019147d 0x643e545b98032 0x17be00c8ab28bb3) (w 0x357a2fcc01915e1 0x646b5460d8032 0x187e00c8d928c23 0x21820c1c0190305))))) (q (q (q (q (w 0x641b3462d8032 0x19ae00c894c86cf 0x166233dc019107d 0x6431e45998032) (w 0x8ae00c822a8c7b 0x154233ec0190f89 0x644e645518032 0x1a9e00c86b88d3b)) (q (w 0x2892355c0190d7d 0x6452846af8032 0x1afe00c8aae8d73 0x2f4a364c0191481) (w 0x6442e46d38032 0x1ba600c8a188dbb 0x167a375c0191081 0x169c6a740198032))) (q (q (w 0x167e5608baf0a92 0xd22376c6891275 0x337a1c5c38b1852 0x232462246fb88ee) (w 0x19443204703922e 0x1bec25b870316be 0x1bee37688c9122e 0x3012381c243003d)) (q (w 0x12dc3098b6317b2 0x42c23883e307d2 0x1bb437d88c9122e 0x179e18185e68ddb) (w 0x23da37dc74b085d 0x4e402c47098d12 0x17341c880af0436 0x2be34488a680b3)))) (q (q (q (w 0x24a209cc6891035 0x1424085421b8d12 0x1a2448f43918606 0x1c4634488d08e1f) (w 0x1fe2389cb5104dd 0x1cae34488e500f2 0x1bb2396c68911c9 0x1a2449846ed99b2)) (q (w 0x90c01881ca8e7b 0x1d765b384e48063 0x90a3b9cca30c95 0x10a21cbc241072e) (w 0xa6c1574777945a 0x1e3632889b08537 0x77427e85711581 0x15c634082af084a))) (q (q (w 0x13aa3c7c3e3115d 0x2c40ac47918422 0x24ec16d88388163 0x1e6612f87f48f2b) (w 0x33da0a3c223028d 0x184c60042238b4e 0x30a410e8bac8f57 0x1e0038d14843b)) (q (w 0x1c7a3d6c17902ad 0x1eee0ab87b1824a 0xbb23dfc1531132 0x7bc350819f058a) (w 0x8c40da81bb03d6 0x8ce38b86ef0466 0x20e40b987bf0fe9 0x57c0b8881702d6)))))))) (q (q (q (q (q (q (q (w 0x3ec0d0871e8f7f 0x20e43fa87bf01ee 0x5c40b58173102e 0x13144e2842a8f7f) (w 0x1c7a215c68d0892 0x23823e1c0fb01ee 0x33c08943a7874e 0xe1c2bd40cf89ce)) (q (w 0x1c5c3dc8aee8f8b 0x1a24165848508de 0x1f3625388388f97 0x1fd43df890302ce) (w 0x1f4e0af8acf0fa3 0x1f763e18a450e3d 0x57c3e888990fa6 0x20e04180b48fa3))) (q (q (w 0x232448b87d10505 0x12e205ac7bf1206 0x4340ab47d3943a 0x59c41c83890282) (w 0x245c5d880b50fea 0x1f440af84e71192 0x57c27487bf1206 0x4a43e887bf1206)) (q (w 0x2d43fa81671072 0x8fc0f4867c816b 0x34c08e871f006a 0x57c04389911b16) (w 0x5b43fa87bf1206 0xba412480b5102e 0x84409b403585ce 0x95449983ef01a2)))) (q (q (q (w 0x245c12480351112 0x1fd43df89031192 0x205c0b1883902da 0x11bc6cb4035816a) (w 0x19e209bc689021b 0xbb42de82c30b02 0x1a4c237870d0f12 0x24cc1d88a870822)) (q (w 0x12ec06884e909ce 0x232448b81371276 0x1fd43df890302be 0x205c0b1883902da) (w 0x1f3201ac035016a 0x240c05a881702c6 0x49c0a0423f8f7e 0x2a1c209803500d2))) (q (q (w 0x20e436d823f09d2 0x205c0b681630fea 0x57c3df8903016a 0x135201ac8c9122e) (w 0xd7c35e406983e2 0xeac0398062816b 0x1ce1ee821c80c7 0x188c65184fd18d1)) (q (w 0xf8c0bd829e8283 0x1c3c19f871116be 0x2bda11fc2e506ca 0x2a641378645034e) (w 0x15240398bad0c46 0x137c068834916a2 0x11dc23386ed0ba6 0xcfc3888b5f07c6))))) (q (q (q (q (w 0x1ce1b282e50e1e 0x119c039838b1869 0x2d7c1f1847108ee 0xd94387833f0e22) (w 0x1c44063407385ca 0x31e172870f067e 0xf8c27480590911 0x1c3c19f871116be)) (q (w 0x7a02cc2e506ca 0xafc57e81e917ae 0x12243568b39023a 0x170c28b876f0ece) (w 0x13bc1f184e90a66 0x2d7c2ce89310592 0xd94376870f0e22 0x1c2468e80590b02))) (q (q (w 0x24a4172833f08ce 0x8fc41e8073018e 0x1ab459a88a6857f 0xba641e82c90ede) (w 0x91c01d81df04dd 0x275c174851d0366 0x5340a5812d0406 0x8fc08e8181025e)) (q (w 0xd94376893109de 0x266424482e5067e 0x1642ce85a9057e 0x11dc4948d1d0686) (w 0x13a403984670e12 0x1c445af83e3018e 0xb941b2870f067e 0xec2a481408077)))) (q (q (q (w 0x1bb42e9870f0e22 0xb9419f846706ca 0x1dca01dc68900e6 0x1660d381dd082a) (w 0x15fc0558239180d 0x2edc33f80590756 0x26bc38882a11942 0x291c655879707ba)) (q (w 0x1bb42e9803b0e1e 0x2dac172833f06ca 0xd943878711148e 0x16601d82e5067e) (w 0xb94077817f0271 0x4745bf82c080e7 0x1e5c2bf81e90922 0x13ac03986571956))) (q (q (w 0x1c3c057827d0e12 0xb9437685d309ca 0x1ce19f83650076 0x72c0158c2d06d5) (w 0x1c445b58bb68057 0xec172870f09ca 0x1ce039833f06ca 0xfa4387871116cd)) (q (w 0x1cc3d7836505ca 0xd9410680728157 0x121c172870f0e22 0x3c0048d2c818f) (w 0x4e40fc8c6a8273 0xc8c4db821a8283 0x1c2419f8365063e 0x2ba0a5c0590e5a)))))) (q (q (q (q (q (w 0x1cf438484ef0ab6 0x52c1d087370ed2 0x1bb42e980ab09fa 0xfbc395872d067e) (w 0xec402c82e506ca 0x9f4057414d80e6 0x1cd40efc6f90bb6 0x190c2f8873d09de)) (q (w 0x19fc636821b0076 0x1bb42e980ab09fa 0x164172807307d2 0x7e61b2833f0e22) (w 0x4e4131810518d5 0x221c0fc83a100ea 0x7c0a583b10e5a 0x13f4636821b029a))) (q (q (w 0xfa437685d30156 0x19fc321861700b2 0x1cc085833f0076 0xb94387871106ca) (w 0x6cc42280ae820b 0x1cec1d08075048a 0x145c3b7876d0dfe 0x7c08285330b8e)) (q (w 0x52c1d8872d029a 0x19fc636821b09de 0x1cc1f485d309fa 0x2ac39e871100b2) (w 0xb9419f83650dda 0x145c0ef8766815f 0x192432385330be2 0x31b410d84ef015e)))) (q (q (q (w 0x16401d867f0296 0x13f4039871107d2 0xcfc1b286ed0ba6 0x31c055873d05ca) (w 0x18946608c0c80b3 0xec02c86ed0ba6 0x1c441b283dd067e 0x43c2b8407385ca)) (q (w 0x300433186170876 0x1bb42e9862500e6 0x42c19f803b00b2 0xb941b2870f0e22) (w 0x32cc655837c80e7 0x1c441ee810b00e6 0x1643128cc10e1e 0xec17286ed0ba6))) (q (q (w 0x33043ae8365067e 0x174c01d80590c4a 0xcfc388870f0dda 0x313a01dc2e506ca) (w 0x1a4c48040598d2a 0x151c44b40738d2a 0x22c447e88ff1206 0x7c055c69511f2)) (q (w 0x6a40d68058815f 0x1a5445940c7835e 0x29544f08d7c820b 0x30bc698414b8076) (w 0x1a5447e414d8402 0x7e6310864283bf 0x80667183dd018d 0x2aa106c69511fd))))) (q (q (q (q (w 0x90210dc62f0c42 0x268c00f40318062 0x1ada10dc5b10436 0x1a5448142398aaa) (w 0x77c2b584ef047f 0x225a15fc20d03e2 0x154c06a42e58d2a 0x3561a58a171992)) (q (w 0xec3288a0b00e5 0x2be44380ae85d3 0xcfe2aa82390c95 0x173a1a1cc8b0075) (w 0x169c334833f0e26 0xf640a585531992 0x27840828343142e 0x52e17482010076))) (q (q (w 0x2f3c6be847700e5 0xc2c189831506b2 0x41458d414b8296 0x80401d814b141a) (w 0xf7c039414b85d2 0x52a100c14b07c2 0x23520a5c2011736 0x23e2100c14b0d2a)) (q (w 0x156c53b433f8d2a 0x1dec3778769131a 0x99c00f82bf0efe 0x13bc100807304da) (w 0x92410681df047e 0xbf41fd8c5084db 0x302c03d801d031a 0x1da44c6822f07ae)))) (q (q (q (w 0x1dfc3bd86ef0e8e 0x295431781f1057e 0x13bc19f80730b62 0x77c191820d047e) (w 0x349c0ad42bf8402 0x7b4358434981d6 0x15ac0c681cf0ee2 0x1df428b851d1816)) (q (w 0xd24217874912da 0x1641438ce50316 0x16c4317810504da 0x8fc277833f00e6) (w 0x77c191847d041a 0x194424384b10402 0x186c15f801f0076 0xd341248a5508d6))) (q (q (w 0x1b942c085a70882 0x1d7c03b8b1b14e2 0x31c0398a550076 0x285c320418b820a) (w 0x62c32787830d66 0x31c0398a550076 0xa442f5418b820a 0x19346ac81dd00b2)) (q (w 0x118463484fd0c0e 0x30a410e89a50b4a 0x62c3118549175a 0x1cc52a814b0076) (w 0x27ea039c105018e 0x1fa20a5c1bd04fa 0x62e10080790d2a 0x31c08289430685))))))) (q (q (q (q (q (q (w 0x194401d407380e6 0x188c2a48664839f 0x1cc505803a84db 0x2a1c2744073839e) (w 0x61c27341cf8302 0x283401d42878976 0x12ec0bd84e68523 0xec5068a54857f)) (q (w 0x62e0c5863c867f 0xec07f83730c95 0x62c0ef40ff80e6 0x192467586230c36) (w 0x1cc13381dd003e 0x62e12482e90aa6 0x7c40ef84ef0295 0x1cc27e820d0eae))) (q (q (w 0x17c42bd801f047e 0x98c10c82130ce6 0xfb4124818b00b2 0x1b9464382e50762) (w 0x154c07f8073149e 0x4140638343142e 0xcfc148803b0ca2 0xac12340ff85d2)) (q (w 0x86c00f88830b8a 0x2bc10180ab00b2 0x192c248812d025e 0x166c3348c010c86) (w 0x154c52780ff0b4e 0x4143288343142e 0xcfc3178291018e 0xba42d880730076)))) (q (q (q (w 0x230432789728057 0x30a4287810a80b3 0x2ae2528ad280e7 0x2be2a4866517fd) (w 0x13f2063ca7f10d9 0x293c3118b2b14b6 0x1eac03940ff8aaa 0x19fc5ec40739802)) (q (w 0x1702082c6790cea 0x8020a5c64b0cfe 0xec0158343094a 0x13f41ba88dc8057) (w 0x10a424986770c9e 0x1c3438a8959138a 0x92413188791516 0xec43f288d501da))) (q (q (w 0xc9c2b280731582 0xac6aa85a7043a 0x3fc2a486650f56 0x188c60086070c2a) (w 0x169419989f88077 0x34f4009800f0012 0xec1ed821d1852 0x199407f850f0c2a)) (q (w 0x30043d586230a92 0x12e459c8afc8077 0x263a039c02b186e 0x5c0b980ed88de) (w 0x313c277807304d2 0x35442fa8a471aca 0x1854009800f0012 0x16042d386690472))))) (q (q (q (q (w 0x172432486430492 0xac52785cf134a 0x1da43de407399c6 0x27542fa84ef0936) (w 0x34f440f8d511aca 0x338c01585a70b36 0x62e03985550a66 0x14f20eec9df189d)) (q (w 0x126c3b48519037a 0x13bc299802b186e 0x34f440f89d50bea 0x145c18f8ce083bf) (w 0x14cc015849b0ed2 0x207c4ea85f509de 0x15dc004875103be 0x3c00985931a7a))) (q (q (w 0x3e2d88ce30aaa 0x7760af817303b9 0x1cc2aa800f1ac9 0x194406a8676801f) (w 0x3e0c5800f0446 0x191c14b8a1716c1 0x1cc2a9800f0c2a 0x279c6bc400f99c6)) (q (w 0x1d404b801f098e 0x1662039c2490056 0x1c74508801704a6 0x1cc2e740d58056) (w 0x7c06a80130aaa 0x25c04780950112 0xec67183ab00ea 0x285c4c5418b8b36)))) (q (q (q (w 0x5640af80ec83bf 0x154c2e7824900e6 0xac0d1812d03be 0xec007867f19c6) (w 0x2e645f7818b0b36 0x62e6648c0480e7 0x16340c585a700e5 0x338c01d800f0c4a)) (q (w 0x16e4627400f9a8e 0x20b2039c3b10b4e 0x2b1a0c5c02b108e 0x80601581a388de) (w 0x191a106c50f05a1 0x9243bb414b8296 0x346c24982c302e6 0x282447d8a290fda))) (q (q (w 0x2a3432542138056 0x6c450b421b8aaa 0x8e623787528447 0xec411fc02b0b71) (w 0x278c4c28046848f 0xf641f0824702be 0xa464598a16808f 0xa5c16e829d008e)) (q (w 0xf7410983d90446 0x19b410d83b107c2 0x1b042dc40478cde 0xac02382df0522) (w 0xf841ee821307b2 0x315c06a40478762 0x2c1808011002a 0x5640878b0881ab)))))) (q (q (q (q (q (w 0x86e0028c731592 0xf6400f80d5142d 0xec41f083dd0426 0x288c2e28ab48447) (w 0x84c11183d913e2 0x11c1d883e107ba 0x166c4b98ab48447 0xf644f88a168523)) (q (w 0x2f64312814c85a3 0x3541068ab519ae 0x88c14882d1003e 0xf7410983d9008e) (w 0x21da023c3b107c2 0x41410689f101aa 0x774039410587c2 0xf840158109002e))) (q (q (w 0x802039c5a707ba 0x24084c2ad028a 0xf7410981df00e6 0x52c14b82c30762) (w 0x83433885a7020a 0x11c1f083d901aa 0x1cc047821a80e7 0x52c3388bd90c4a)) (q (w 0x11c1f080d5041a 0x2f64312821a80e7 0x23c106814b0ce2 0x1714063414d8022) (w 0x1a0431f86710b4e 0x25c106814b052e 0x1cc00f40c793e2 0x84c0238105018e)))) (q (q (q (w 0x11e1d883e107ba 0x1ce1f080d50419 0x1b72084c2c30211 0x4c004801703ba) (w 0xa5c2d381090056 0x1cc0a5867101aa 0x4140a680c7003e 0xec410980470926)) (q (w 0x3c32883dd07c2 0x11bc14740098076 0x20a41d28846801f 0x1c3464584a50962) (w 0x26015800908de 0x4e5ff83570a51 0x16f201dca73098d 0x1d2c218404784be))) (q (q (w 0x2bac61e84b480e7 0x29e05387b2818f 0x356321829b0c91 0x2f52082c77d098d) (w 0x4262c1868508de 0x12da0a5c3d50755 0xfe20a6c2830a72 0x12ec27341dd877a)) (q (w 0x84e0e88c52841b 0x1312063c185018d 0x33e4662421b8e76 0xa3e129866a8447) (w 0x1c9214dc7d30cc1 0x2ed2156c443088e 0x1c92168c70d0f52 0x16e2172c3bb076a))))) (q (q (q (q (w 0x19aa174c6870932 0x99c0e2433384be 0xcfe015866a838b 0x1bec26243438592) (w 0x13821acc3230693 0xac271435f84be 0xdae607815686cb 0x3a1bac093082d)) (q (w 0xb2c14d400f8056 0x416082856e8537 0x13521bec6230cc5 0x954117438b84fa) (w 0xeee3598008876b 0xbec17f8569117d 0x10c420183fe87ab 0x103430043e3885e))) (q (q (w 0x1ee4165829b0cba 0x1bb449c43fb88de 0xffe34286831266 0xf641ed8a170445) (w 0x11602281168447 0x269208bcba907e1 0x2e1a0f0c0bf03c2 0x92403343d982f6)) (q (w 0x11cc23c842c80cf 0x8464a1821087b7 0x10d209dc13b11f9 0xfc661e80e7030e) (w 0x1bf220ac02b0989 0x105e0158901032a 0x24da216c1711509 0x327c480443184aa)))) (q (q (q (w 0x11d415744358b12 0xc9c3048b47175e 0x872157c1a50356 0x23120cec1ad033a) (w 0x42c240421d84da 0xdf45d6841114e2 0x10ba193cd1b175e 0x11ae225841181de)) (q (w 0x2b4a1ffc3ff1275 0x107a238c31d14e2 0x15542e7441f8892 0x1266224892e88e7) (w 0x1d4226fc50d1631 0x213444c84e5959e 0x14f63278ad68a53 0x30fa259c3170965))) (q (q (w 0x12ec5ae45478d12 0x676136819c8aab 0xf320eec69103b9 0x346c10843cd8632) (w 0x15966718b548423 0x32822b8c43712c1 0x10dc5ee457b8696 0x16265148ab4886f)) (q (w 0x4a2c9c6230b3d 0x6c409c40138cca 0x6c628182128273 0xf6a109c68915a1) (w 0x9b415743db88f6 0x167634386d2855f 0x9322cfc69318e1 0x5e436d424d8c46))))))))) (q (q (q (q (q (q (q (q (w 0x77e32881de8b53 0x1baa08bc313022d 0x188c21245c18d2a 0x171631089a6884b) (w 0x62036c06d0d5d 0xf7c5cd40198d1e 0xbc601582f08bd7 0x1ae21e6c30d0799)) (q (w 0x6ac2c945f58d16 0xa6e344829a8357 0xa422c9c6910dd1 0xc5c08b42918c9e) (w 0x180626e86e2822f 0x21f2036c62f00d9 0xabe5608bad055e 0x17b230bc129152d))) (q (q (w 0x6c20f1c1e30606 0x85c2dd45ed8496 0x18fe03c87f28c37 0x131a320c21b1749) (w 0x2b8c40d46459652 0x18d2325c907127a 0x294c48089051296 0x8e611c869c8cc3)) (q (w 0x88610a82211805 0x137e2ba84df0afd 0x21a2331c9c711bd 0xb82207c40f1286) (w 0x59c3f442e18962 0x4f2334c6c1105a 0x99c239466f8252 0xde417d84da88e7)))) (q (q (q (w 0x5dc5e34379873a 0x1a0e56f866a89b7 0x12fc18e85a50ced 0xa7c1f583f08d0b) (w 0x2a1c1f78116853f 0xa1c5c38b56822f 0xf7c08b43f18976 0x45e073832116b2)) (q (w 0xc862a4840f1955 0x95e03c82570c79 0x44a1efc5830de9 0x12da089c1190532) (w 0x46625d8831104e 0x2e7a14cc54f096d 0x113c168440f8c0e 0x1a1e0f8867c85a3))) (q (q (w 0xf8a344c40f07a1 0xf040234325864a 0xf8e12a85bc808f 0x20643fb814d1209) (w 0x23340b1816702d6 0x5cc3fb468f9236 0x5e43fb4691920a 0x1ec0a8469d9076)) (q (w 0x3c46b846af83de 0xddc1c085688d67 0x2b041c38bac8d6f 0xd2c14b83d08d73) (w 0xf4610a8a2b081e 0x35e27b865301ad 0x2f2207c4cb1031 0x202a05ec64d097a))))) (q (q (q (q (w 0x20b225ec7fb02d6 0x112427144cb82c6 0x1b4e0f887808d7b 0x309a36dcc3d16b9) (w 0x362c3c5884301ee 0x1da42ad46e39786 0xe8c0a8849b0ace 0x2d9a10dc3230436)) (q (w 0x8841e845398a72 0x2b040ea871a87a3 0x109c15341d5856a 0x1ba624286ff0d92) (w 0x1bae0af8bc70cd1 0xfce2368c2507e5 0x552376c1291add 0x138a37ac08501f6))) (q (q (w 0x16fa0b7c3bf02de 0x83c366403b8076 0x3b2107c50506f6 0x2b7c076437b8492) (w 0x24041b389068b7f 0x1b3627c893686cf 0x34c2017c02f162d 0x16d414d46fb811e)) (q (w 0x3b22dac4e10b72 0xe542b646fd84aa 0x1c3e08e8bda8e13 0x1c3421187c91639) (w 0x16cc32e42138426 0x109c532471185da 0x14d40ae81b90d92 0x57634584850dfe)))) (q (q (q (w 0x206093808102a9 0xe420dcc25f0fe1 0x32dc18e43919886 0x293c18e8bf11326) (w 0x346c35c8461168e 0xad2345c54904da 0xb0215aca391a7a 0x5e404042c183d2)) (q (w 0x195455687068103 0x1cae0c08d8a8e27 0x1a396c3b11539 0x186c1cb40078c52) (w 0xfee3d283fa872f 0x15ac27c87550bae 0x18443be85830146 0xb2c08484850d5a))) (q (q (w 0xfee3aa83fa8baf 0xf5c471833b0045 0x1cec2b385d5073a 0x6c217433b8e96) (w 0xdc41fe86a10742 0xcec2ef8bab0192 0xd3c1aa8537124e 0x2464465886b0e4a)) (q (w 0x1df4262874b0e76 0x37c25c86f90c22 0xb2c084840d0b62 0x1cc40f985830536) (w 0x13bc2a2401b8e86 0x16dc00d83051812 0x1d5414d86110efa 0x16c406f858307f6)))))) (q (q (q (q (q (w 0x9744358259033e 0x288c471401b9232 0x13f400d855905ca 0x7a42e9827d166a) (w 0x175c3aa83fb003e 0x21ac086824904aa 0x121435689191196 0x42420685b101be)) (q (w 0x24bc2c1829b0596 0x326075870e8037 0x9d42a382a50bde 0x121437f87170036) (w 0x6e16585b101be 0x45a06fcaad0e81 0x1ac2d5410d830e 0x39c54383f10292))) (q (q (w 0x1e62035c4bb09d2 0x2e9c41c40e7830e 0x121438b815f02f6 0x70a08bc3ff1276) (w 0xd40d14025804a 0x7ce49d82db0056 0xb96049808d0e3d 0x10f459d8be115f5)) (q (w 0x12d2182c9030056 0x2d9a19dcaeb16ce 0x81e14284a3040e 0x1c7a149c6570525) (w 0xdc64c2884d12f2 0x219c38c8c4905e5 0xac4448915118e 0xfc622c845302e2)))) (q (q (q (w 0xfc41bb83810ad9 0x311c5df892d03e2 0xc142dc877d0e1a 0x222421e84c708de) (w 0x205c0b884c90056 0xdde2a3893a860b 0x121438b81711916 0x205c18284930056)) (q (w 0xe0601586dc860b 0x1fd4444881702da 0xff601580ec87e3 0xff2229c6fd1265) (w 0x1e442744459806a 0xc1448188c90947 0xfbc22c82490302 0x114c1f883051206))) (q (q (w 0x60601580351112 0x1fd449981890675 0x232448b8a8b0dfa 0x11bc38681811112) (w 0x1eea0c4c0350056 0x2b3c3ee43058f86 0xfc60c0817d1132 0x22241f8828f0fe9)) (q (w 0xb2c147c0350056 0xd464985b888a7 0x24ec01581891206 0x5dc52f445388a6) (w 0xfc4229861d06e2 0xa3c0c081891206 0x16e423780b68303 0xb0c12f83cf0056))))) (q (q (q (q (w 0x68452f40b7806a 0x1c7c1bd8a888313 0xac0ad80d30312 0xd40c080871b16) (w 0x97c34980ec8313 0xd43fa8933051f 0x2dc3fa41898312 0x297c0bd81791206)) (q (w 0x317205bc1891266 0xbcc0c4c91510ce 0x2da1b8c535058a 0x349418240b78c9e) (w 0xc160c081771086 0x80211bc23710fd 0x114e49d83f18596 0xb1434f81d10735))) (q (q (w 0x68c4a8820b0596 0x2454433849b0bf2 0x104225ac79f0056 0x7cc41c4411889e) (w 0x14de09387b083e7 0x151601582cb0cf9 0x205a148c32f0521 0x19442c44567860a)) (q (w 0x12322d5c8c9190e 0x345c6b084b10a6e 0x19440c0859b0b4e 0xb0c1bd8a5f0b56) (w 0x12362a2893b0cfa 0x35840e5851109e5 0x16042d38d170ad6 0x12322a2c92d0302)))) (q (q (q (w 0x76c552448d8056 0x39c03545ab834a 0x297c2d888c9122e 0x2dc076825f0fea) (w 0x1ae16186930b62 0x164c1de84270741 0x116c57d8cc68bab 0x175e264881717c2)) (q (w 0xd401587650b71 0xc145f046118ca2 0x68a30dc4c915f2 0xd5424a82d785ae) (w 0x74446385b909c6 0x11bc3c486e70ab2 0xac49686111276 0xd564338915006a))) (q (q (w 0x156649c845b0acd 0xd40158ca90b71 0x18ec663435586aa 0x20e230ec9a1198a) (w 0x187449d82e9060a 0x13245f084491272 0xd42dc849309c6 0x18ee1aa89330056)) (q (w 0x1c34349c0350a8d 0x15da36ec02b08de 0x13ec0f2841901f2 0x15740f38bfd143e) (w 0x175c663878d0c3a 0x166c1978cc50c9e 0x23cc36e893b1342 0x11040c088c90c76))))))) (q (q (q (q (q (q (w 0xd42dc849309c6 0x3e61aa89330056 0x12320f2c2b70545 0x24cc24981e91702) (w 0xac01a85b906aa 0x60407c8ced0062 0x79e30883551266 0x213c43f8419028d)) (q (w 0x2b04600831d0a6e 0x79c35c81b70a92 0x232448b861b1982 0x24cc27184930882) (w 0x3e427e818106aa 0x184449d82e91072 0x156401580350b72 0x184449d82e91072))) (q (q (w 0xdec015803509c6 0x159a07cc02b006a 0xac3358a5f0b22 0xd4c0d84147806a) (w 0x79e2e78932836f 0x15120c4c5b70311 0x2642d581b303ca 0x24cc66385cd0b9e)) (q (w 0x12d416286d50312 0x126c4e789510302 0x9241d884c70efa 0xd445182ef0cb2) (w 0x3e4015846f0e1a 0x24920c4c939028e 0x6cc18f852714ca 0x1fd40458ce7075a)))) (q (q (q (w 0x6041de83cf11c2 0x8f4018408b8762 0x7a438488e083cb 0x146c0f28243075a) (w 0x76c28f8787124a 0x1604263877d0302 0x24cc2e785330b9a 0x126c3b489390116)) (q (w 0x76e07c83b10056 0xec418f8395074d 0x6040ed809883cb 0x22c49980bf125a) (w 0xac24d87691272 0x51c12480f90762 0xa344ed41db8312 0x18d4105835108a2))) (q (q (w 0x126c4a882ef0d92 0x262146c46f0e1a 0x2fc0ed80998366 0x24e40c4808b1266) (w 0xac24d87690302 0x51c12480f90762 0x79404c851a8117 0x249401881e90ada)) (q (w 0x2fc5d68581125a 0x1da40c084730b9a 0xac263877d0936 0xc612480f90762) (w 0xf3c4708b0d0fe9 0x6040188933077a 0x79a018c0f90762 0x22c01885330b6e))))) (q (q (q (q (w 0x51c12480f90762 0x11bc38685468063 0xd401580311276 0x22e3c688f28063) (w 0x22c04cc03508a5 0x7cc07384e08117 0x240c02e8098817f 0x71c5d940998062)) (q (w 0x8444e58c3c81cf 0x2eb4150801281f3 0x297a0a3c6230a92 0x68c0778817060a) (w 0x6cc24286ff054e 0x626015808b006a 0xb9404b8a911109 0x6040c482450126))) (q (q (w 0x26427e808b083a 0xd4076408b9146 0x22e015808b0492 0x245c25b8c3d0f29) (w 0x68c01889031192 0xc4481803509ce 0xf943fa40998056 0x18b41ef825f1a52)) (q (w 0xc448188c9122e 0x23ca076c3b10116 0x32cc470840115fe 0x3b449983dd0216) (w 0x219c04c84411286 0x240c4648917118e 0x24b404589250062 0x1cec23787890762)))) (q (q (q (w 0x26601584c50e96 0x26449d84b71915 0xc448188c9122e 0x68c0bd8a5e8133) (w 0x2640188903006a 0x211c41c40998056 0xd446489170db6 0x1c3401889030132)) (q (w 0xdda04cc02b08de 0x240c01a81a300d6 0x1ae237870d0062 0x155401a8a5f0345) (w 0xc4c03589330216 0x232401889030132 0xe5c55b40ed922e 0x155c49c85f90492))) (q (q (w 0x42c07689930aa6 0x232448b806b1266 0xc448180350302 0x26418983110116) (w 0x240c50683fe80d7 0x16ba035c06b0062 0x22c3cb8657094a 0xc44818b8707d2)) (q (w 0xd405f893a8133 0x2fe49980311206 0x24cc01a80b70665 0x26403587f5017e) (w 0x240c1f483eb0056 0x240a04cc06b0062 0x1ac05f803100ba 0xc4c3c180aa80bb)))))) (q (q (q (q (q (w 0xc408b89028157 0x232448b805d0156 0x17603580311206 0x272c538824908b1) (w 0x2ae02e80311206 0x1ea434983710345 0xd4015846f0e1a 0x22c0558933124a)) (q (w 0x26402e82651272 0x232401889030622 0x2d9c3d74035922e 0xc448189171192) (w 0x2dc4018c03500d6 0x17616985d8806b 0xc2035c6250811 0xa64527408b8d52))) (q (q (w 0x16040ff409987a2 0x21141e182ba8157 0x2de13e86ff0d5a 0x65a05fc2691ad1) (w 0x1ff2076c127024a 0xb9c33d410b824a 0x28143fe41178cfa 0xc2093c1a1087e)) (q (w 0x2ccc25e407780ee 0x89c15d4181828a 0x15a0c4c27d108a 0x1ffc21682550c5a) (w 0x60440388091b16 0x149440d8bc700ea 0x202c094815f028a 0x19144084057897a)))) (q (q (q (w 0x13f405741a39492 0x19fc32a88111982 0x68c40984910436 0x201c404844109a2) (w 0x204427e887a815f 0x86c33f86550692 0x20043ff88130922 0x20420d1c0eb100e)) (q (w 0x68c52481c786b2 0x20243ff8801015e 0x71a057c0eb100e 0x11540d1803116ca) (w 0x20540578819167e 0x20246c5869500ae 0x2f1c03a8181100e 0x1bb4292881b01d6))) (q (q (w 0x4a40af8157028a 0x12f409384bd1016 0x14aa02bc15f028a 0x3bc45040af8c46) (w 0xefc50d4127902a 0x1a341fc41818646 0x71e68682a88347 0x22aa0edc6550061)) (q (w 0x16220f2c30116fa 0x19343ac41e7990e 0x7fe1c7803083e7 0xc2108c9870061) (w 0x10415d421b8b8a 0x188c2ee80ae844f 0x1894233857084cb 0x2d9401842998616))))) (q (q (q (q (w 0xb965f980308543 0xc2174c5c30ae9 0x325c01843058bc2 0x95e1e082568627) (w 0xc2199cccf0061 0x18843054007800e 0xac29f86c88693 0xbb601582ec86ab)) (q (w 0xc921b8c7250eaa 0x3bc02b40018002 0xcf6015833c864b 0x24aa01dc02b0075) (w 0x12bc09543779a56 0xd6c03c8d568257 0xe3e31f88de86b7 0xc21cacacf1421))) (q (q (w 0x188401843978c52 0xf0e3078030874f 0xc21e7c5e90061 0x13dc01843df8ca6) (w 0xfae2e984fc87cb 0xfe2179c02b05e5 0x193401843f98056 0x1006303803087ff)) (q (w 0x18e2204c02b0c6d 0xac31a44198056 0x114e01585bc885b 0x10a222cc02b0cb9) (w 0xac32f44298056 0x12d63138030891b 0xbba25ec6090061 0x174c3cb42ef8056)))) (q (q (q (w 0x13460158a1a898b 0xc221ec02b0879 0xac22e44e39312 0x13de601803088bb) (w 0x118a27ecbbb0061 0x306c01844638056 0x12ce25980308a37 0x11ba28fcc890061)) (q (w 0xac241446f8056 0x121601584848907 0x12e224dc02b0935 0xac26344b98056) (w 0x135601584d4898f 0xc2293cb5b0061 0xee401845379392 0x151662c80308773))) (q (q (w 0xc22abc5d318f1 0xac623455996de 0x159e38380308abb 0x18622b8c5d30af5) (w 0xac2af457b8ba6 0xd161a280308abf 0x34ea2c4c5d314d5 0x299c01845ab8ba6)) (q (w 0xa0614080308b5f 0xc22dcc02b0bdd 0xac0c1446d88da 0x85610a80308307) (w 0x19ea1cdc02b0735 0xac31945bd8056 0x17160158a8a8b87 0x19f22ccc02b0b31)))))))) (q (q (q (q (q (q (q (w 0xac4b445d78056 0x178601586aa8bbb 0x1afa036c5d300d9 0xac36445e98056) (w 0xf361e680308bdf 0x18020ccc1990061 0xac0a846018ba6 0x168e2d1803082a3)) (q (w 0x6aa0a7c14f0061 0xac11941ab8ba6 0x78e0f180308467 0xc22f3c5e70061) (w 0xac1c54607949e 0x182601588468717 0x4121acc02b06b1 0xac20f41058056))) (q (q (w 0xabe1578030883f 0xc2305cc770061 0x674018460f994e 0xf6e2e983da833b) (w 0xc2308c02b0c81 0xac11c42218442 0x186634480308473 0x11a30dc02b0d05)) (q (w 0xac03440478056 0x187601586ae80d3 0xdea065c0cb0061 0x2f4018437b8056) (w 0xc862e98320817b 0xc22e9c02b0d0d 0x35c01846218e26 0x189e01586fc81af)))) (q (q (q (w 0x16d22dfc02b0b7d 0xac38845b58056 0xe461c880308c53 0xc21e8c3d10061) (w 0xac1f143f387e6 0x18ce345803087c7 0xfea0b7c02b02dd 0xac37443fb8056)) (q (w 0xb5e01582d68c6b 0xc2146c02b0519 0xac35e41f983f2 0x26604c80308c6f) (w 0x60208bc02b022d 0x7cc018402b8056 0xc61a480308303 0x19a20f9c5390505))) (q (q (w 0x273c24d4125824a 0xd264f689068507 0x2c9229cc23f120d 0x7ee002808d03f6) (w 0x1172141c283054d 0x13bc2cb463984fa 0x1842444597898e 0x15cc32882030b5a)) (q (w 0x8dc2954061842e 0xf2415942178cfe 0xace31c88a0846f 0xdaa034c27d00d1) (w 0xdae0d0889912ca 0x78e0f185f10905 0x16721e4c16b0879 0x21341ca416582ca))))) (q (q (q (q (w 0x15ce3ef83959132 0x324c41184410791 0x16b60a687de8793 0xf261e48a0d112d) (w 0x20040af81690ae5 0x110444b81650b3a 0x2e9a0b2c8a71046 0x11bc386882302c6)) (q (w 0x229c0b2847b1002 0x115445241658792 0x11041e488a702ca 0x11e461e894082cb) (w 0x5a60b288911136 0x33618e83890199 0x104c58480a7043d 0x55c066831708be))) (q (q (w 0x129c1ec84e9199a 0x5a4053c17b0252 0x3360b2889b1122 0x5ac0b385ad112d) (w 0xdaa0b2c8911136 0x594411416982be 0x58c411416582d2 0xa1a0b4c1651002)) (q (w 0x226c0b88897014e 0x5a40b288011122 0x2b40b3882282cb 0xe520b2c1650fbe) (w 0x76c556416982be 0xa1e29b889c843f 0x58c400889103e5 0x5ac44b81670fbe)))) (q (q (q (w 0xac21b5c89b1046 0x14d41434297852e 0x2294316803b113e 0x11ec1d8825f070e) (w 0x13a445080cd1762 0x5cc44b80c71796 0x229c0af88911136 0x5a43ef836b02ca)) (q (w 0x5cc2538896819b 0x3340b487df06d6 0x226c44880a7019b 0x57c5fa416586d6) (w 0x225a0b2c16506d6 0x334400816502e2 0x4a40ed8b9c819b 0x17e41a1883a82cb))) (q (q (w 0x12c4124826b0cd2 0x25b42634169894a 0x169c0b48c86850f 0x159a0b4c1ad142e) (w 0xd0e0b480150606 0x15941b5c3b10855 0x2334185814f096a 0x5a445983430046)) (q (w 0x19442d38493094a 0x10c2e84169806a 0x179c10c8c050aa6 0x88420085af095a) (w 0x169c0d68169074e 0x1e6c2f040438ca2 0x10c3288cd70586 0x1dc4210874e82d3)))))) (q (q (q (q (q (w 0x100c18486d10e7e 0x2a4c3be855f0d6e 0x13bc21e83510ed2 0x5ac11f849b098e) (w 0x16441388b3117a 0x16c417b88b7043a 0xec437240598c5e 0x169c3724221847e)) (q (w 0x7c03c85988613 0x1fa40f3824904c6 0x88447e83090656 0x285c33684a90012) (w 0x12940b485f100b2 0x169c0d684930962 0x1742004c6510086 0x154c004894306f6))) (q (q (w 0x5a42f88059142e 0x169c24984b1094a 0x3342004c043035a 0x19a4004407987da) (w 0x16450b855300f2 0x6b424981690be2 0x10c25884a50b4e 0x1782004c6511936)) (q (w 0x19dc161848f023a 0x194400480430b4e 0x7c0c482ec8013 0x16635686ff0e2e) (w 0x16241618219016d 0x194402184850012 0x1624161848500b2 0x2602186510012)))) (q (q (q (w 0x19e2021c68f1075 0x58c40240598232 0x1b4c4934079904e 0x5a60fb8d8c8233) (w 0x866216895305dd 0xbcc38a89c50851 0x27d41514221920a 0x11242fa4309854a)) (q (w 0xd4617381888687 0xe1e02b81710995 0xe2633381670f81 0x20ca1cac4a50cd1) (w 0xa8a1e4c8fd02d6 0x273c1c581e91a02 0x27621ecc27d0936 0x23604680931862))) (q (q (w 0xfb644b80ef1589 0x2762201ca930935 0x35200bc01702e6 0x1c5c17640d581fe) (w 0x12e2210c4850827 0x20c2214cb45143a 0x10ae0af8185174e 0x55c4bd80a9019d)) (q (w 0x10ac275863901d6 0x1c5c438889b04e2 0x6a40d783a7090a 0x2a633f8bb9035a) (w 0x236424384dd06d1 0x11ec40780ef06b2 0x8c44d80a90882 0x6bc31186251aca))))) (q (q (q (q (w 0x19fc0d681a9062a 0x129c16d88308153 0x2a448d85d905b7 0x6b40d488710926) (w 0xb6c438442b835e 0xb6e0d781a9035a 0x17d417681bf1225 0x6b425a8d651236)) (q (w 0x121438b81af0352 0x5745e441bf8152 0x10820aec8b510ae 0x5744898d1b0492) (w 0x360c24681bf089a 0x12e43b48a1d05b6 0x21c4054891b0936 0x6b425a8d650926))) (q (q (w 0x10ac44d81af0352 0xe5c16585d882bb 0x2a448d815d11d6 0x6bc0d681a910e2) (w 0x4ca054cb630926 0x2a20aec49b12a2 0xb82054c67f1772 0x143c33981ad035e)) (q (w 0x19fc0dfca090a1a 0xb862c1859685b7 0x6b416d83f110e1 0x27e2215c1af0352) (w 0x117e56d86ed0342 0xac407080f70229 0x199c0d088990eb6 0x5c40b98831101e)))) (q (q (q (w 0x6a40d78a6f02d6 0x57c05488fb035a 0x22644fc41158856 0x20c43338153140a) (w 0x6bc0b5817301fa 0xc640d681a9062a 0x2a447d88b90636 0x2544571880f02be)) (q (w 0x4541cb85ab0936 0xb6c05488fb1236 0x10ac0d781ad0352 0x20c422f8666822b) (w 0xc540d7816b02e6 0xc6c18c81ad0352 0x57c05488fb1172 0x120413841538856))) (q (q (w 0xc5408a862502a6 0x247a054c0a90636 0xb0c16582c900b2 0x166286850f062a) (w 0xd2a08ac4930cf1 0x54e054833908f6 0xe2202cc0590401 0x139c27584a707de)) (q (w 0x11540ae84411226 0x6b40d481af0be6 0x2ee202cc05902be 0x76c2f2415d8ca2) (w 0x246c02c82718152 0x6b40ae887102a6 0x211202cc1a9035e 0x14ac13881538366))))))) (q (q (q (w 0x142402c890b1136 0x126c4e780a90a16 0x57605485e480b3 0x21c468d8249026d) (w 0xac60d781ad0352 0x7c0c1827d1135 0xac42848cc3121e 0x1fb40b9833e85b7)) (q (w 0xb6c68d824904d2 0x20c216dc05911f6 0xb0c16486790962 0xac4286850f05b6) (w 0xb6c1ff815c85b7 0x11242e0415d8562 0x20c416c86668563 0xb6e0af816b02e6))) (q (q (w 0x6fa18ac237047d 0x2f1424a41bf8ca2 0x215c27f858305ae 0x97402c88fb116a) (w 0x137a16bc15d1226 0x305416b890f0cae 0x16447d85090b6a 0x6fc438815d1226)) (w 0xb6c0d781ad0352 0x3594237870d0f12 0x6b40d4805911f6 0x59835e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089502813672095751),(1,14794586003383372562438),(3,8486470661086043594866),(4,139104395567159),(7,262173),(9,74357498236005668575912142),(11,8264798949741574537249),(12,9335178522158275690528),(13,9150638971600273023031),(15,1425454),(17,1753174),(18,10847144921538958262311),(19,130868802688602808906743815),(21,255044967790932804960025493521),(23,114363102060679),(24,1121515066619011186),(26,1802354),(27,85772108693537),(29,62129386946608),(30,9076883581533171556518),(31,132502963167313),(32,247607957162471252242194317318),(33,1139547055636545569),(34,65289410679054060817121415),(35,1657386792527716369),(36,137454725906571),(43,123155503128600),(44,15436914863),(46,563016481593065501),(47,96768768655499),(48,16846266539),(49,4888573273646399558665425487249547),(50,172634802446396),(51,9335137998015349202993),(52,517972784711065626),(53,827019209844866832733613719631),(54,9298240003512141242456),(57,1932092074401251350),(59,139104932872306),(60,107212853936161),(64,86321730297995),(65,62871780292669494613074056),(69,1261682),(70,1008902533597487137),(76,5132066198220898065641726992203890),(81,1414199006162493482),(82,9224430489429634793606),(83,8412728726837745918104),(84,2023653),(85,1630433372470599727),(86,2072733),(87,1121523866068074662),(88,941349639235444878),(90,14564319433),(91,15975673097581874348087),(94,1139527816330846322),(95,1085495067438080145),(99,8892357587951122882713),(100,2214813719),(101,16980303986),(102,442401),(103,557138306314228841378277933192),(104,132506252443793),(106,626472924587557009099230740632),(107,9076856557181527548018),(108,117269494126181939113377821),(109,1925259),(110,9224430507025914945674),(111,1126036255546589304),(113,9003002018649833971865),(114,8855446083207043350670),(115,1040438178295898267),(116,927821796849270862),(118,873792346491412614),(124,596756016009301561715723600029),(127,9335174030110903435433),(130,58830449360938),(132,563013732679901244),(133,5792975780659187466264),(134,8412728725738234290321),(136,1053965467771551777),(137,7969808679346279465096),(138,1139544861982556253),(139,211692274781003802),(140,747790745615228557737144483887),(141,135255433961646),(146,1008891538548326433),(147,1080947480969535511),(149,1026930679223656587),(153,1693419988130340967),(154,1053965468308422689),(155,1024048),(156,8412526041763293757582),(157,8634112177563386011744),(158,1925274),(159,121508719665298),(160,596758131740044746872449204366),(162,123155504037921),(163,75264524642109967967109296),(164,8301994203254759858316),(165,8412670174545031864462),(166,9335079445720152088721),(167,137455463850098),(168,463901001343385614),(169,170435510427703),(174,1974501),(176,75264709168105197135397064),(178,15100780658),(180,932341891634405515),(183,436897547668365329),(192,1139540460714762354),(193,58827899027503),(196,94912114339021036324266031),(197,1441275036530638880),(202,9298240005718076661856),(203,873792345753075846),(204,74357608749792939054514290),(205,124804368777350),(206,9187564043226246914162),(207,14905419600110310195234),(208,10537279627),(209,12987052816778656350240),(213,75264524642086874934255731),(216,277330306866150144393750085666),(219,277330306866190676790396420130),(220,1053921485226065969),(223,2072805),(225,10847144907794660253702),(226,1085463728806281351),(227,11437674910282462576655),(228,9076838540037124898950),(229,126455112851590),(231,8412728728488221622417),(233,1053938531213361290),(234,75264709154592199297220782),(237,2056306),(238,12987016787981637378080),(239,1139536063473664147),(240,1139543212648169641),(241,619044981677546339139377315928),(242,132506252238926),(243,76473782548159415665000624),(249,1026944423118971025),(250,10994736874783114616842),(252,1121530463204868210),(253,129208052736139),(254,16779059357),(255,16980435058),(256,491552),(257,128654404575370),(258,128654538793098),(259,9187564041576979644576),(260,9529729047),(262,1139534415279685789),(263,269894505384981744420605149194),(264,1026944423521960050),(265,6510963004356256746503477458780192),(266,1139547609687883890),(267,41875773348793196222076787438715764907),(268,544999333566054432),(269,1139548161389772914),(270,136904701403248),(271,1204338),(272,74961665497934568899346464),(273,76473450479740094089126082),(275,52174227238944534280821267149520715782),(277,3288653839),(281,8782530966338335751312251983904782),(283,2292159902540046377448017102250018),(284,74962256181087482048905248),(285,127008023109807),(287,53332488618016),(291,114905475416096),(294,76171514199766513923932334),(296,4612231017761222754364),(299,34155954825249060334985233),(304,2271877479334687806636249575604240),(306,9187523510829667721390),(310,136905372786883),(312,1876082),(316,1035951066040360999),(319,16174932113),(320,1126035161940639858),(321,3691298838),(322,75264524628598618993475744),(323,359),(326,164713947582160565438961515216775783137312),(327,7583563793),(328,9335137998015148032176),(329,15772434606),(330,1139543212648267893),(331,136352126935208),(332,9187514500331140137155),(333,8389492828),(335,75264044999724857205956753),(336,15772475506),(342,123314123386405015691821122),(343,623997044324487282061497999474),(344,544997683829071904),(345,131949113770006),(346,616568497394396776992341328040),(351,139103322177693),(352,172634801586202),(359,5111783788617615348096607863570604),(360,124528251687765581783891993),(362,1085494517279613073),(364,96218006134929),(368,4612203994514123972650),(369,175930249977903),(370,16510705778),(372,9224457533573226578097),(373,921139219441970303187357696050),(374,21475328048),(375,21475328032),(376,175925887369248),(377,21475229728),(378,1035924132972388494),(386,135806129561714),(388,93702598165046504173453352),(393,2015346),(394,18777373921610477886373849802238869536),(400,5111783787106089120697293175537779),(402,8264825939997686505495),(403,616566985868110797346587410584),(405,8892357580805304238225),(406,846849518089030855946956030024),(407,1139543212648112304),(408,1414189110893363247),(409,16779255922),(411,103915392934044),(413,8892357587951122907289),(414,175929444237359),(416,5030646720749015262794151195918470),(417,544997684231807063),(418,71032952232058840738758770),(419,14027432090),(420,9298276029012705771609),(424,94912114339018287142527009),(426,66528037503049),(428,463919145969901590),(429,8486430094597623701519),(431,68727060299793),(433,9150666052577034363022),(434,53332220182560),(435,9298240000211928080416),(436,1035945575999725768),(437,941318849084227671),(440,53171411991295245658427545308035973154),(441,1139548160517415093),(442,118209245347975),(443,9150666053128802877545),(444,6774587281134563385326454354542662),(445,1450016),(446,1121528813870317752),(448,3154378769),(449,307042076882487431396084695084),(451,123155772538913),(453,63225609928730),(454,42041906565857311480522130150971908241),(455,8855364976076176875535),(456,75264524642110517722882162),(458,1139532212229767201),(459,16577650802),(460,1080990361922691111),(461,113652751979878864227467316),(462,1504246261309063238),(463,8412728729038313152706),(464,1504246261309030414),(465,1504245711217672206),(466,1008919576698273825),(467,16712130674),(468,114363102445713),(474,1360149213027319846),(476,76473745596114029138952306),(477,626472924403062544563535626318),(481,139104664068210),(483,135254427492499),(484,1035951070067343393),(485,1080987066341130273),(486,9335151508813828956274),(487,9224480056518695600242),(488,9335174032858944307314),(489,9150670557278186627245),(490,199027308986435),(491,1540279456911474758),(492,788208007833378842),(493,626468692683033505400716730483),(495,16846250098),(497,1657386792527724591),(498,129208120270962),(501,15705333875),(502,11437990195244814753817),(504,1024032),(505,75566128835648177973624946),(507,13429788193594314154028),(508,1585320401054597152),(509,2535598340524442603880710865821730),(510,393248),(511,16980598898),(512,139104933027954),(513,371),(516,206716307144792),(519,11807033183452638486588),(520,12618117929805699014681),(521,29058629680),(522,428),(523,911200040096166724809433808943),(524,206716307046488),(525,1085494517279621265),(527,12987052816778924843040),(528,491568),(530,75264524642109967363121304),(532,563012083009683516),(534,206716307144808),(535,1540279456911376406),(536,1135039055814598703),(537,1080947483117223969),(538,1080987069696835665),(539,9076847549436611190990),(542,53332488683552),(543,118208238592135),(553,1657386792527724592),(554,68727597850712),(555,12987052816778052313120),(556,1711436585663037500),(558,3691397142),(560,9187505488733838868674),(561,47832447205401),(565,12618009843414642122777),(566,118211527385202),(567,413),(568,596756016009297068013580206256),(569,1121528812326477993),(575,76473708761182573084483798),(577,8121122904),(578,432),(581,10884029392041627942946),(587,122408351372412926619615298),(588,9150638961153368858711),(589,420),(591,307039356319737415769300418588),(593,8892344067806392090784),(599,1026942224498704541),(601,9335133493865563725938),(602,16577781874),(603,9335079445721964413122),(604,416),(606,136905641074802),(607,9335079443521531822237),(609,100949106403997718168330257),(610,15436898419),(611,424),(614,37783396502000237560561704),(616,29319698144468883111936022),(617,8296332496021207130562548075782162),(618,3355787290),(619,103375628089503363965288518),(620,1504253408134668358),(621,10537345166),(624,8389001248),(625,1108009767442530418),(626,8633796882710530146410),(632,194620672491619),(633,194621209362531),(634,194621209395299),(635,1139547610761887858),(636,8389017642),(637,16577749207),(638,1139544861982818418),(653,1139540463198052466),(655,76171477279255119271723122),(656,15637995687),(657,72846488503903778604712080),(658,16979828890),(659,139104060350578),(660,1053930284003762282),(663,720662262310903943),(668,9298167887642040598560),(670,1139544862318485692),(673,13282160193960348811304),(674,16779108466),(675,21475860512),(678,96768768688143),(680,188022327369750),(682,139103322112157),(683,76473782579684614801662067),(684,972895730905194610),(685,108202661326189092844003375),(686,21475270688),(689,4103505916690493054526937070523963172245274690),(690,9150670557827942711496),(696,76171514222283411877986419),(699,1139543212648317098),(700,129758144544938),(701,75567014414486547052527731),(702,129758144512170),(708,76473782579687361432887411),(710,1035945575999725773),(711,53332488683545),(712,6509953049),(713,508960090113040416),(714,132506923581645),(716,463901001410535438),(719,508963937866612768),(721,9335174026808475754610),(724,8412728726287990104209),(730,563012082338594848),(732,4026941466),(733,9150670557827942449320),(734,26391433527334),(735,131953073455136),(737,206716307021912),(738,175925014822929),(745,58827899002906),(746,826978101976098343806891646990),(747,4026875930),(748,563016481593065532),(750,4464580496829713006630),(752,63225945579546),(753,9335169524304802873450),(756,74962256289170577322721368),(757,15101190289),(758,277330306866150144393750110242),(759,8121024600),(762,66528037625944),(764,8120565792),(768,5132068668660589037662467060678771),(769,13724936101522781667380),(770,13577312604388260962351),(771,1139547610493419634),(772,21475098653),(773,1892466),(774,544988887132012576),(775,16778977394),(776,4169428079254035374094),(779,10537345174),(780,626472924587498453504558989426),(781,1080959577744703520),(782,463914196019830795),(783,563012083009732650),(784,15168364658),(787,7583686688),(788,114859759342610678390005820),(790,563012083009585200),(793,75264709154589449443999858),(794,4464580488032479010854),(795,544988887064903712),(796,7717969942),(798,255041945181199821217651351566),(805,113648325319804155128152180),(813,76473745596118426715701408),(816,113648177709826071799431264),(817,8855473096552094556231),(818,135255501365443),(820,123155772473377),(823,1925277),(834,5132068672589708609348208655040669),(840,1117015862554853409),(843,1049465171377447046),(844,9335160519312289751241),(845,14499438098204019736582),(846,1116981226327212048),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,66528037167136),(854,3547451),(856,14499591230488700059682),(857,1396163716931960851),(860,1121528813870227632),(861,3186967),(864,85771571437601),(865,3186971),(867,108202698242195238399959087),(869,3318049),(870,1135039055009300522),(871,14794739135668052885538),(873,11142315362309238030383),(874,3187043),(875,87971467567251),(876,3186983),(877,8412728721890346549405),(879,3186987),(880,1693419987324903511),(881,8892204438073719857297),(885,123154967150625),(886,10738704519),(887,3547439),(888,132505044328646),(889,3318099),(890,720660613043462279),(892,3416435),(893,126458200187019),(895,3547447),(896,13208332681419566997542),(897,96768432914478),(898,13577312604388730871887),(901,80273610948675),(907,3547457),(908,14942313105852063088706),(909,9187564043226314031272),(910,1035908187906162790),(912,1080944184179867760),(913,702641815480746012),(915,1085497268072218825),(917,123706803437713),(918,132498466873425),(919,118209245290641),(921,3383631),(924,3481935),(925,3514703),(928,1116972981198831736),(930,3383639),(933,3514711),(935,111838108835827811588161620),(936,1053922586415644778),(938,15089945614031377539106),(943,15705358563),(946,2048093),(948,3449191),(949,1630361895557480459),(956,127008023109774),(958,3481963),(960,11142297321521979711530),(965,132502896590993),(967,9335174030110903509197),(969,127008090284239),(979,8634112150628035838086),(982,86321998774417),(983,1925340),(986,21475860528),(987,122408203798455938494070850),(994,1126029113486319786),(995,508960090381549647),(997,309521583996802982460778889250),(999,623996742093032377856596476104),(1005,1121523315305160857),(1040,96218006077575),(1057,96218006102151),(1058,170432020275238),(1060,2454431560583041301546289728946210),(1062,10738671763),(1068,9298244509318174744777),(1074,10738581531),(1080,1135006073687965820),(1087,9298244509318241452204),(1100,10268844167),(1140,1026919682966642856),(1142,8486466127797655748697),(1185,1026942225639678146),(1186,13893181582),(1187,3383655),(1188,1261661),(1189,9150621011627119288416),(1191,9150666047626010296409),(1192,3449209),(1193,3088705),(1208,1117021358501781547),(1210,614092617278932528298211213510),(1213,123705327009934),(1214,175929444130848),(1215,13892698183),(1216,131951865233469),(1217,113811198836883),(1218,113810192146567),(1222,1360145914559586318),(1224,123706803404945),(1226,76473782561672416254984396),(1227,1080992560945946667),(1230,72846340947976033335263408),(1231,7600743172038122463310),(1234,1139543212648366288),(1236,720662262109593742),(1242,118208238665881),(1244,113811198836890),(1245,963850593868234838),(1246,8855364976073895190575),(1248,9297816617319285096494),(1250,3514721),(1253,1085491219751575712),(1255,3449143),(1256,7158124910807975280774),(1257,3416379),(1259,1134987379708313724),(1260,1008886590141939808),(1266,16980385946),(1267,3481903),(1268,508932598966517774),(1269,1126029114626916490),(1270,9298275989428407902297),(1271,1441218404366417937),(1272,13893132463),(1273,1139543212648267957),(1275,8412728724089973891266),(1278,9298122867041077305433),(1280,3383607),(1282,118208238690451),(1286,2072801),(1287,3088727),(1288,80273610948662),(1289,128654404575387),(1291,1139536064882999490),(1296,113810192179339),(1297,113811266068650),(1299,14315123807345938333762),(1305,113811198787734),(1307,1135035757279698987),(1309,96217066496016),(1316,16712032487),(1317,1896072624640409638),(1324,16912711741),(1326,126454307012669),(1328,932341339932147846),(1329,135255433961638),(1330,13208413754460270542886),(1338,138554573152482),(1340,1080987070167130256),(1342,1053938531213467790),(1347,8412728724089973784721),(1348,96768768532615),(1353,3449203),(1361,12987016787981905813536),(1362,1053939081573400742),(1363,11745362059),(1365,8855328947281171587153),(1366,2048147),(1368,1139536063473664154),(1376,1121528814205984944),(1377,128654740119690),(1378,170432020275222),(1382,118207634554904),(1383,10738606219),(1388,9150598488137598763160),(1390,12322888959833724805134),(1398,1117028512710705267),(1401,1360145914492403726),(1406,1630362445917470767),(1408,15053101674829869383732),(1410,14351864145614343323654),(1411,1035945575932084358),(1412,117657945956491),(1413,13208332681418425950255),(1415,123708951093393),(1421,139103523373250),(1422,13651153631026661179442),(1423,10335928343),(1424,123155705282656),(1425,1108004270018715783),(1426,1035924132972314758),(1430,1666395090623021111),(1431,108211921663782136115421254),(1435,131951059410991),(1436,3416427),(1438,1008923974476701785),(1439,1117015863091470423),(1441,170435509936150),(1452,8412728726839155589314),(1455,9187505493132019597506),(1456,139104597278908),(1459,1026944424931295426),(1466,129204361674891),(1467,74961702814824861019668632),(1468,5030631860934444735308793803636880),(1469,13893157039),(1475,123709823721632),(1477,1139548160517677269),(1494,1121528813870252208),(1502,1117015867252736089),(1504,139103993348301),(1505,96217536315537),(1506,13577312604388663763017),(1510,15101173914),(1517,10335993889),(1521,10335928353),(1524,9298167937122211668057),(1532,9150666047630171045977),(1533,13208413754460270772294),(1538,76473745632148872733720770),(1544,175930249977897),(1547,72543814259588907627249807),(1551,100949475365906288218857486),(1556,1121528814205984976),(1561,8892393607397393498144),(1562,72846193360509895997669536),(1564,623997044324487282064988283088),(1565,14315123789751940145186),(1566,8412728729037172129949),(1568,1108012516355784839),(1572,14905419600110645796898),(1574,12618009843415447429145),(1583,10738581527),(1584,10737606671),(1586,1108013067185733731),(1594,5756041752418271895585),(1597,132505043869835),(1598,10268860558),(1600,113812742463627),(1601,9187505488733100589209),(1602,132506990485703),(1610,563016481593032736),(1612,896312544523829383),(1618,13577366650333038239821),(1620,1925213),(1625,72846193360509896198996128),(1628,626470506330048875623198916802),(1631,16712032471),(1633,139104396075234),(1634,1139544862318485724),(1635,16980558059),(1641,16779157709),(1657,13893132430),(1665,1950085030084952078),(1667,91819959500935),(1669,14429716627),(1671,13208386729564038815782),(1673,9298086833846011830353),(1678,9298194954321929101383),(1681,9298276032309361516649),(1682,96218006134923),(1687,1116991675178483832),(1691,68917073748281861346967709),(1699,13960339651),(1715,1117019159478525991),(1716,1085495067438088337),(1718,16779018379),(1722,13960339471),(1724,11142887389280432676878),(1725,1441290434928001072),(1733,96218006110353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2393486 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3402c833d003d 0xb2c0ae891308de 0x6bc0d481bf10e2 0x54c44d4059835a) (w 0x2a428585090a56 0x9c424286ff00b2 0x2a6507841880b3 0x24f2039c0730829)) (q (w 0xe9c1e8415d97d2 0x58620081608353 0x12120d6c1771a49 0x16408641af8dde) (w 0x10642f9815c821b 0xd6c68141bf885a 0xc72138c5bd090a 0x16425b42d780b2))) (q (q (w 0xc6602c8a1685b7 0x2d6218dc05913ed 0x1644ba431d80b2 0xcfe02c8b5e8673) (w 0x30e21a5c0590a3d 0x164602435b80b2 0xf4602c84608713 0xee2215c0591965)) (q (w 0x16465c43b980b2 0x118602c8c3488bf 0x12ba23cc0591285 0x16432d448180b2) (w 0x123e02c8c82891b 0x2ac224ac059097d 0x16458d44a980b2 0x12be02c8a86895b)))) (q (q (q (w 0xe3225bc0591339 0x164300438d80b2 0x132e02c8b66897f 0x30f226ec0591a6d) (w 0x1640a044df80b2 0xcae02c832a8283 0x16a209cc0590271 0x1640e744ff80b2)) (q (w 0x77e02c81de839f 0x532063c059018d 0x164474414d80b2 0x88e02c82228a13) (w 0xf6a1ddc0590775 0x16430c43db80b2 0x143602c86848a17 0x52a14fc059053d))) (q (q (w 0x164190414b80b2 0xad602c82b48643 0xcea287c0590db5 0x164103433b80b2) (w 0xa1602c8284840f 0x7ca04cc0590131 0x16410841f380b2 0x11c602c84708423)) (q (w 0xa4207cc05901f1 0x164095429180b2 0x29e02c80a68257 0x118202cc059073d) (w 0xc3418b831109be 0x2c1416680d88623 0x9f4090811f0306 0x3660da81bb00d2))))) (q (q (q (q (w 0xc4a08fc0ef054d 0x9cc10d4121874e 0x86e1ff80ef08ba 0x412166c0f3085d) (w 0xbfc17d801f03e2 0xc5e11d88ac8627 0x1cec0f4854d0745 0xbec17c8415020a)) (q (w 0x30a4465439f85fe 0xec404f85810bf2 0x2ce41d1839d07aa 0xbe420a84b90e76) (w 0x9a43f0856105f6 0xa9a04fc39f0492 0x30a446585f90412 0x8a411683b10b02))) (q (q (w 0xe8c1ce83d500ea 0x41439d86ff1672 0xbe420a84850972 0x7c2b082ff05f6) (w 0x29f204fc8a9013e 0x3ac51980e781ce 0xc4c04b856105ee 0xbdc0734209813e)) (q (w 0x5dc304882481cf 0x27c18989b902be 0x2c245a181d28453 0x1bfc0738a330452) (w 0x8242a8874d0e2e 0x27c1898561012e 0x27c1898317083a 0x9241618290813f)))) (q (q (q (w 0x862073c2f305de 0x14cc1618495052a 0x166c2e58291065e 0xbf417f8b2c8413) (w 0x27c15088be8433 0x8a60bf833a813f 0x27c14ac4030431 0xf841ee8144813f)) (q (w 0x56c3858985005e 0xa8604b815f1306 0xf7422784d11161 0x261401788030762) (w 0x260c0ad870b01d6 0xbe150809705f2 0x14cc2e7824905e5 0x1ea41fc84190762))) (q (q (w 0x1d343a287170ea6 0xbf417c844907ae 0x10443a282d08627 0x22c40bf83dd1006) (w 0x232c150802f0626 0xbe40fd8681074e 0xbe45683df013e 0x22b417e82f900e5)) (q (w 0x5fe3a5841480e7 0x232c01884730281 0xbdc4bd88b10892 0x1ce426341418882) (w 0x50403a83a30543 0xbf40bf83d705f6 0xa841ce414185f2 0x3bc40181410762)))))) (q (q (q (q (q (w 0xbc454807301d6 0x183c17d82f9115a 0x474160402f87be 0x1ab432b84910afe) (w 0x131413e82190f3a 0x1472017c09f005e 0x6f417c82ff050e 0x27c45d802f10ea)) (q (w 0xe743968568805f 0x1da439c877d0a2e 0xbec17c849b098e 0x22fc04f88bb05fe) (w 0x5cc1794073805e 0x172c12484850e2e 0xf7445883e10fc2 0x1da428b85330b92))) (q (q (w 0x15a42c082f90936 0x22fc17f84c70efa 0xbec04f88bb005e 0x232a017c0731152) (w 0x12d41d388bb17f6 0x1ce14382ff05f2 0x12b204fc4a50069 0x2d42ac4141928a)) (q (w 0x1cc34040b5895a 0xa5401788c303b6 0x1ce0bc8d8a805f 0x1732017c02f111d) (w 0x17dc0d8417f8656 0x275a10cc4190812 0x1f8a080c1030202 0x202a14ac8b302e6)))) (q (q (q (w 0x5cc2fc42c188c6 0xc52168c9350fe6 0x182217bc02f05ce 0x151c49b416382c6) (w 0xbee31388de85f3 0xbc03e807b1609 0x1f415b823480fb 0x17e406182891876)) (q (w 0xe6449a82a70546 0x189c48888631142 0x279c24d89cf05f6 0x26a2061c201098e) (w 0x195c0fe423582f2 0xa26265848883fb 0x216a17dc5350831 0xbf60c681930e02))) (q (q (w 0x68a17fc2870a31 0x112c1fc41a38892 0x35e25a80d68627 0x263218ac9810401) (w 0x149436641af835e 0x71c5794317825a 0x9f418b883701b2 0x126c4f389cf1142)) (q (w 0x218c00f8997098e 0x4f4495821f1222 0xbc206cc02f025a 0xaec0f482430492) (w 0xb2c49b41c782be 0x1c340e389810a4a 0xaa437b8a0113a6 0x25c07581d30366))))) (q (q (q (q (w 0x4f400689b91466 0x87c13e80d9025a 0x12c40a1400d9142 0xb0c0708177126e) (w 0x1c3410083150a8e 0x3dc5ed812d08de 0x1ac4a740d9825a 0x49c0b788f10882)) (q (w 0x1fcc480843501d6 0x237c0bc817b0566 0x342c40a84150e76 0x49c0b188f1106e) (w 0x1c3406c88150566 0x87c006812d08de 0x1ae0de811e801b 0xa06cc02f0f6d))) (q (q (w 0xbc3504003805e 0x49e01786a281c3 0x127a0a1c02f0ac5 0xbc38c4163805e) (w 0x71e0178a2682df 0x1a6a10fc02f1609 0xbc2694243805e 0xc5e01788488567)) (q (w 0x10219dc02f092d 0xbc1c14041805e 0xe7601787ca8707 0xab2119c02f0465) (w 0xbc11b42ad805e 0xa36017828c846f 0xdc2113c02f044d 0xe9c0b0402f805e)))) (q (q (q (w 0x7c1cc828282c3 0x59c41b42839142 0x12632b804886e3 0xad21cfc6571ad9) (w 0xe5c31942b58c46 0xf561d3850a8747 0x2620eac62303a9 0x6940e54099874e)) (q (w 0x8842ec8538834b 0x296424984790ae2 0x171c375812b0912 0xeac1d8894518f6) (w 0x4bc24886510116 0x22e12480910022 0x2441d580b101c9 0x22e097808b0912))) (q (q (w 0x2c64a280110511 0x8fc0c542218122 0x1224059849302be 0xec44a28a790256) (w 0x72c0ec805b0756 0x148443f84850e2e 0x7dc3288c8100be 0x22c2488005164a)) (q (w 0x4bc008813d0442 0xb5a02dc0910ef2 0x44097805b068e 0x16e04883ab128a) (w 0x13ec24880490f4d 0x143bc805b0cfe 0x251414440498122 0x16e0088091025e))))))) (q (q (q (q (q (q (w 0x4bc04880e50911 0x17c290887e8117 0x85c095806280bf 0x1944640805f0b8e) (w 0xeac09e81db07d6 0x144a28049160e 0x244097849118f6 0x98c0b440058022)) (q (w 0x29641004005800a 0x19445f181a10093 0x17e048812f0922 0x1402f805b0115) (w 0x2c43758200800b 0x19444a2848114b2 0x24c202dc0110922 0x16c244405f8a8e))) (q (q (w 0xeac123836680b7 0x57c24484ad0926 0x31ec00f8acf0bd6 0x2514008800500b6) (w 0x343a002c12f011e 0x27f4015405b850e 0x23dc40d80ef11ee 0x3dc09789d68057)) (q (w 0x7c421815b02b2 0xa8456e80750986 0x18e01588f7077e 0xac03181770091) (w 0x1364156402b914e 0x18e07884270566 0x2702045c6f106d1 0x1daa047c01f0126)))) (q (q (q (w 0x14c15e409186de 0x87c34f40b18576 0x21c04b87e48167 0x4ae6838a6081cb) (w 0x28844c2898314c1 0x72e30b866882d3 0xa020ecc2d9003d 0x3dc11a41f787ca)) (q (w 0x14b43118362842f 0x76c0a742218a62 0xaa211ac197096a 0x126c08e89cf163e) (w 0x9f40f481b30716 0x91433f82e8848f 0x884531852d03a6 0x66c12383010616))) (q (q (w 0x8865088235032e 0x275c2f982cb04a1 0x160446685331986 0xea123c19b0aea) (w 0x28ec07483c104be 0xee2998721012e 0x17cc21689510935 0x91c101800913ae)) (q (w 0x188c29988cd0076 0x8f4531852d0cfe 0x65c180819b0442 0x27ac33f81c88077) (w 0xc040cd803b040a 0x8d40cb8891032e 0x66c4f582048077 0x72432b82048393))))) (q (q (q (q (w 0x65c4f888aa8393 0x6940e942058392 0xb242eb41a58406 0x124408e81290e46) (w 0x692110c1e90407 0xec0e480750cae 0xb4c39141a58442 0x88608e81290bae)) (q (w 0xa641d88add1375 0x17446288cd0b9a 0x1d44561872305c2 0x18432b8493094e) (w 0x884248848903b6 0x28344eb84150e76 0x1c74102839303d2 0x1760cb803b034a))) (q (q (w 0x122429180730981 0x275c1708221118a 0x195c32887511586 0xc3c0f481db00c2) (w 0x1c741028393061a 0x1740cb803b0392 0x104201dc1e90406 0xea02ec8150cc6)) (q (w 0x1c341794061802a 0x65e28985da80e7 0x9b42a481ab059d 0x662498018834b) (w 0xb1416381cd04c1 0x6ae17785f90546 0x175c0f581ef0081 0x72624286ad057a)))) (q (q (q (w 0x16f20f5c1b30551 0xcec0cf420384f2 0x6be0d788fe840b 0x241a067c469019d) (w 0x185a110c7f902e6 0x8d604286690206 0xa404280cf0395 0x33e0af810302ae)) (q (w 0x33c08984690469 0xa6014810302be 0x33e3f7817311f9 0x40c0af802902b5) (w 0x40c3158c408053 0x72e08184388227 0x13a202cc00b00b1 0x8c40f486570f8a))) (q (q (w 0x1bbc02c842b166e 0xc7403a815f090a 0x35e202cc1450016 0x2cdc049801f00ea) (w 0x119400584cb0856 0x7c02c84850dde 0x57c01981cb0126 0x44c0148085028a)) (q (w 0xa6081815f02b6 0x1222019c1d3003d 0x12bc01b4059894e 0x57c27384eb0942) (w 0x2f3418e408580f2 0x3f402c8079010a 0x178202cc15f02ae 0x1c8c06686210592)))))) (q (q (q (q (q (w 0x47409781290336 0x57c685802900b2 0x5c4566815680b3 0x57c685802913b2) (w 0x57c4da407980b2 0x57c5678144810b 0x1e602c8079010a 0x4bc0948c751641)) (q (w 0x57c685805900f2 0x29642f040298052 0x1e63c5801e80b3 0x24f2042c255026d) (w 0x34390401b8036 0x40e1ef81f681fb 0x10b2089c269003d 0x151c4eb412f8c52))) (q (q (w 0xa4237870d015a 0x5e421f8a050342 0x72e2d084f68343 0x74e31a8a4b0935) (w 0x132409a85290221 0x1bb4272411182be 0x188c24c88ee826b 0xfc2f741f78c56)) (q (w 0xa2c22e403f86ca 0x5be0b787a30c06 0x17c42f98b611261 0x144c27842318926) (w 0x1bcc3b1874f108a 0x10ea11ac19f0d4a 0x3ac289892103ee 0x9dc15282a30bb6)))) (q (q (q (w 0x8c421681d1046a 0x11bc3d4890d10be 0x121437f84b90df2 0x112447784510882) (w 0x24aa0fbc20b0586 0x10b429985b70b9e 0x2112118c3b10492 0x248211ac4850dfe)) (q (w 0x98446e81bd0f26 0x73414683c50766 0x18c42fb82f7046a 0x82c0fb823f0462) (w 0x114417988ef0402 0x1c34486885f0892 0x7de220846f0f52 0x14e02980550209))) (q (q (w 0x30ca00cc0190879 0x145447e40558762 0xec41248bac8463 0x2fe2a480be846b) (w 0x8f600a803b0afd 0x14f2123c6cb02e9 0x5fa131c3c305ba 0xfec09b417f84d2)) (q (w 0x2a8c20f88e284ef 0xa1e24583088503 0x49e27a81270ec5 0x9ba144c5c31231) (w 0x14f41c6857b034e 0x166c32785890522 0xbc40338d2e834f 0x69c16182dd05be))))) (q (q (q (q (w 0x9f40d54067919a 0x31e46880c6834f 0x8620d5c54711c9 0x974143421986a6) (w 0x35d2137c2c7058a 0xc643d7428b8762 0xa660078822851b 0x12d427180d70205)) (q (w 0xa0449a40d787ca 0x24740d34103883e 0x1c120d3c8a710de 0xbba140c5030a0a) (w 0x13b41e7426f84de 0x419e81c28543 0x1d5434f87430db2 0x1c34210825904ba))) (q (q (w 0x620a874b08de 0x70e0c683b510c5 0x2a8c22b84510285 0xa9614083bd0b26) (w 0x9f42fc86a704dd 0x248c484885b113a 0x126c4e7846f0e1a 0x7b42c5856a84df)) (q (w 0x15ac1fb810483db 0x1e143d282eb056e 0x2a4c16282c70d4a 0x73402d42ad8936) (w 0x8041fe82ad03a2 0x110427f405b89de 0x14ec12d85ef0ff2 0x614106425b91a2)))) (q (q (q (w 0x2e1c5bb418587b6 0x5340868187095e 0x1494416410d8976 0x254c20c414d93ca) (w 0x97c2cf418785de 0x1a943d2839a841b 0x16ec1048336855b 0x242cd82690522)) (q (w 0x166c34c85648413 0x5fe0bf801e8523 0xd2159c3f30521 0x107a01acaa30926) (w 0x141422c42bd9952 0xe5c15942cf8a0e 0x321404542b383b6 0x2d42cd828d0446))) (q (q (w 0x8c22683548117 0x17fc09742238052 0x31e063881a825f 0x166c0f085270655) (w 0xa3630982d683c3 0x10ea169c25d05e5 0x7e216bc6b907a2 0x7e620083b9086e)) (q (w 0x24a216cc3f11261 0x334c33842dd89f2 0xb7e2ed85f1132a 0x64c42f861f10dd) (w 0xd1415742e1831e 0x9a62a4826905aa 0xce216ac99f11c5 0xba6181830b0602)))))))) (q (q (q (q (q (q (q (w 0x6be4c68111035d 0xbae2748b8707e9 0x2c92088c11111fd 0x49a180c3af1932) (w 0x131414941278326 0xc2605484108327 0x236c47182d505f5 0x4411e42d591be)) (q (w 0x90c35a423d8016 0x25c0a0407f80fe 0x260c0958a7c8487 0x2982095c9b9012e) (w 0x10d217dc98303f6 0x8e611c823f0e5e 0x2a8c191828106f1 0x8fe2238443077a))) (q (q (w 0x190a187c8430e81 0xd218ec625086e 0xc3a19bc415138a 0x11b4393430f83f6) (w 0x1d7c57e8581095a 0x12e459c862109da 0x351c60b8cf28673 0xd2a19dc30d0616)) (q (w 0x188401140d781ae 0xb961d382e4868b 0x17cc42281970859 0x4406e419784fa) (w 0x198c58540dd8606 0xb7e13e82de868f 0x195c42688430149 0x7bc138434b954e)))) (q (q (q (w 0xbfc19489bd024e 0x1da429a8a650d8e 0x1bfc0de86b30936 0x3cc0134271890a) (w 0x2b742cc81270142 0xe3c3f9861d0ab6 0x6f435988df0cc6 0x95c3fb40278dfe)) (q (w 0x1214013827111c6 0x126c3b484150e76 0x2860798126804f 0x137a12bc53500b9) (w 0x9c621584dd1396 0x7a0cdc19b0681 0x90400f40938126 0x916122801e8483))) (q (q (w 0x7a133c267003d 0x25c00f4087810e 0xd0653e801e812f 0x7a17ac2f5003d) (w 0x2dd400f435396f6 0xd8e4e8801e86ab 0x7a1b3c9f1003d 0x28ec00f43699086)) (q (w 0xde6587801e86df 0x7a1c6ca33003d 0x264400f438f9512 0xece112871a875f) (w 0x7a149c2250525 0x89412643b987a6 0xf066c5801e849b 0x7a09cc139003d))))) (q (q (q (q (w 0x71400f43c39446 0xf165e1801e838b 0x7521e7c2250c35 0x8942df41d5844a) (w 0xf5e371801e87a7 0x7a1f2cb25003d 0x1cac00f43f39a4a 0x996112826487eb)) (q (w 0x7a05bc0b7003d 0xf6400f41ad835a 0x8ee11d801e87b3 0x7a0fdc1fb003d) (w 0x23400f43f794c2 0x100e552801e811b 0x7a141c2250505 0x208400f40bf817e))) (q (q (w 0x5a60b4801e8833 0x7a072c0e5003d 0x90c00f437586ea 0x19e11280668487) (w 0x46a0c9c2250325 0x8e400f411b844a 0x826104801e844b 0x7a11cc30f003d)) (q (w 0xbec00f412b8256 0xc06180801e85f7 0x7a134c269003d 0x44030401f8696) (w 0xa401140118016 0x2ec016869680c3 0x2ee181823c805b 0x2862ad861d0141)))) (q (q (q (w 0x191a11ec0050255 0x2ea146c54f051a 0x3c4059430f8cae 0x37414982428697) (w 0xfe2121c4c50c9e 0x5dc0bc8aab129e 0xe3c122815b0072 0x1c343a982f30492)) (q (w 0x6cc124824487f3 0x121437f884507fa 0x5a60bb8168883b 0xbda213c0970839) (w 0x102c28387e90286 0x17d4099825f069a 0xec21a800d03be 0x10741208093010e))) (q (q (w 0x7ec12482c50176 0x30c2fc82ef04de 0x1c3432786590ac2 0x6cc23787a90f12) (w 0x121437f82a3031a 0x213400b403b84fa 0x5e0af8419078a 0x6f41e4812917b5)) (q (w 0x18419280db002e 0xa8c22e80eb0076 0x90c13e84850dfe 0x97c04387f6802f) (w 0x30c01dc3fd083a 0x2b402140db926a 0x90c00b80db0287 0x5c2628cc2802f)))))) (q (q (q (q (q (w 0x6f429a81d2802f 0x193c06e814081b7 0xb1415641d3812e 0x8043d4825d04b2) (w 0x317a0efc46f0bf2 0xc54141808902f2 0x8a120c6a707a6 0x1c544e280b5057a)) (q (w 0x2540a0424392fa 0x90c00680050e42 0x74c32780dd002e 0x27a4145859e81bb) (w 0x240413c894b04aa 0xcb206ec1d301ba 0x1e843948603080e 0xb140a0c6cf0d62))) (q (q (w 0x150419e885b058e 0x140c22483430a7e 0x344c287208487 0x120c3a5870d0486) (w 0xe4c20a846f0bde 0x15c030844902be 0x25fc2ee425d82e2 0x19a429a81bd0112)) (q (w 0xf2a145c0ad0792 0x184224828b015a 0xb24209876e8517 0x2b4276882d0a32) (w 0x9e44a582550526 0x37414588fd1202 0x189c49a40dd83a6 0x85c29787408517)))) (q (q (q (w 0x5c437d808900ae 0x57c01486910086 0x37448281d30516 0xac4065802281bb) (w 0xb240c342ad802e 0x2c8463e8bbd029a 0x8343f4414d86c6 0x2ef41844187886a)) (q (w 0x532106c8e71016 0x61c10680871132 0x252c06588e70646 0x2ec15688fd11aa) (w 0x5c06e81fb0c9e 0x11bc1fc8314829b 0x3439080931202 0x17a20a6c1fb029a))) (q (q (w 0xd8a0c3c369109a 0xda442682ad811a 0xbde0af817100ae 0x3dc0ab83c50249) (w 0xc8c106836913b2 0x23f448088d51296 0x57c014806105ee 0x2ec0fd80dd029a)) (q (w 0xcdc471414d8c9e 0x5c06e8935120a 0x136c02b420d829a 0x1a440218171010e) (w 0x5360a68905041a 0x8360a680dd0185 0x18143e3840d0705 0x14fc19e8243058e))))) (q (q (q (q (w 0x1acc05042f78892 0x248c1cc88df0506 0x1e2437f876905ee 0x17bc241874b0e1a) (w 0x105423784850936 0x18432c80a18892 0x5c06e814d041a 0x36c48042f78ac2)) (q (w 0x18417b80db91fa 0x156a106c14d041a 0x1bfc3b486b3024e 0x1d02093c4850936) (w 0x12c4094839f0dea 0x18f402b8075042e 0x184348804302e2 0xef412a80c302be))) (q (q (w 0x24144718935124e 0x37606e814d041a 0x374045c0bb0115 0x68a0a6c0170c9e) (w 0x11202ac44900aa 0x12b429e8297027e 0xc140e280fb090e 0x1d463e8cc313b2)) (q (w 0x8c23f80bb15ba 0x4fe3278681072e 0x3642998761165d 0xec41db89a51866) (w 0xc8c208880b027e 0x23e447e88d50fd2 0x1d144a389c500aa 0x82438687150e66)))) (q (q (q (w 0x166c2b0814d01ce 0xe5c01181fb0176 0x5c32780dd0d02 0x1b0436b82ac81b3) (w 0x5c402b83d706d2 0x2134046413f82be 0x149c0bf81450dd6 0x2ec2cd80d902be)) (q (w 0x36600b864f01ba 0xc62045c64f0115 0x6041b9829d008a 0x71407d813913e6) (w 0xd9459f80df0126 0x149c0bf87f7077e 0x241409f808b11c6 0xe5c011847f01b2))) (q (q (w 0x2400b81fb0d02 0x193c06e80bb0b36 0xacc1958290808b 0x193c05d859b0a4e) (w 0x37400b80d9872e 0x23f42ad88d481bf 0x37c011805501f7 0x1c544a389c5029a)) (q (w 0x13b42cd80e70e1a 0x15606e80451986 0x1da42ad80d90045 0x249c04588e30936) (w 0x330c276801700aa 0xdaa02ac0dd008a 0x14cc66289a50926 0x112424185ef0be2))))))) (q (q (q (q (q (q (w 0x22c3b480fa8117 0x330c276814d0936 0x15403080dd008a 0x98c0f08d2e808b) (w 0x15402286910086 0x5c06e80090176 0x131453a40178c9e 0xf7c3074045802e)) (q (w 0x1c544e282bc80ab 0x15401182b105f2 0x241a022c017008a 0x5c022805587e2) (w 0x5c411885ee808b 0x15c59e82a7085e 0xbec0ad836901d6 0x184014815f012e))) (q (q (w 0x10543a584850dfe 0x1bd408e81c88117 0x3414180a501e6 0x1ed419e8b37049e) (w 0x170c1ef825d0596 0x5c4224805700da 0x1bec19d806102be 0x11bc3d4870d0052)) (q (w 0x18404580db0116 0x61a045c045002e 0x3cc07040a583f6 0xa0c0cf86b30c3a) (w 0x218c491839911be 0x17fc19e824b049e 0x29405082cb0f6a 0x15c03684830b86)))) (q (q (q (w 0x57c2b081710892 0x1c3400b804500c2 0x121437f846f0f52 0x17fc01740a18116) (w 0x329416585fd014b 0x252c48386610446 0x214c47c890111aa 0x1c343c487a90142)) (q (w 0x22c00b804508de 0x22e1f8893c808b 0x8e2050c33d02d1 0x307c03a8217067a) (w 0x5ac41d80a111c6 0x22c0af80610d22 0xb2c386873b081e 0x24f4493846f082a))) (q (q (w 0x5c0228905126a 0x28601c8352808b 0xa9c075838d01da 0x29641e182450366) (w 0x121410082490dfe 0x25c1b380170bf2 0x1d8c27a8b0a81b3 0xeb43528845063e)) (q (w 0x93c37f8769058a 0x8041f080890496 0x1fe42fc84850936 0x24744948381037a) (w 0x158406c83f110de 0xd2206cc045002e 0xac502860d02ee 0x10740d3808f077e))))) (q (q (q (q (w 0x121437f846f0e1a 0x9142208b2281b7 0x344c04781990c1a 0x4041cb81a1000e) (w 0x14ec130400791a2 0x1c011802b0dc2 0x1ea452c82c501b6 0x11bc10082490416)) (q (w 0x247447289290bf2 0x36402285b110de 0x1e1f881fb002e 0xa8c01180f30081) (w 0x18740de81a1054e 0x6ac48e89290ff2 0x1c3437f8a590596 0x1214100824b049e))) (q (q (w 0x1c1c085f908de 0xc02003c0d9002e 0x152032c13d00ca 0x542003c017000e) (w 0x47415c815500ea 0x4403c8294811f 0x3760fd80d9827e 0x23c08b82b70391)) (q (w 0xa8c15380eb01e6 0x12142f786ff0a76 0x57c48e8929037a 0x23c0e440df80c2) (w 0xa9c07580f301f7 0x121437f81bd0546 0x135a080c421049e 0x6c4624834f0de6)))) (q (q (q (w 0x17fc125810110b6 0x10843a585030bfa 0x10542f784550906 0x37c09cc2cb0892) (w 0x11240af85b1002e 0x11400380dd00c2 0x4f636b866881bf 0x57c1b483d713b2)) (q (w 0xe41d4413f9166 0x235412280ed07c2 0x1e408980870782 0x5141c38b3d06b2) (w 0x57c0fd813f064a 0x23f445980610052 0x23f448382cb0202 0x57c03080df11f2))) (q (q (w 0x1e0228017000e 0x241406e80170115 0x3ea01cc045000e 0xa8c07580f3049e) (w 0x121437f82a70842 0x1e60af8061008b 0xb2c01c8d6707e2 0x1c48c893d124e)) (q (w 0x5e5068007802e 0x1fe40ef80870839 0x151c437891d1a46 0x5c17c85f904be) (w 0x52201cc46f0e1a 0x3e4238809b00de 0x2344494825b04c2 0x151c162886f123a)))))) (q (q (q (q (q (w 0x2964105817b0622 0x17e410082490586 0x7ec01c85b10772 0x11bc3868017000e) (w 0x342037c6a70073 0x2344045c7f901f2 0x92452c817b0a8e 0xbe41c085f90402)) (q (w 0x11bc386803900de 0xeaa01cc017000e 0x2a2037c3dd012e 0x26e1918411089e) (w 0x206a054c3690e41 0x1bfc54988ed032e 0x126c03684630f52 0x7c13e846f090a))) (q (q (w 0xe4030802902be 0xde401b40d1802e 0x329405240dd8cde 0x1114283881b0596) (w 0x95c2fa81330136 0x11bc3d487890e1a 0xbf420a874b00ba 0x204dc49b0ed2)) (q (w 0xb2c077811f025e 0x26c48489291022 0xb5402e822305fa 0x1ee437f874b0ed2) (w 0x105424d870d0f52 0x7c06e846f090a 0xe4030815f000e 0x618780d1002e)))) (q (q (q (w 0xfbc08980870171 0x2bb40b2803700e2 0x195c114868115b2 0xee40fd802902be) (w 0xc3c00380390002 0x108c58e89288003 0x211413e8ac5037a 0x2a4c24286ff00da)) (q (w 0xadc117401f8936 0xa8c3778b370842 0x17624286ff037a 0xadc093833d11bd) (w 0x17ac047811703de 0xa9c07580f300ba 0x57c00381bd0546 0x121437f846f0e1a))) (q (q (w 0x5c0008561003e 0x24a200fc03900c2 0x1c3400f892305c6 0x7e000801708de) (w 0x1bfc02ec1bd1089 0x402036c001090a 0x8a40b2880d14b2 0x2ec24286ff00d6)) (q (w 0x57c003806d07be 0x400b803900c2 0xfbc3f7406d803e 0x22f412482530946) (w 0x1c649482cb0842 0x5c01c815f00da 0x6003801f0002 0x1fda00fc03b1269))))) (q (q (q (q (w 0x97c2aa80bd095e 0x8041fe883b0586 0x11bc38688cd0c12 0x2b7200fc935003e) (w 0x11041d8835918c2 0x74c15f855511c6 0x7c0af80610086 0x105439d8927000e)) (q (w 0x434013401f8002 0x16045c585570636 0x155425d83b107c6 0xbcc0308043057e) (w 0x1584327801f04aa 0x24d449388cd000e 0x423787890e1a 0x34c1c78740803f))) (q (q (w 0x97c3fb83af07ea 0x24d40fd87b50492 0xb2c19e846f0e1a 0x11bc386801f127a) (w 0x7e0008935000e 0xfbc56e809d0fed 0x233412484a30762 0x1cec3da806102be)) (q (w 0x238c23784150e1a 0x5c49e83f100de 0x7c0008927000e 0x146c299845e802f) (w 0x330c27684c50a32 0x16c446685610bc6 0x1e42a34027924e 0x1da4013893d0596)))) (q (q (q (w 0x359c237849b0e1a 0x44938919002e 0xf52000c007003e 0x331a003c5a30062) (w 0xe9c0fc40178c4a 0x16341c281ca803f 0x8ac2ea80e4804f 0x2b14422841d04be)) (q (w 0x1cec24286ff07fa 0x184438e4031882a 0xd8c1b780e900ea 0x5dc1b4861701ee) (w 0x8c01883a68073 0x24c20e40318c4a 0xc401dc00d0e42 0xc600083a703f6))) (q (q (w 0xfb40c580391015 0x74c018890103f6 0x11bc242870d0dfe 0x189401183a70176) (w 0xc6000864f0d02 0x56c021c0eb0c71 0x1a041d3809700db 0xc40af80010c9e)) (q (w 0xe41e2866880df 0xda4156800d01ee 0x7641c3407982be 0x2ec0378079028a) (w 0x1a04312802303f6 0xc40af80010c9e 0x193c05d80b48063 0x2c2c04a897e80df))))))))) (q (q (q (q (q (q (q (q (w 0x189c00689230e42 0x1dc276806f0df6 0xc424d87690326 0x14042ed406f8002) (w 0xe6442240798a0e 0x23e24286ff0c4e 0x189c04ac3471245 0x53c276801f0046)) (q (w 0x1bc04783a700ee 0xc424d87690c9e 0x64c018401f8002 0x123c10d805680df) (w 0xbfa04dc0610c0e 0x123c003409d837a 0x23f41e4817100ae 0x13b404d8533013a))) (q (q (w 0x2ec0378077004e 0xa4018864f0002 0x5cc03f4027803e 0x212c194804f0d66) (w 0x2c2c2cc878111aa 0x1bfc37781bd0ab6 0x18424d8769090a 0x13dc23e8494809f)) (q (w 0x181402b8581000e 0x23f41e488db02e2 0x11bc3c48255009e 0x13b432783a7029e) (w 0x13b404a800100ee 0x184013806f00ee 0xc424d8769003e 0x5c00040078002)))) (q (q (q (w 0x1f5401c87d6802f 0x107412f80ef010e 0x1c341fe8ac50c12 0x7ec24286ff08de) (w 0xea00fc64f0176 0x5c011801f03f6 0x16042bc4017884e 0xe2c17381e908a6)) (q (w 0x3ac5ed811d0bc2 0x7e37f83b1158a 0x3f4049886507b1 0x12143c481fb003e) (w 0x5c0af848d08de 0x193c05d80070002 0x5e000864f0666 0x189c18a401f8326))) (q (q (w 0x12ec1b0848d02be 0xcfc0d481610c0e 0xe9c200814f079a 0x193c0038017003e) (w 0x1e2628a750002 0x5640a280f70119 0x2f6a00bc3c102ae 0xd4472401f81d6)) (q (w 0x19bc52c8064804f 0xc624286ad012e 0xd61ef83330001 0x2f041dd4007800e) (w 0xc432780bb0726 0x1c2628293098a 0x14f2018c0350002 0x99c28482c30c2a))))) (q (q (q (q (w 0xe240f4832f0576 0x2ec2ca859b0aee 0xfc447240358cae 0x206c0be83d68073) (w 0xac68e87f908d6 0xe41f889071252 0x1054356874b006a 0x195c05d84c5090a)) (q (w 0x413e8cbf0046 0x15a015c031000e 0x1bfc06c813f07da 0x7ec0158061090a) (w 0x164440d402b800e 0xc362403189c2 0x2c407880f30246 0x1214356845d0b72))) (q (q (w 0x401582e48007 0xae00082e50326 0x81c01cc17b0091 0x9f401a83f111a2) (w 0xac00084850d5a 0xb940c98007098a 0x2ec10340358002 0xac01a815f0cae)) (q (w 0x66a000c001000e 0x5ec1ba83f3140a 0xa1a003c62b05d2 0xb1c16281cd031a) (w 0x1bfc10083fd108a 0x126c5498079090a 0xd6288802b84fa 0x494156403b8002)))) (q (q (q (w 0x7c1b48355078a 0x117402b81b301d6 0x1840af84630546 0xec13e84850dfe) (w 0xe541ed84e6809f 0x47401b85b914b2 0x1174075801f075e 0xec0fe827d02be)) (q (w 0x19fc174403b809e 0x13e000803b0176 0x6b41b486d713ad 0x84c64a406582ee) (w 0x55c20c810a80df 0x1fe1f980eb01de 0x24e41e81670ff1 0x1c5c05b824905d9))) (q (q (w 0xb2c2998250812b 0x23442c086650be6 0x2334661857d0cfe 0xec18180110176) (w 0xb4201dc001009e 0xc52027c901166e 0xec353804f0342 0x24dc0568314809f)) (q (w 0x1a9c0278bf9192a 0x13e01d828b0076 0x193c15f84bf0aa9 0x11bc18a870d05f2) (w 0xafc0c280a68137 0xbe204ec6a7062a 0x8c04e893700de 0x9f401d86a70136)))))) (q (q (q (q (q (w 0x13e01d828b009e 0xe2c173822d0465 0x6345ed811d0b72 0x3ac078884500f2) (w 0x126c22e86ff1526 0x1be13e8061090a 0x1bfc35681890f69 0xea04dc2cb0e2e)) (q (w 0x13e027809d80de 0x5740df82190c6d 0x21bc3fc81a10046 0x27bc1258a59120e) (w 0x17e407382ef0a8e 0x1c342d8803b0a22 0x296000846f0f52 0x19c053c6091075))) (q (q (w 0x24f2033c46f0e1a 0x19e03380b18a8e 0x4237870d014a 0x22a052c04f0076) (w 0x27bc1248a590072 0x17e407382ef0a8e 0x294237870d00ce 0x13e027803b0002)) (q (w 0x19e07981bb0551 0x46a027c09d009d 0xec02780bb0cfe 0x12d4663403b8002) (w 0xec06b803b0002 0xa34324403b8002 0xea027c623091e 0xe32000c0011492)))) (q (q (q (w 0xaac15a403b825a 0x9b4247837d0fb6 0x2765e282048117 0x3ac01d80a107ed) (w 0x1401981b30552 0x9f400084850dfe 0xa94490403b812e 0x23fc495892f11ba)) (q (w 0x28623787890ea6 0x8a052c65105bd 0x29205ac2250206 0x249a052c49b1526) (w 0x2d40c540b784de 0x13bc05284930962 0x1d4c38680a1016e 0x401d865908de))) (q (q (w 0x20d40bc81348143 0xf1c1fe86090372 0x110411f80230c4a 0x24ac46e892103ba) (w 0x1e243a9870d11fe 0x2de20a873b08de 0xc7401184231589 0x17c4249843d0882)) (q (w 0x1bfc2ef85db014a 0x126c549827d090a 0x2e4277802a8173 0x294258818a8173) (w 0x28405b80b90276 0xec000846f0e1a 0x96416280b28077 0x8040c681c1018a))))) (q (q (q (q (w 0x1bfc4228ac507fa 0x2a4c13e8079090a 0x11bc38682d30936 0x4a402c40918122) (w 0x3ac0f54059823a 0x25c002838d0066 0x2ce404840058002 0x2a4c27785df0972)) (q (w 0x272019c27d0936 0x7b42c185b50bf6 0x13bc2ed803311ca 0x1e425c8b390f12) (w 0xb4c24d8a9304fa 0xb84015846f0e1a 0x11bc38682f905b2 0x16424286ff000a))) (q (q (w 0xce000803b04fa 0x65448389490535 0xec00080590066 0x2ab4046806c8067) (w 0x1b201dc15f0ca2 0x16400b406d82be 0xee0af803b002f 0x25e50680338066)) (q (w 0x121437f80590009 0x1fba002c09704fa 0x239204ec92906be 0x177c25c8b390122) (w 0x9f424d8a9309de 0xfd416c809d07e2 0x25c002803300b2 0x1c3404b82f90002)))) (q (q (q (w 0x16400f400588de 0x7e24286ff158a 0x24aa002c005012e 0x23c00240338c4e) (w 0x1bfc02e8920811f 0x2460028001090a 0x25e03480c90c71 0x16002808f0122)) (q (w 0x9f40f8805d05b9 0x23e1e287e880bb 0x512002c0350009 0x21c0af808d027a) (w 0x140368a0d011b 0x5e0af801680db 0x16036801f0009 0x20da00fc18f0385))) (q (q (w 0x47416486270a4a 0x9f401980690306 0x24da019c001000a 0xb640f884f912fa) (w 0x11bc386827d0066 0x2ca019c001000a 0xb1416380f1036a 0x60c0268639076a)) (q (w 0x4440d781f100d2 0x126c54980790dde 0x121437f827d00ce 0x283412a80610002) (w 0x13404b892a809b 0x1424286ef003e 0x35ea026c0330002 0x134000846f0e1a))))))) (q (q (q (q (q (q (w 0xd440028033012e 0x121437f86ad0066 0xce03b8005800a 0x3ac026cb430681) (w 0x1b629a81de80cf 0x217c1bb81df125d 0x1f640364091921a 0x17e412f87ef0fd6)) (q (w 0x143af834480db 0x5e40c5409d8002 0x11bc38682b100da 0x97c179406d800a) (w 0x20ea050c1310d3a 0x1b4050800f801e 0x4237870d047a 0x23e44a581de80db))) (q (q (w 0x2d2050c2b110a6 0x1b405089050eca 0x141ff8659013a 0x1882036c46f0ea6) (w 0x276000875f000a 0x2861bf840d062d 0x107c0d186e10906 0xb1404e802317f2)) (q (w 0x24d42fc82ef0416 0x1b443189231202 0x11bc3d487530e1a 0x24412a811880db) (w 0x1bbc32c80050d4e 0x2460368001090a 0x24449a82410185 0x1bfc026406d80da)))) (q (q (q (w 0x56c0758001090a 0x1360af808d02b2 0xfcc054409180da 0x1f1c2c08114814b) (w 0x17c412182c30c0a 0x1b842248483067a 0x1412a82030232 0x1ea43c4870d0cb2)) (q (w 0x1d2c24286ef08de 0x2440f88061082a 0x2a6000806d0222 0x2ce08082e70da5) (w 0x24405489111246 0x1b40af80610222 0x151400084850dde 0x1512036c00507fe))) (q (q (w 0x141ff8091800a 0x15b41b681628153 0x3c403e40b583e2 0x5bc0e3898d016f) (w 0x103405a85850b66 0x1bbc2f784830a7e 0x2d625c8b39090a 0xa24241853f0281)) (q (w 0x11bc3d484490dc2 0x83a05cc4150e96 0x13cc57e856f00a2 0x2e447c86a50ec6) (w 0x9544c684b91672 0x1bbc0f883b5036a 0xcf416382c5090a 0x1f1a05cc46f0e1a))))) (q (q (q (q (w 0x1e242248281016a 0x3405240b588de 0xcc413981e2814b 0x1214356802905ce) (w 0x1a7c05b845c8177 0x2a43af40b78082 0x1b6000806d0066 0x151c48e8d2303bd)) (q (w 0xbe417080050036 0x2a6000846f0e1a 0x76c04840c380da 0xbe2048c0c3000a) (w 0x30e237870d0c4e 0x2340ad806702b1 0x121437f815f018b 0x312064c0010122))) (q (q (w 0x24a2062c15f0002 0x6c1a18255026e 0x4e449a40d18002 0x105a068c0d1126e) (w 0x57c06889011296 0x11bc3c4809100c2 0x346000806d0192 0x95409b80b50171)) (q (w 0x1bbc00f80610036 0x344288816b090a 0x1b400081110192 0xb3205ac091000a) (w 0x6c402980e1069e 0x174c624827b099a 0x1b84204824b049e 0x4dc16580a309f2)))) (q (q (q (w 0x244449b893517f2 0x7c40308029016a 0x1ab43d484150e96 0x11bc0688511003e) (w 0x121437780910222 0x246064800100da 0x2164808085120d 0x24603680c90122)) (q (w 0x12f4255847501c5 0x1fe412f82f0816b 0x2e60bb817d14b2 0x31341898405046d) (w 0x206c4fe858f0aba 0xc601180b90062 0x1d4c386823d013a 0x420a874b08de))) (q (q (w 0x1b449b891d10de 0x1d4c0028937004e 0x1c342a3806d08de 0x8ec018402788de) (w 0x24744378027047a 0x11bc3a9870d126e 0x1b400084150e96 0xc60d08048804f)) (q (w 0xc40118063054d 0x1fe404382450366 0x1cc551824904be 0x9c4728593077a) (w 0x10543a986ff0e76 0x247449b846f090a 0x1541f8806d10de 0xfc449b402780da)))))) (q (q (q (q (q (w 0xc431380268063 0x19441e402780da 0xfec13a800280ab 0x160c21484cf0c5a) (w 0xb2c167816b05c2 0xe030846f0f72 0x15400180a50795 0x57c0b8816b00ae)) (q (w 0x3ac04740558222 0x1ed422e82c104be 0x654483827704ea 0x15442988f91202) (w 0x156030846f0e1a 0x1d446880b50295 0xb141a5845c80c7 0x1ec2c382270082))) (q (q (w 0x6ec03188e50c0a 0x20f41da81af036a 0x247449b84310442 0x11bc3c4811103e2) (w 0x1214377801f0d5a 0x244317805500c2 0x5ac000800500da 0x18e013817100ae)) (q (w 0x3ac039c1bb054d 0x1c840258081044e 0xf2c08e800d0dea 0xb3c59b824b049e) (w 0xb2c09b80030ba6 0x57c0b8805700c6 0x11bc3dc811103e2 0x15424286ad0dfe)))) (q (q (q (w 0x1b400280910c5e 0x15404280270002 0x1b4048862f004e 0x27c001c0050002) (w 0x1b64012400d800a 0x8c34f811f0822 0x24f400382d31036 0xbe4437891d00ca)) (q (w 0xb2c16282c714b2 0x80438686ff0e96 0xc2378485082a 0x1e00680a90a22) (w 0x960bd83f30255 0x24dc14f828f0ff1 0xfc401c804911a2 0x1e003800d0006))) (q (q (w 0x9e46286a71199 0x189c59b810d106d 0x804164802705e6 0x14259846f0e1a) (w 0x30c00080070006 0xb0c1e74027800e 0x11dc16d8215039e 0xcc0a7875f0132)) (q (w 0x141d383ff0966 0x400380270006 0xc43138006804f 0x12c0fa4007804e) (w 0x3dc08e87510bae 0x1a7c1d783f50dbe 0x304412c81b9025e 0x24344988d7b0596))))) (q (q (q (q (w 0x1ee43d4870d05c2 0x7cc001402788de 0x97c123819e8063 0x1ed4608812f04b2) (w 0x4c403282cb059e 0x41c3dc87a90e1a 0x88c24e802e8067 0xb3c206825f0fae)) (q (w 0x10a4084812f0842 0xc40198a590126 0xc2648369004e 0x1c3400d82e102be) (w 0x1c23787b90f52 0x19a013c001001a 0xc1d783f5010e 0xbe00084850dfe))) (q (q (w 0xc63fc816d1035 0xbac1a684930739 0xb2c1678ad916f2 0xbc01b80250062) (w 0xa40af8003004e 0x11bc3dc801b05c2 0x6e000800d000e 0x11c124836f0e05)) (q (w 0x230445585830f6a 0x54008836711a2 0x11bc38687890036 0xdc200ac001001a) (w 0x57c21987f3014a 0x1c00a801b805e 0x960dc8d7a802b 0x92013c0650125)))) (q (q (q (w 0x124c01382cb0852 0x1c340af847b09ce 0x160c13a83fa8067 0x1c3401287b508ba) (w 0x1ee416582cf05c2 0xdc018807f08de 0x57c001802f0066 0x11bc00280150c5e)) (q (w 0x4006800700c2 0x1352001c0070036 0x10410f845d0182 0x1d8c279810500a2) (w 0x740da86a50d3e 0x28dc369898d076a 0x35ec16282c7123a 0x1412a833d0f6a))) (q (q (w 0x1bbc00f846f0e1a 0xc000800d090a 0x6e0798072802b 0x1b5427980530082) (w 0x174c125824f1876 0x4dc05184f90202 0x24dc49589970596 0x57c00280151222)) (q (w 0x1bbc00f86ad0dfe 0x1c030800d090a 0x14aa001c0030002 0xb41d440058156) (w 0x3d2003cd6907c2 0x1a7c01f86bb0892 0x8042fc82c70492 0x121437f82a30042)))))))) (q (q (q (q (q (q (w 0x36001827d08ba 0x560d982490805 0x7e00082a30bf2 0x24bc435805b124d) (w 0x2432c85b1003e 0x12e459c84850dfe 0x9f424d8a9300f2 0xec01a80030002)) (q (w 0x112401f401f941a 0x17e438682490316 0x3c011800308de 0x3e00f80cb015a) (w 0x56c0ac8a1305e9 0x3c0af8545011a 0xffc00180090002 0x32007ca0d003e))) (q (q (w 0x1a4417881d0182 0x116c16482c5158a 0x2b40c5803f03ee 0x11bc38682010002) (w 0x92400184850dfe 0x3600785f9049e 0xffc00c84490689 0x1a00fc0010ebe)) (q (w 0x6840bc80078112 0x3c1c0801f0fd2 0x342fc82490006 0x662248018803f) (w 0x30ec57986b300f9 0x23e447f827911aa 0x1884011801910a6 0x17e4000875f003e)))) (q (q (q (w 0xb1424286ff0dde 0x804007800d07fe 0xd5c6328afc803f 0x152c20d85cf0fe2) (w 0x53c0f3850d0b02 0x405e801f096a 0x12e459c800f0702 0x80416185f90492)) (q (w 0x7e00683ff0006 0x53c16483391069 0x62c00c8023072e 0x1c3400683ff003e) (w 0xc000846f0402 0x474254400d801e 0x2b405340198836 0x36006846f0e1a))) (q (q (w 0x1c06787eb0201 0x57c210824904a6 0x1c72003c0610052 0x85c1ae83350106) (w 0x1d41f083a90a1a 0x164406788bd1022 0x2f410186d3131a 0x57c00382c305ce)) (q (w 0x7c41ff84850dde 0x34088800300de 0x108200fc00f0002 0x40447e40218176) (w 0x57c010844911f2 0x2da010c11100c2 0x7600e807b036a 0x16f442d890911b6))))) (q (q (q (q (w 0xb1c16286d3131a 0x1bbc030802105ce 0x8608881f1090a 0x7c17386d314b9) (w 0x1bc1ff8021000e 0x44400184850dde 0x1e0078001001a 0x60c57e82730541)) (q (w 0x19d427e82c30b02 0x11240f1401f87fe 0x1b2c22781748043 0x8447c819f0176) (w 0x93c0c8827304ea 0x10840c182530496 0x8608880610052 0x6cc2a580050079))) (q (q (w 0xb9c05e85bd0a1a 0x2ce409880210586 0xffc08881f10972 0x92400c4005896a) (w 0x6608884210ba6 0x16f4417881d0039 0xb1c16482c5131a 0x9fc1d2801905ce)) (q (w 0x12d40a780050cd2 0x1c0f8806f07fe 0x1214377811100c2 0x3c000800d0006) (w 0x16506800d0286 0x75c02783d1064d 0xecc13285a501fe 0x1e2a480af03aa)))) (q (q (q (w 0x361b2823507f9 0x4422801507f9 0xc24286ff0012 0x14000875f00ee) (w 0xfac0a980ae801f 0x400781ff0a92 0x1400184850dfe 0x6f40568832801f)) (q (w 0x11bc38688450c12 0x1dc00784850dfe 0x5600280010ebe 0x92400f841b0929) (w 0xff447f818b0fd2 0x181c2208381001a 0x152400383eb0802 0x3c00a8623043a))) (q (q (w 0x11bc25c870d1672 0x1400185b10002 0xcfc04580d4800f 0x188c10e85490f1e) (w 0x242d88007002a 0xea003c0050006 0x1e506800700de 0x14000875f00ee)) (q (w 0x1400381fe800b 0x36c21388e4800b 0x29644838929127a 0xc2d882010596) (w 0x1c3402f805d000a 0x1424286ff08de 0x21bc02d40078002 0x11bc38685470056)))))) (q (q (q (q (w 0x9f403c84b91672 0x16c416c849b1526 0x18bc00080050006 0x26c4984007800e) (w 0x121437f800700ba 0x5c003c001000a 0x121437f805d000a 0x40038111000a)) (q (w 0x9c42318022800f 0x29644688039018e 0x1400182010596 0x1e003800984fa) (w 0x1402c804302ad 0xc2003c00702be 0x59452c400f804e 0x28421e401585de))) (q (q (w 0x27b432585ef0c1a 0xb1c52c82c500ca 0x241c494893d05de 0x11bc3d4870d10de) (w 0x11bc3868547000a 0x5200cc0070242 0x14237870d000e 0x136c40d40158032)) (q (w 0xbbc035807514b2 0x121437f892902a2 0x11bc386805f03e2 0x18840118015000a) (w 0x151c00380010ebe 0x40200ac46f0e1a 0x5200cc06102be 0x2cc494401d809a)))) (q (q (w 0x7e030815f123a 0x13cc0b580530245 0x6436a86c311fa 0x174c0c8827b1876) (w 0xb3c09b84f90146 0x740f8801f0596 0x11bc3dc80070222 0x1424286ad0dde)) (w 0xcc0150002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925175),(1,1966135),(2,2072631),(3,15435980855),(4,123702776094752),(6,9187564043217656283168),(7,1134986279256440865),(8,1597611),(9,74357498236005668575912142),(10,15435489312),(11,9298167882691754967073),(12,15436873783),(13,1396163716932034567),(15,747791954541066186764828663841),(17,1753174),(20,1761313),(26,1040394739532546080),(34,396171946100917425567500197926),(41,58830448975883),(43,123155503128600),(47,1441290434928001056),(48,704545),(50,1134993428028817454),(52,517972784711065626),(55,63225609969697),(56,76171219002316786101960751),(69,9187564043224837619865),(74,1950121864597004334),(75,517972784711065633),(81,1414199006162493482),(86,2072733),(88,1441290435867639840),(95,9187564043225038725166),(98,1396239033478529057),(102,442401),(108,8892339525717347123233),(128,48360833264272146675720239),(136,128657893703713),(137,132503030603822),(141,135255433961519),(144,2039922),(155,1024048),(159,72846045462253045388001313),(162,123155504037921),(163,75264524642109967967109296),(174,9298276029016866521177),(193,58827899027503),(206,9187564043226246914162),(208,14429692049),(209,12987052816778589241376),(210,623997044508986247996522233971),(214,86321931575342),(219,277330306866190676790396420130),(242,132506252238926),(256,491552),(264,123708481486962),(270,136904701403248),(272,1135030261064368161),(275,6368924221690398223423438432845830),(294,76171514199766513923932207),(308,5111783787106089057638648363499566),(322,9187564039927376658592),(332,10469425184),(343,623997044324487282061497999474),(359,208915598712892),(363,616568497394396769846455304342),(375,21475328032),(400,623997044324473765766668763251),(429,76171514199766513923891408),(445,1450016),(456,75264524642110517722882162),(461,113652751979878864227467316),(464,1504246261309030414),(465,9187564043225575850098),(498,1035921382314131502),(501,15705333875),(510,393248),(516,206716307144792),(522,428),(528,491568),(530,75264524642109967363121304),(567,413),(578,432),(593,8892344067806392090784),(602,16577781874),(603,8892375602350840627376),(604,416),(633,194621209362531),(636,8389017642),(647,1013424278791012509),(673,13282160193960348811304),(675,21475860512),(734,26391433527334),(738,175925014822929),(745,58827899002906),(758,277330306866150144393750110242),(759,8121024600),(764,8120565792),(769,13724936101522781667380),(773,1892466),(820,123155772473377),(850,15089887040847405711394),(854,3547451),(874,3187043),(880,1693419987324903511),(887,3547439),(895,3547447),(925,3514703),(982,86321998774417),(986,21475860528),(999,623996742093032377856596476104),(1068,9298244509318174744777),(1087,9298244509318241452204),(1208,1117021358501781547),(1271,1441218404366417937),(1278,9298122867041077305433),(1324,16912711741),(1376,1121528814205984944),(1378,170432020275222),(1406,1630362445917470767),(1408,15053101674829869383732),(1436,3416427),(1556,1121528814205984976),(1565,14315123789751940145186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2393486 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3c1f781130945 0x842007c15f11a2 0x760af84a307d2 0x1c3400e82490f69) (w 0xc8c45e401d88de 0xf941d880750742 0xc3400881e50f9e 0x1c00e800b0616)) (q (w 0x18400084150e76 0x1400a8019001e 0x1e00381210006 0x243449882cb0201) (w 0xb2c16780448017 0x57c0de800b003e 0x11bc3dc807100c2 0xc0af84850dde))) (q (q (w 0x6400a8001000a 0xd43054007800e 0x3ac3d6400b800e 0x24f44f78ac50ff2) (w 0x1a41658a59023a 0x17c24286ff0402 0x4002846f0e1a 0x6dc0d140118016)) (q (w 0x6843d280230736 0xb1412787f90d4a 0x247448382c714b2 0xbbc2fc89ef10de) (w 0x144400185b10a8e 0x1ea43a9870d000e 0x44058800508de 0x2c002846f0e1a)))) (q (q (q (w 0x1fe41f7850e8023 0x24f417789ef14b2 0x2425a811b0a8e 0x1c005801110b2) (w 0x14001846f0e1a 0x25430540098002 0x31400782cb000e 0x1400484850dfe)) (q (w 0x7442de400b8006 0x2c02007c1b50bde 0x92c2f686a5060e 0x460c1842104ea) (w 0x1e942a183070c05 0xb1c16286a50eea 0x1b84204800f0022 0x21bc48e890702ba))) (q (q (w 0x3e0f8846f0f52 0x13cc029801b044d 0x64435287630023 0x92c12785d3059e) (w 0x4dc16584f90146 0x16c40f8806f001e 0x11bc3dc80070a22 0xc24286ad0dfe)) (q (w 0x2c0308029000a 0x3e00480010222 0x93c2e986d50021 0x28c04b8c3b0496) (w 0x21ac4b881370596 0x4440078919127a 0x1ab437f80070a22 0x1840008005090a))))) (q (q (q (q (w 0x842007c00b0012 0x2403784b50236 0x1c00788590016 0x260018001000a) (w 0x1a005c0bf04d1 0x3e0028017006a 0x341d1806513f9 0xff452c89070492)) (q (w 0x1c00182010a8e 0x11bc386800f0012 0x36409f400d800a 0x2c0a28669035a) (w 0x14007800d0052 0x2e0048003000e 0x171412482af0ff1 0x9341f5854707fa))) (q (q (w 0xc005846f0e1a 0x40048007000a 0xf9c0458056801b 0x241c110817104d6) (w 0x30a45608249026e 0x12e459c8afd0b02 0x934276800d0222 0x400280030016)) (q (w 0xb5a005c009000e 0x12dc2338425021e 0x8743118147034a 0xa141bd85490b62) (w 0x2410e83eb0642 0x1c00588590b62 0x360018001000a 0x340ce837b10fd)))) (q (q (w 0x242a48001000a 0x360058003000e 0xc841c883dd0025 0x57c014828506b6) (w 0x15240058859001a 0x40048623043a 0xc00380050b62 0x229a001c0cd0003)) (w 0x11bc3868547015a 0xa62001c0030002 0x18001019a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h28 h29 h32 h55 h59 h61 h79 h91 h95 h96 h101 h105 h109 h119 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2393486 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3923 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1072,Z2117,Z2989⟩,⟨⟨(R u79 Z328 79),Z4027,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1282 u91 91) u93 93),Z2271,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4137,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3589⟩,⟨(R u79 Z812 79),(R u34 Z1917 34),Z2753,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2172,(R u127 Z3045 127)⟩,⟨⟨Z372,(R Z4046 u91 91),Z372,Z372⟩,Z1337,(R u109 Z2356 109),Z3325⟩,⟨⟨(R u29 Z626 29),Z4153,(R u29 Z626 29),(R u29 Z626 29)⟩,Z1751,Z2630,Z3637⟩,⟨(R u82 Z901 82),(R Z1983 u55 55),Z2787,Z3847⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,(R (R Z1177 u95 95) u119 119),Z2223,Z3111⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2381,Z3434⟩,⟨Z719,Z1792,Z2665,Z3704⟩,⟨Z937,Z2021,Z2897,Z3877⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1205,Z2252,(R Z3201 u61 61)⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,(R (R Z1547 u93 93) u96 96),Z2476,Z3524⟩,⟨Z788,(R u98 Z1837 98),Z2700,Z3773⟩,⟨(R u82 Z1009 82),Z2047,Z2940,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R u34 Z2128 34),Z2994⟩,⟨⟨(R u79 Z335 79),Z4031,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1293 18),(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z588 u28 28),Z4141,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3596⟩,⟨Z821,(R u98 Z1944 98),Z2761,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,Z2183,(R u127 Z3056 127)⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3333⟩,⟨⟨(R u109 (R u79 Z648 79) 109),Z4157,(R u109 (R u79 Z648 79) 109),(R u109 (R u79 Z648 79) 109)⟩,Z1766,(R Z2641 u119 119),Z3644⟩,⟨(R u82 Z909 82),(R (R Z2006 u101 101) u111 111),Z2795,Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3992,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2229,(R Z3122 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4098,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 (R u29 Z1503 29) 32),Z2435,Z3456⟩,⟨Z723,Z1796,Z2678,Z3721⟩,⟨(R Z964 u91 91),Z2028,(R (R Z2906 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,Z1218,Z2256,Z3220⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1626 32),(R (R Z2485 u111 111) u128 128),Z3539⟩,⟨Z792,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3787⟩,⟨Z1023,Z2054,Z2960,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3934,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1100,(R u98 Z2157 98),Z3001⟩,⟨⟨Z342,(R Z4037 u91 91),Z342,Z342⟩,(R u82 Z1316 82),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),(R u63 Z3272 63)⟩,⟨⟨Z598,Z4145,Z598,Z598⟩,(R u98 Z1735 98),Z2594,Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1955 u101 101),Z2768,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2196 u59 59),Z3085⟩,⟨⟨Z399,Z4085,Z399,Z399⟩,(R (R Z1442 u91 91) u96 96),(R u109 Z2365 109),Z3349⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1777,(R Z2646 u119 119),Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z2859,Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3996,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1188,Z2235,(R u127 (R u109 Z3153 109) 127)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1508 29),Z2453,Z3491⟩,⟨(R u79 Z761 79),(R u34 Z1810 34),Z2682,Z3756⟩,⟨(R u18 Z983 18),Z2039,(R Z2911 u128 128),Z3885⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4016,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1234 u96 96),Z2261,(R Z3224 u128 128)⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,(R u32 (R Z1630 u31 31) 32),Z2511,Z3546⟩,⟨(R u32 Z796 32),(R Z1874 u45 45),Z2731,Z3794⟩,⟨(R u29 Z1038 29),Z2058,Z2965,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u82 Z1113 82),(R u98 Z2163 98),Z3013⟩,⟨⟨Z349,(R Z4042 u91 91),Z349,Z349⟩,(R u82 Z1328 82),Z2345,Z3318⟩,⟨⟨Z616,Z4149,Z616,Z616⟩,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1969,Z2779,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,(R (R Z2218 u105 105) u111 111),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,(R u29 Z1464 29),Z2370,Z3395⟩,⟨⟨Z699,Z4165,Z699,Z699⟩,Z1781,Z2655,Z3684⟩,⟨Z926,Z2016,(R Z2880 u55 55),Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4004,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1197 32),Z2241,Z3177⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u32 Z1515 32),Z2460,Z3498⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1827 98),Z2693,Z3762⟩,⟨(R u82 Z999 82),Z2043,(R (R Z2933 u59 59) u61 61),Z3898⟩⟩,⟨⟨⟨Z310,Z4022,Z310,Z310⟩,(R u29 Z1242 29),Z2267,(R Z3229 u128 128)⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,(R u34 (R u1 Z1663 1) 34),Z2537,Z3575⟩,⟨(R u79 Z805 79),(R u34 Z1910 34),(R (R Z2749 u101 101) u119 119),Z3803⟩,⟨Z1053,Z2067,Z2971,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3926,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1074 u93 93),(R u34 Z2119 34),Z2990⟩,⟨⟨Z330,Z4028,Z330,Z330⟩,(R (R Z1283 u91 91) u93 93),Z2273,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z4138,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2557 18) 34),Z3591⟩,⟨Z814,(R u34 Z1922 34),Z2755,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3944 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2174,(R u127 Z3049 127)⟩,⟨⟨Z376,(R Z4047 u91 91),Z376,Z376⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u109 Z2357 109),Z3327⟩,⟨⟨(R (R Z640 u15 15) u45 45),Z4154,(R (R Z640 u15 15) u45 45),(R (R Z640 u15 15) u45 45)⟩,Z1763,Z2634,Z3639⟩,⟨(R u82 Z903 82),(R Z1984 u55 55),Z2788,Z3848⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3983 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2224,(R Z3118 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4095,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1500,(R u63 Z2388 63),Z3441⟩,⟨Z720,Z1793,Z2670,Z3706⟩,⟨Z940,Z2025,Z2898,Z3878⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4009,(R Z244 u101 101),(R Z244 u101 101)⟩,Z1212,Z2253,Z3208⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,(R (R Z1549 u93 93) u96 96),Z2479,Z3528⟩,⟨(R u32 Z789 32),(R u98 Z1838 98),Z2706,Z3774⟩,⟨(R u82 Z1010 82),Z2051,Z2942,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R u34 Z2131 34),Z2995⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,(R u18 Z1297 18),(R (R u109 (R Z2325 u105 105) 109) u111 111),(R u63 Z3269 63)⟩,⟨⟨(R Z590 u28 28),Z4142,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2583 82) 98),Z3613⟩,⟨(R Z829 u96 96),(R u98 Z1948 98),Z2762,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,(R Z2191 u59 59),(R u127 Z3061 127)⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,Z1436,(R u109 Z2362 109),Z3335⟩,⟨⟨(R u109 Z653 109),Z4158,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1768,(R Z2642 u119 119),Z3651⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u101 101) u111 111) u119 119),Z2802,Z3859⟩⟩,⟨⟨⟨Z194,Z3993,Z194,Z194⟩,(R u32 Z1184 32),Z2230,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4099,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 (R u29 Z1504 29) 32),Z2446,Z3473⟩,⟨(R u79 Z751 79),Z1798,Z2679,Z3722⟩,⟨(R Z967 u91 91),Z2029,(R (R Z2907 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,Z1224,Z2257,Z3221⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2486 u111 111) u128 128),Z3540⟩,⟨(R u32 Z793 32),Z1850,(R (R Z2722 u55 55) u61 61),Z3789⟩,⟨(R u29 Z1025 29),Z2055,(R Z2961 u105 105),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R u98 Z2158 98),Z3003⟩,⟨⟨(R u79 Z343 79),(R Z4038 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1319 82),Z2329,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,(R u98 Z1736 98),Z2598,Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z2773,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),Z2205,(R Z3092 u59 59)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R (R Z1443 u91 91) u96 96),Z2367,Z3359⟩,⟨⟨Z692,Z4162,Z692,Z692⟩,Z1778,Z2647,Z3680⟩,⟨Z917,Z2013,Z2872,Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3999,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1190 32),Z2236,(R u127 Z3161 127)⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u29 Z1510 29),Z2456,Z3493⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1811 34),Z2690,Z3758⟩,⟨(R Z995 u28 28),Z2040,Z2912,Z3886⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4017 u91 91),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1235,Z2262,(R Z3225 u128 128)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2512,Z3564⟩,⟨(R u32 Z797 32),(R Z1877 u45 45),Z2735,Z3799⟩,⟨(R u29 Z1043 29),Z2059,Z2966,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3939,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),(R Z2166 u105 105),Z3015⟩,⟨⟨Z353,(R Z4043 u91 91),Z353,Z353⟩,(R u82 Z1329 82),Z2348,Z3319⟩,⟨⟨Z617,Z4150,Z617,Z617⟩,(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),Z1976,Z2781,Z3837⟩⟩,⟨⟨⟨Z139,Z3959,Z139,Z139⟩,Z1161,(R (R Z2219 u105 105) u111 111),Z3099⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2371,Z3422⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,Z1789,Z2656,Z3686⟩,⟨Z934,Z2017,(R Z2881 u55 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4005,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1199 32),Z2242,(R Z3198 u61 61)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u32 Z1516 32),Z2461,Z3505⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1828 98),Z2696,Z3763⟩,⟨(R u82 Z1000 82),Z2044,(R (R Z2934 u59 59) u61 61),Z3899⟩⟩,⟨⟨⟨Z316,Z4023,Z316,Z316⟩,(R u29 Z1247 29),Z2268,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z543 79),Z4134,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2538,Z3577⟩,⟨(R u79 Z807 79),(R u34 Z1911 34),(R (R Z2750 u101 101) u119 119),Z3805⟩,⟨Z1065,Z2080,Z2972,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3927,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1075 u93 93),(R u34 Z2122 34),Z2991⟩,⟨⟨(R u79 Z331 79),Z4029,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1287 u91 91) u93 93),(R u109 Z2312 109),(R u63 Z3266 63)⟩,⟨⟨(R Z562 u91 91),Z4139,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3593⟩,⟨Z816,(R u98 Z1942 98),Z2756,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2177,(R u127 Z3050 127)⟩,⟨⟨Z377,(R Z4048 u91 91),Z377,Z377⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u109 Z2358 109),Z3328⟩,⟨⟨(R u79 Z645 79),Z4155,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1764,Z2636,Z3641⟩,⟨(R u82 Z906 82),Z1991,Z2793,Z3849⟩⟩,⟨⟨⟨Z176,(R Z3984 u91 91),Z176,Z176⟩,(R (R Z1180 u95 95) u119 119),Z2226,(R Z3119 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4096,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 (R u29 Z1501 29) 32),(R u63 Z2390 63),Z3446⟩,⟨Z721,Z1794,Z2671,Z3716⟩,⟨Z949,Z2026,Z2901,Z3879⟩⟩,⟨⟨⟨Z249,Z4010,Z249,Z249⟩,Z1214,Z2254,Z3210⟩,⟨⟨(R Z507 u66 66),Z4113,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1550 u93 93) u96 96),(R (R Z2482 u111 111) u128 128),Z3536⟩,⟨Z790,(R u98 Z1839 98),Z2707,Z3784⟩,⟨(R u82 Z1011 82),Z2052,Z2947,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u34 Z2134 34),Z2997⟩,⟨⟨(R u79 Z340 79),Z4033,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1306 18),(R (R u109 (R Z2326 u101 101) 109) u111 111),(R u63 Z3270 63)⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,(R u98 Z1731 98),(R u98 (R u82 Z2586 82) 98),Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z2763,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,(R Z2193 u59 59),(R Z3068 u91 91)⟩,⟨⟨Z388,Z4081,Z388,Z388⟩,Z1440,(R u109 Z2363 109),Z3339⟩,⟨⟨(R u109 (R u79 Z657 79) 109),Z4159,(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,Z1769,(R Z2643 u119 119),Z3661⟩,⟨(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),Z2804,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1185,Z2231,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1506 29),Z2448,Z3488⟩,⟨(R u79 Z752 79),Z1799,Z2680,Z3724⟩,⟨(R u18 Z971 18),Z2030,(R (R Z2909 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4014,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1227,Z2258,Z3222⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2488,Z3542⟩,⟨(R u32 Z794 32),Z1855,(R (R Z2724 u55 55) u61 61),Z3791⟩,⟨(R u29 Z1032 29),Z2056,(R Z2963 u105 105),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1107 82),(R u98 Z2160 98),Z3004⟩,⟨⟨(R u79 Z344 79),(R Z4039 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1323 82),Z2341,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z614,Z4147,Z614,Z614⟩,(R u98 Z1737 98),Z2604,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,Z2776,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),Z2216,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,(R (R Z1445 u91 91) u96 96),Z2368,Z3384⟩,⟨⟨Z694,Z4163,Z694,Z694⟩,Z1779,Z2652,Z3682⟩,⟨Z922,Z2014,Z2875,Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1191 32),Z2239,(R u127 (R u109 Z3162 109) 127)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1512 32),Z2458,Z3495⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1813 34),Z2691,Z3759⟩,⟨(R u82 Z997 82),Z2041,Z2920,Z3895⟩⟩,⟨⟨⟨Z300,Z4020,Z300,Z300⟩,(R u29 Z1236 29),Z2265,(R Z3226 u128 128)⟩,⟨⟨(R Z534 u15 15),Z4122,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u32 (R Z1632 u28 28) 32),Z2513,Z3572⟩,⟨(R Z799 u15 15),Z1905,(R (R Z2747 u101 101) u119 119),Z3800⟩,⟨Z1046,Z2060,Z2968,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3941,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),Z2170,Z3016⟩,⟨⟨Z361,(R Z4044 u91 91),Z361,Z361⟩,(R u82 Z1331 82),Z2349,Z3320⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R u98 (R Z1745 u66 66) 98),(R (R Z2620 u55 55) u59 59),Z3633⟩,⟨(R u18 Z890 18),(R Z1979 u55 55),Z2782,Z3841⟩⟩,⟨⟨⟨Z146,Z3960,Z146,Z146⟩,Z1167,(R Z2221 u111 111),Z3100⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2374,Z3424⟩,⟨⟨Z712,Z4167,Z712,Z712⟩,Z1790,Z2657,Z3697⟩,⟨Z935,Z2019,(R Z2883 u55 55),Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1200 32),Z2243,(R Z3199 u61 61)⟩,⟨⟨Z471,Z4109,Z471,Z471⟩,Z1545,Z2472,Z3510⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1829 98),Z2697,Z3764⟩,⟨(R u82 Z1007 82),Z2045,(R (R Z2935 u59 59) u61 61),Z3900⟩⟩,⟨⟨⟨Z319,Z4025,Z319,Z319⟩,(R u29 Z1248 29),Z2269,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z545 79),Z4135,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u34 (R u1 Z1668 1) 34),Z2539,Z3578⟩,⟨(R u79 Z808 79),(R u34 Z1912 34),(R Z2751 u101 101),Z3806⟩,⟨(R Z1070 u93 93),(R Z2086 u45 45),Z2977,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u34 Z2125 34),Z2992⟩,⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),(R u63 Z3267 63)⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3594⟩,⟨Z818,(R u98 Z1943 98),Z2757,Z3823⟩⟩,⟨⟨⟨Z113,Z3948,Z113,Z113⟩,Z1130,Z2179,(R u127 Z3055 127)⟩,⟨⟨Z383,(R Z4049 u91 91),Z383,Z383⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u109 Z2359 109),Z3331⟩,⟨⟨(R u79 Z646 79),Z4156,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1765,Z2640,Z3642⟩,⟨(R u82 Z907 82),(R (R (R Z2005 u101 101) u111 111) u119 119),Z2794,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3991,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2228,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 (R u29 Z1502 29) 32),(R u63 Z2399 63),Z3452⟩,⟨Z722,Z1795,Z2673,Z3719⟩,⟨Z962,Z2027,Z2904,Z3880⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,Z1215,Z2255,Z3212⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1620 32),(R (R Z2484 u111 111) u128 128),Z3538⟩,⟨(R u32 Z791 32),(R u98 Z1840 98),Z2719,Z3786⟩,⟨(R u82 Z1012 82),Z2053,(R Z2959 u105 105),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z2998⟩,⟨⟨(R u79 Z341 79),(R Z4036 u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1311 u28 28),(R u109 (R (R Z2327 u101 101) u105 105) 109),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z597,Z4144,Z597,Z597⟩,(R u98 Z1732 98),(R u98 (R u82 Z2587 82) 98),Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z2767,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2195 u59 59),Z3071⟩,⟨⟨Z393,Z4082,Z393,Z393⟩,(R (R Z1441 u91 91) u96 96),(R u109 Z2364 109),Z3341⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z4160,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,Z1770,(R Z2645 u119 119),Z3665⟩,⟨(R u82 Z914 82),(R (R (R Z2010 u101 101) u111 111) u119 119),Z2805,Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3995,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1187 32),Z2233,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u29 Z1507 29),Z2450,Z3489⟩,⟨(R u79 Z755 79),(R u34 Z1802 34),Z2681,Z3745⟩,⟨(R u18 Z974 18),Z2031,(R (R Z2910 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4015,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1229 u96 96),Z2259,Z3223⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2499,Z3543⟩,⟨Z795,Z1868,(R (R Z2726 u55 55) u61 61),Z3792⟩,⟨(R u29 Z1037 29),Z2057,(R Z2964 u105 105),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3937,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),(R u98 Z2161 98),Z3007⟩,⟨⟨(R u79 Z346 79),(R Z4041 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1325 82),Z2343,Z3317⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1963,Z2778,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,(R (R Z2217 u105 105) u111 111),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,(R u29 Z1452 29),Z2369,Z3392⟩,⟨⟨Z695,Z4164,Z695,Z695⟩,Z1780,Z2653,Z3683⟩,⟨Z924,Z2015,Z2878,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1192,Z2240,(R u127 (R u109 Z3164 109) 127)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1513 32),Z2459,Z3496⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1826 98),Z2692,Z3760⟩,⟨(R u82 Z998 82),Z2042,Z2921,Z3896⟩⟩,⟨⟨⟨Z306,Z4021,Z306,Z306⟩,Z1239,Z2266,(R Z3227 u128 128)⟩,⟨⟨(R u79 Z539 79),Z4123,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1659,Z2525,Z3574⟩,⟨(R u79 Z804 79),(R u34 Z1906 34),(R Z2748 u119 119),Z3801⟩,⟨Z1052,Z2063,Z2969,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3942,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),Z2171,Z3017⟩,⟨⟨Z362,(R Z4045 u91 91),Z362,Z362⟩,(R u82 Z1332 82),(R Z2354 u45 45),Z3323⟩,⟨⟨(R u29 Z624 29),Z4152,(R u29 Z624 29),(R u29 Z624 29)⟩,Z1746,Z2629,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1982 u55 55),Z2783,Z3842⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,(R Z1176 u95 95),(R (R Z2222 u105 105) u111 111),Z3101⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2375,Z3428⟩,⟨Z716,Z1791,Z2664,Z3703⟩,⟨Z936,Z2020,(R Z2884 u55 55),Z3876⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1202 32),Z2250,(R Z3200 u61 61)⟩,⟨⟨Z472,Z4110,Z472,Z472⟩,Z1546,Z2474,Z3517⟩,⟨Z777,(R u98 Z1836 98),Z2699,Z3765⟩,⟨(R u82 Z1008 82),Z2046,(R (R Z2938 u59 59) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4026,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1251,Z2270,(R u127 Z3253 127)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R u34 (R u1 Z1669 1) 34),Z2541,Z3579⟩,⟨(R u79 Z810 79),(R u34 Z1916 34),(R (R Z2752 u101 101) u119 119),Z3809⟩,⟨(R Z1071 u93 93),(R Z2089 u45 45),Z2978,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 68725987057749) (lf 3514795)) (node (lf 114908697043081) (lf 106115557171377) (lf 1108013067185963174) (lf 117658213859356)) (node (lf 981870491076804746) (lf 14832771277) (lf 13724936103172250566740) (lf 138551351017536)) (node (lf 126456052375686) (lf 122610110882003) (lf 3359007) (lf 126456052375686))) (node (node (lf 13355786375) (lf 66524816023607) (lf 123709890863261) (lf 3252619)) (node (lf 86321931657363) (lf 14228750536) (lf 129207851638955) (lf 15435874334)) (node (lf 10551681742394114621454) (lf 53331750412361) (lf 16577781943) (lf 14362214486)) (node (lf 3288703019) (lf 53332287348761) (lf 3309867) (lf 3288703019))) (node (node (lf 5033287691) (lf 1531963) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 118209782161559) (lf 5436416009) (lf 925775) (lf 1425520)) (node (lf 18143888220177) (lf 63227757748243) (lf 1711436585663037500) (lf 917605)) (node (lf 35737416572945) (lf 136904298930389) (lf 3440961) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 68723839311901) (lf 15705358563) (lf 105563317338136)) (node (lf 1269787) (lf 129207314784459) (lf 1666395641519685682) (lf 12483076154)) (node (lf 123705863905425) (lf 7852466261) (lf 3293443) (lf 123705863905425)) (node (lf 102816619585683) (lf 121510733373595) (lf 3424599) (lf 102816619585683)))) (node (node (node (lf 9799024774) (lf 135802102669491) (lf 123709890978005) (lf 3342691)) (node (lf 1543675923) (lf 106115490054304) (lf 108807456308923179341512744) (lf 128653330300956)) (node (lf 1286173) (lf 15906480269) (lf 16980549875) (lf 14630469710)) (node (lf 3825606697) (lf 122609976631447) (lf 3490079) (lf 3825606697))) (node (node (lf 11208417415) (lf 66524816023593) (lf 9298167940976811344076) (lf 3506553)) (node (lf 1237015) (lf 56630687948871) (lf 129207784521898) (lf 16643981342)) (node (lf 1288046537603203086) (lf 62128917192777) (lf 66528305946681) (lf 126458467762266)) (node (lf 4094042157) (lf 66526963769417) (lf 3408183) (lf 4094042157))) (node (node (lf 10403029131) (lf 1414162721943142426) (lf 123710025179345) (lf 117657408552976)) (node (lf 963870385950048390) (lf 13490512009) (lf 7584194665) (lf 117659958689846)) (node (lf 53328528777233) (lf 133605092925651) (lf 139104127525053) (lf 128658296356966)) (node (lf 106114751783057) (lf 123709622395033) (lf 3178821) (lf 106114751783057))) (node (node (lf 17043571204107) (lf 12685107357) (lf 860261) (lf 123155503644696)) (node (lf 32437673615379) (lf 1679437) (lf 134706483585203) (lf 133053390143546)) (node (lf 319523) (lf 14832804051) (lf 3482023) (lf 319523)) (node (lf 1515699) (lf 999920078253867210) (lf 3359067) (lf 1515699)))) (node (node (node (lf 4764803079) (lf 828762948696850582) (lf 139103053766869) (lf 3309933)) (node (lf 12013707411) (lf 614467) (lf 16644907208) (lf 138548935098396)) (node (lf 85837127663781805736280076) (lf 44535523106831) (lf 16712130803) (lf 15704342606)) (node (lf 1400875) (lf 9076770979996205891734) (lf 3227941) (lf 1400875))) (node (node (lf 110511187370119) (lf 16711622839) (lf 15101321431) (lf 3375485)) (node (lf 47832447000599) (lf 127008023044231) (lf 68727060930605) (lf 14630469667)) (node (lf 35736342749213) (lf 123159329734856) (lf 1693419987324829752) (lf 136354072559706)) (node (lf 97318524510351) (lf 136903762043093) (lf 3359035) (lf 97318524510351))) (node (node (lf 11476787339) (lf 102816283967642) (lf 1013431976714764496) (lf 9664593936)) (node (lf 119307817394327) (lf 15638143177) (lf 7584161841) (lf 133053121708086)) (node (lf 53330676293649) (lf 133605092909203) (lf 139104060407996) (lf 15704391786)) (node (lf 1466419) (lf 9150593986187708924056) (lf 3342661) (lf 1466419))) (node (node (lf 43432789794823) (lf 16980123837) (lf 7047274567) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 5167996941) (lf 1108019665061036210) (lf 117660629778496)) (node (lf 1368103) (lf 16443449557) (lf 3244303) (lf 1368103)) (node (lf 1548473) (lf 999919527894007962) (lf 3539291) (lf 1548473)))) (node (node (node (lf 2617434119) (lf 1107986125593821334) (lf 139103053766813) (lf 3424627)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 7181262891) (lf 639006)) (node (lf 8117288054694580748428) (lf 5302181903) (lf 16577880295) (lf 16912449614)) (node (lf 129204361715851) (lf 53332287348821) (lf 3211559) (lf 129204361715851))) (node (node (lf 1006739467) (lf 12953526425) (lf 53332555800609) (lf 3383707)) (node (lf 47832447049751) (lf 5436416071) (lf 15906717900) (lf 16912449571)) (node (lf 53328528793625) (lf 63227757764691) (lf 1121531563521933496) (lf 15033303136)) (node (lf 96218677297294) (lf 123709622509721) (lf 3522875) (lf 96218677297294))) (node (node (lf 13624500363) (lf 68723839311931) (lf 1013430876934635680) (lf 10200793112)) (node (lf 7969822190145161576596) (lf 50033081294923) (lf 1990771) (lf 12482887738)) (node (lf 106113677893777) (lf 1089990970819895442) (lf 3162371) (lf 16643981424)) (node (lf 16308953267) (lf 1558295504352788506) (lf 3359055) (lf 16308953267))) (node (node (lf 79174434898054) (lf 1441187618913452080) (lf 128108608413863) (lf 100066027552796)) (node (lf 120407060603019) (lf 14027432139) (lf 2007157) (lf 128655746220096)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 3244315) (lf 127005338427527)) (node (lf 2007229) (lf 68725987057755) (lf 3408225) (lf 2007229))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 68725987057741) (lf 3539297)) (node (lf 7674566190327676371080) (lf 106115288670369) (lf 1108013067185733798) (lf 119857237147676)) (node (lf 981886983818403986) (lf 15906513101) (lf 139104933028083) (lf 639043)) (node (lf 3288670247) (lf 122610110881991) (lf 3408159) (lf 3288670247))) (node (node (lf 10134610055) (lf 31339772715033) (lf 139103322218653) (lf 3375481)) (node (lf 10268876947) (lf 1630279) (lf 129758144512202) (lf 15704342558)) (node (lf 1288047087694594070) (lf 62128917192783) (lf 16577650871) (lf 136353804124246)) (node (lf 4094009387) (lf 48934106505241) (lf 3326251) (lf 4094009387))) (node (node (lf 2885902347) (lf 1414163272303001642) (lf 123710025212121) (lf 102264245534736)) (node (lf 118209782145171) (lf 14027399367) (lf 876647) (lf 102266795671606)) (node (lf 35736342732825) (lf 63228026183699) (lf 1711436585662906428) (lf 16241279077)) (node (lf 62126769446953) (lf 123709622493337) (lf 3506497) (lf 62126769446953))) (node (node (lf 112159850864778) (lf 12953559227) (lf 16242229475) (lf 10201186328)) (node (lf 32437673631771) (lf 129206375243915) (lf 1666395090623021106) (lf 126456320278586)) (node (lf 123708011454617) (lf 6241820693) (lf 3326211) (lf 123708011454617)) (node (lf 133603213631667) (lf 122610245066955) (lf 3490135) (lf 133603213631667)))) (node (node (node (lf 1105927) (lf 101717107859607) (lf 123709890977997) (lf 3178857)) (node (lf 1812111379) (lf 106115489988768) (lf 108807751456828358694338600) (lf 10469900316)) (node (lf 51129237069845) (lf 8707854109071898132620) (lf 16980582645) (lf 15033172046)) (node (lf 3288670217) (lf 122609976533143) (lf 3522847) (lf 3288670217))) (node (node (lf 13355901063) (lf 66524816023577) (lf 8265136760400524181660) (lf 3539321)) (node (lf 17044108140563) (lf 47834057990151) (lf 1941613) (lf 16912449566)) (node (lf 1318945) (lf 62128917192721) (lf 1693419988130267224) (lf 128657491050586)) (node (lf 7315267629) (lf 66526963769369) (lf 3424567) (lf 7315267629))) (node (node (lf 11476770955) (lf 103366643826858) (lf 123710025179297) (lf 119856431841296)) (node (lf 31338296188951) (lf 14564335817) (lf 7584194641) (lf 119858981978166)) (node (lf 53330676293661) (lf 118211795902611) (lf 139104597410012) (lf 15435956326)) (node (lf 12886352046) (lf 136904298930329) (lf 3195205) (lf 12886352046))) (node (node (lf 17043571204103) (lf 16980091067) (lf 893029) (lf 126454038577176)) (node (lf 32437673615371) (lf 5436448843) (lf 135805995344051) (lf 136351925076026)) (node (lf 352291) (lf 16443416787) (lf 3514795) (lf 352291)) (node (lf 1548467) (lf 999920078253867162) (lf 3391835) (lf 1548467)))) (node (node (node (lf 1543626759) (lf 1107986675685277862) (lf 121510733455517) (lf 3457393)) (node (lf 10403111059) (lf 680003) (lf 1925227) (lf 12214255646)) (node (lf 121506840682651) (lf 5436465167) (lf 16712130791) (lf 917582)) (node (lf 10994736873683535806474) (lf 9076798002144061472918) (lf 3309861) (lf 10994736873683535806474))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 14967070935) (lf 3391869)) (node (lf 30238650327059) (lf 117661167575174) (lf 68726792233005) (lf 15435874339)) (node (lf 53328528793629) (lf 114912656949392) (lf 136905641238745) (lf 138553095848026)) (node (lf 96768768688294) (lf 119311441764505) (lf 3391803) (lf 96768768688294))) (node (node (lf 13624270987) (lf 1548349) (lf 1013431976714764448) (lf 133050571571216)) (node (lf 119309428007061) (lf 14564270217) (lf 7583965233) (lf 136351656640566)) (node (lf 88521223381137) (lf 133605361344659) (lf 1139544861982818492) (lf 136355146301546)) (node (lf 63225878470707) (lf 1794139) (lf 3211591) (lf 63225878470707))) (node (node (lf 9961593089371192508422) (lf 139101174472861) (lf 6912794663) (lf 136349643374616)) (node (lf 102814874558611) (lf 6241787981) (lf 1108019665060905138) (lf 119859653066816)) (node (lf 10847144904496058220550) (lf 16443482325) (lf 3522833) (lf 10847144904496058220550)) (node (lf 1515669) (lf 1810525) (lf 3244381) (lf 1515669)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 139103322218709) (lf 3506547)) (node (lf 14161240211) (lf 1679561) (lf 58830516477995) (lf 14362001438)) (node (lf 8117414157133615939732) (lf 12322785372643846045710) (lf 16577880279) (lf 123159664394326)) (node (lf 129205167022219) (lf 48934106603545) (lf 3309863) (lf 129205167022219))) (node (node (lf 2885787659) (lf 16711688377) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 100615582834835) (lf 5973286983) (lf 16913375436) (lf 12215238710)) (node (lf 35736342749201) (lf 63228026200147) (lf 1121531563521802424) (lf 136354475212896)) (node (lf 1450033) (lf 136903762043081) (lf 3350935) (lf 1450033))) (node (node (lf 7453250302387237781643) (lf 33539064438813) (lf 1859683) (lf 11678187544)) (node (lf 7969822186296669536392) (lf 58829979639883) (lf 64329148424243) (lf 117660227125306)) (node (lf 123705863938193) (lf 1089990970954113170) (lf 3187075) (lf 16912449648)) (node (lf 12550824083) (lf 122610379350227) (lf 3162451) (lf 12550824083))) (node (node (lf 1187857) (lf 1441187618913452064) (lf 135805190037671) (lf 102265050841116)) (node (lf 120409073885339) (lf 14832738507) (lf 68727597867123) (lf 12885819456)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 3375389) (lf 127005875298439)) (node (lf 2007189) (lf 53332555816989) (lf 3440993) (lf 2007189))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 68725987057693) (lf 3162467)) (node (lf 7674638256168252850312) (lf 869298094524989600) (lf 1108012517094375590) (lf 123155772080156)) (node (lf 981886983818403978) (lf 14027432077) (lf 16712114419) (lf 917571)) (node (lf 3825541159) (lf 122610110881943) (lf 3440927) (lf 3825541159))) (node (node (lf 11208351879) (lf 66524279136281) (lf 139103053717661) (lf 3424633)) (node (lf 10537345173) (lf 47834058006599) (lf 129758144512170) (lf 917534)) (node (lf 1288047087694594062) (lf 53331750412305) (lf 2039929) (lf 123159932829786)) (node (lf 3020251149) (lf 66526426882073) (lf 3211569) (lf 3020251149))) (node (node (lf 5033517067) (lf 1414163272303001626) (lf 123710025212113) (lf 105562780467216)) (node (lf 118209782145159) (lf 14564270279) (lf 876623) (lf 105565330604086)) (node (lf 53328528777241) (lf 102157552558725185994768402) (lf 1711436585126035516) (lf 16643981413)) (node (lf 62126769446929) (lf 136903762026649) (lf 3522881) (lf 62126769446929))) (node (node (lf 112160656171146) (lf 106115557187741) (lf 16242262243) (lf 117657945423896)) (node (lf 50029859676187) (lf 129207314768011) (lf 135806129692899) (lf 128655343566906)) (node (lf 123708011454609) (lf 7852433429) (lf 3350935) (lf 123708011454609)) (node (lf 133602945163411) (lf 122610245066907) (lf 3539287) (lf 133602945163411)))) (node (node (node (lf 1006706695) (lf 135802102669463) (lf 139103322218715) (lf 3309929)) (node (lf 5570224147) (lf 106115221553312) (lf 136904835915977) (lf 133051376877596)) (node (lf 51131384569883) (lf 5436465227) (lf 16712114389) (lf 827470)) (node (lf 7046832169) (lf 9076798002144061571270) (lf 3178789) (lf 7046832169))) (node (node (lf 13356032135) (lf 12953526455) (lf 9298154428528259072156) (lf 3187075)) (node (lf 30238650343447) (lf 98531217785703672605851654) (lf 68727060930667) (lf 12482723875)) (node (lf 18144022470681) (lf 123709085556881) (lf 1693419988130267192) (lf 14630649946)) (node (lf 7315234829) (lf 103972048106303450790821912) (lf 3506487) (lf 7315234829))) (node (node (lf 13624254603) (lf 103366643826842) (lf 123710025113761) (lf 123154966773776)) (node (lf 84628054252200188107210772) (lf 15638077641) (lf 7584194609) (lf 123157516910646)) (node (lf 53328528744465) (lf 133605361377491) (lf 139104597409980) (lf 136354877866086)) (node (lf 105564995960976) (lf 136903761928345) (lf 3227973) (lf 105564995960976))) (node (node (lf 43432789811215) (lf 139100906021021) (lf 958565) (lf 128653061865496)) (node (lf 50029859659787) (lf 6241755211) (lf 133605898215603) (lf 138550948364346)) (node (lf 811043) (lf 14295916693) (lf 3547567) (lf 811043)) (node (lf 1466517) (lf 999920078253801626) (lf 3440987) (lf 1466517)))) (node (node (node (lf 2617368583) (lf 1107986675685277846) (lf 139103053766861) (lf 3359091)) (node (lf 12013723795) (lf 811075) (lf 7181459531) (lf 12482723870)) (node (lf 121506572181645) (lf 5302214727) (lf 16712130775) (lf 16241279054)) (node (lf 102816082649227) (lf 9076798001593970114710) (lf 3326245) (lf 102816082649227))) (node (node (lf 109960827576454) (lf 136902151184567) (lf 123160269373654) (lf 3416479)) (node (lf 47830836371475) (lf 126457260597382) (lf 110016382146554406048989228) (lf 917539)) (node (lf 18144022437905) (lf 1728595) (lf 136904835801273) (lf 126458870415456)) (node (lf 96768768688270) (lf 123709622509769) (lf 3440955) (lf 96768768688270))) (node (node (lf 11476885643) (lf 35738222026797) (lf 1013431976714698912) (lf 136349106503696)) (node (lf 6789122479188201341064) (lf 15638012041) (lf 62129722695729) (lf 138550679928886)) (node (lf 106113677893785) (lf 981902380739747986) (lf 2023647) (lf 138554169589866)) (node (lf 12550856883) (lf 1558296054712647706) (lf 3162443) (lf 12550856883))) (node (node (lf 96216999387275) (lf 16980091037) (lf 128108608643271) (lf 138548666662936)) (node (lf 120407060603027) (lf 5436448781) (lf 1099011914909499570) (lf 123158187999296)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 3490073) (lf 100617059360903)) (node (lf 2007225) (lf 53332555817045) (lf 3318163) (lf 2007225)))) (node (node (node (lf 9597689991) (lf 35737953558569) (lf 123709890928797) (lf 3539315)) (node (lf 14161436819) (lf 1745097) (lf 130307900334251) (lf 14630469662)) (node (lf 8117414155484147122316) (lf 1712209) (lf 16577880247) (lf 126458199326806)) (node (lf 102266259726474) (lf 53332287348809) (lf 3326247) (lf 102266259726474))) (node (node (lf 1812062219) (lf 16711622809) (lf 1585320401323098144) (lf 85771570872336)) (node (lf 118207768879251) (lf 7047028807) (lf 925803) (lf 1425486)) (node (lf 53328528793617) (lf 63228026216531) (lf 1121531562716496056) (lf 138553498501216)) (node (lf 35737416605713) (lf 119311441666201) (lf 3375425) (lf 35737416605713))) (node (node (lf 42333143965709) (lf 68723570860077) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 50033081278475) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 123708011454621) (lf 7852433491) (lf 3195139) (lf 136355683172466)) (node (lf 16308986035) (lf 122610379350171) (lf 3359063) (lf 16308986035))) (node (node (lf 44533509398543) (lf 1441187618913386528) (lf 127008828350631) (lf 105563585773596)) (node (lf 120409073868947) (lf 15906480331) (lf 68727329415253) (lf 133053792796736)) (node (lf 100067236438150) (lf 1540279456911376406) (lf 3391773) (lf 100067236438150)) (node (lf 1499191) (lf 68725718605901) (lf 3473761) (lf 1499191))))) (node (node (node (node (lf 1204363) (lf 101717107957911) (lf 105181121531399715324264476) (lf 3309923)) (node (lf 1204243) (lf 106115490054320) (lf 1908841) (lf 126454307012636)) (node (lf 981886983751221386) (lf 15906611405) (lf 139104664576213) (lf 14362001486)) (node (lf 7046766631) (lf 119311441649815) (lf 3473695) (lf 7046766631))) (node (node (lf 13355835527) (lf 35737953443865) (lf 139103053652125) (lf 3449251)) (node (lf 117108525703317) (lf 43435608825863) (lf 129758144315562) (lf 16241279006)) (node (lf 1288047087694561294) (lf 62127843434513) (lf 66528306077753) (lf 14630559834)) (node (lf 7315234859) (lf 66526963769429) (lf 3359031) (lf 7315234859))) (node (node (lf 9597722763) (lf 1414163272302936090) (lf 123710025212065) (lf 9664315408)) (node (lf 963853893275631750) (lf 15638012103) (lf 843855) (lf 12214452278)) (node (lf 35736342732817) (lf 120410953392339) (lf 139104664527069) (lf 16912449637)) (node (lf 11216124826914660876304) (lf 136904298930377) (lf 3547567) (lf 11216124826914660876304))) (node (node (lf 1171471) (lf 139101174472891) (lf 827491) (lf 119856968712216)) (node (lf 50031738724379) (lf 119860459298954) (lf 135806129692851) (lf 12483166266)) (node (lf 1008894837687255184) (lf 14564368595) (lf 3449251) (lf 1008894837687255184)) (node (lf 133603213598867) (lf 122610245001371) (lf 3211609) (lf 133603213598867)))) (node (node (node (lf 2617319431) (lf 100617327796375) (lf 123709890977949) (lf 3244397)) (node (lf 5570453523) (lf 581699) (lf 15638249672) (lf 136349911810076)) (node (lf 85837127663781805736280084) (lf 5436465223) (lf 16980549845) (lf 15435874382)) (node (lf 7046766601) (lf 9076798002144061571222) (lf 3195173) (lf 7046766601))) (node (node (lf 84122371432583) (lf 12416639129) (lf 15101321435) (lf 3219847)) (node (lf 47830836387863) (lf 127008023060679) (lf 68727060930637) (lf 639011)) (node (lf 18144022470673) (lf 123709085524113) (lf 1693419988130136120) (lf 133055537627226)) (node (lf 97318524510375) (lf 123709622509781) (lf 3522871) (lf 97318524510375))) (node (node (lf 10403045515) (lf 103366643761306) (lf 123709890961617) (lf 128652524994576)) (node (lf 84628054252200188107210760) (lf 14027399305) (lf 7584161873) (lf 12214730806)) (node (lf 53330676293657) (lf 120410953375891) (lf 139104597278908) (lf 138553901154406)) (node (lf 12886352016) (lf 8265118743802991411352) (lf 3293509) (lf 12886352016))) (node (node (lf 43432789794827) (lf 12953559197) (lf 1892455) (lf 10201464856)) (node (lf 50031738740763) (lf 7315497035) (lf 1108019665061036242) (lf 12885540928)) (node (lf 1315106069726691362) (lf 14832836821) (lf 3383707) (lf 1315106069726691362)) (node (lf 2007219) (lf 990912328639266970) (lf 3490139) (lf 2007219)))) (node (node (node (lf 4764852231) (lf 1107986675685179542) (lf 121510733389981) (lf 3391859)) (node (lf 14161207443) (lf 630857) (lf 7181459499) (lf 12885426206)) (node (lf 6936696433977169445004) (lf 5302214671) (lf 16712130743) (lf 16643981390)) (node (lf 129205167055019) (lf 1777753) (lf 3162407) (lf 129205167055019))) (node (node (lf 1138699) (lf 136901614297241) (lf 1843297) (lf 3506557)) (node (lf 30238650327047) (lf 1646665) (lf 139104127639757) (lf 16241279011)) (node (lf 35736342749209) (lf 50033618231379) (lf 1121531563521933528) (lf 128657893703776)) (node (lf 96768768655502) (lf 136904298930391) (lf 3506491) (lf 96768768655502))) (node (node (lf 13624369291) (lf 35738222026781) (lf 1013431976446263456) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 1663051) (lf 13577312604388730732592) (lf 105565599039546)) (node (lf 123705863938201) (lf 1089988771796639890) (lf 2015454) (lf 16241279088)) (node (lf 12282388627) (lf 1558296054712582170) (lf 3342667) (lf 12282388627))) (node (node (lf 96216999387271) (lf 1581121) (lf 128108608643239) (lf 10469228572)) (node (lf 102814874558603) (lf 7315496973) (lf 1108019114164240562) (lf 126456722931776)) (node (lf 127005875364007) (lf 1761367) (lf 3522841) (lf 127005875364007)) (node (lf 1548437) (lf 53332555817037) (lf 3375457) (lf 1548437)))) (node (node (node (lf 10134560903) (lf 35737953558553) (lf 139103322218701) (lf 3342709)) (node (lf 1220629) (lf 1745101) (lf 130307900137643) (lf 15033171998)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 16577781975) (lf 128657222615126)) (node (lf 128655344099466) (lf 66526963769431) (lf 3244331) (lf 128655344099466))) (node (node (lf 2885804043) (lf 136902151184537) (lf 1585320401323032608) (lf 9663922192)) (node (lf 100615582834823) (lf 5973352521) (lf 925799) (lf 14362722390)) (node (lf 53330676293663) (lf 50033618214931) (lf 1121530463204868280) (lf 15435874405)) (node (lf 62126769446957) (lf 136903762043033) (lf 3408193) (lf 62126769446957))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 133606435250403) (lf 102264782405656)) (node (lf 7969822190145161560200) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 106113677861009) (lf 6241853525) (lf 3227907) (lf 138555109113976)) (node (lf 16308920467) (lf 121510733439131) (lf 3408215) (lf 16308920467))) (node (node (lf 82209907429036952849055752) (lf 1441187618644951072) (lf 1108013067185963206) (lf 10469621788)) (node (lf 120409073868939) (lf 13758980237) (lf 68727597867093) (lf 136352327729216)) (node (lf 126455515504774) (lf 1540278906820018198) (lf 3490077) (lf 126455515504774)) (node (lf 1396146674501828646) (lf 68725718605853) (lf 3490145) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8625f84c10e1d 0x16023b1c2cb0541 0x1d9e2de87658c72 0xeac33747698246) (w 0x48a3b5c7590e72 0x15b42e2476d81de 0x9fc2b585c28b8b 0x189c312476f8b12)) (q (w 0x11fa3b9c5c10ee3 0xef4150477588be 0x189431385fa877b 0x1dde09f84408c4b) (w 0x49c3bcc7650bed 0x1df631c86228ef7 0x164a2d8c6390b61 0xa640b785cf0bea))) (q (q (w 0x1df63be85a68eff 0x1d8a3c0c21b0429 0x15ac314476385f2 0x162e2b6858a8c53) (w 0x85a3c1c1970371 0x1a2a3c2c0bf02ea 0x1db23c3c72d07f6 0x95c34547898172)) (q (w 0x9ec12b86828f17 0x1e3e05482148f1b 0x1e4625e84c30e95 0x19323c9c0ef0249) (w 0x223cac13f0276 0x8840ff41e783ce 0x4e405681268f2f 0x1e6e2d885bc8f33)))) (q (q (q (w 0x4fc12c827b0486 0x11541b387628f3b 0x10bc1f683eb08a6 0x17cc31085cc8f3f) (w 0xefc29e47a18532 0x1e9628184f28f47 0x1e9e13e8767024d 0x1ea631986350bf1)) (q (w 0x37a3d5c51f0aad 0x15bc31847ad8436 0x1ebe30085fe8adf 0x1ece21f87b18b86) (w 0x16022b3c5670b55 0x1de421f45818ade 0x18cc31a85be8b57 0x223dbc27d0f6b))) (q (q (w 0x17a23dcc0f501f2 0x1eee2fb85e98c72 0x16ca3dec56b0b6d 0x1efe2c185b38c6a) (w 0x223dec7bd0bdd 0x18c23e0c0f301ee 0x15942e847c38bd2 0x107c20d82a08f8b)) (q (w 0xef61d983bc8f8f 0xe323e4c1770365 0x9f23e5c34d0a36 0x1c08147cd8f62) (w 0x18e42d34103820a 0x169e314852e820b 0x16f2314c7730a5d 0x1f4610187cf820a))))) (q (q (q (q (w 0x16b23e9c5230429 0x162410187d58ad6 0x178631385e08faf 0x1f6e1be87d98b0a) (w 0x188c2eec6390bb9 0x1f7e2b385848fbb 0x1f862c487d50409 0x169c2f147e383a6)) (q (w 0x1f960bb82188b4f 0x17da20ac4150541 0x18d431947e78bba 0x15ae2b585888c67) (w 0x4822c4c3bf0a75 0x172414c47e98fb6 0x1a9426086988fd7 0x1bec26086ee8fdb))) (q (q (w 0x5bc2b285948fdf 0x1656281853a8acb 0x92a3f8c4310aad 0x223f9c24d00aa) (w 0x65c0d947f5832a 0x1fe60cb84a68fef 0x17623fdc5b30b51 0x18d42f545d98c72)) (q (w 0x84a3ffc5df0ffb 0x1f6c093480183d6 0x20060bb88009007 0x6e2402c1770905) (w 0x131c34c480782ee 0x95c34848098d42 0x95c374480b84b2 0x1dbc093480d8d1a)))) (q (q (q (w 0x1bbc26386f6901f 0x1c1c263871c9023 0xecc1a5838e9027 0x130c25f87508697) (w 0x1a8407186868767 0x75412544c38dc6 0x15a4309468784c6 0x1cf41ff87248ad3)) (q (w 0xc0c25d46138d0a 0x186631386188e4b 0x18e430a46278b6a 0x150c3da827a8c73) (w 0x205e31a85a8902b 0x74412548198c2e 0x15be2b786149037 0x18560f481f10499))) (q (q (w 0x207613d879b0489 0x163440fc62d0ab1 0x1aa2410c16f0002 0x18d430b482389f6) (w 0x209640c82048c2f 0x1c8a413c2d30069 0x1c72414c74d0a3e 0x1c7641485130a2a)) (q (w 0x2411c8230d55 0x14c22acc55b0ab2 0x6e22adc2030efa 0x884339477d833e) (w 0x15b42dc4829843e 0x16e627d85428adb 0x12a2415c5b10c61 0x12a2416c05500ae)))))) (q (q (q (q (q (w 0x6d2417c05100a6 0x94c2a74831832e 0x88434b483389f2 0x10462088414906b) (w 0x152a20ac4f90a9d 0x91241bc55103f2 0xdac1ab483983a6 0x176e31685da9077)) (q (w 0x1c622eac62d0ba9 0x121c298483d89f6 0x2106133854e907f 0xad2421c2250dfd) (w 0xad61ca838f058a 0x19f2422c40b0541 0xdbc150484784be 0xfa620583e89093))) (q (q (w 0xa82425c3710541 0xa82426c3af076a 0x11441c982f90586 0x21461e382a0909f) (w 0x14f240bc8170bd5 0x2112429c53703ea 0xe9429748558812 0x2166247853690af)) (q (w 0xa2a42dc1990371 0x172242ec28d03e2 0x172614c8001103e 0x207e1c7836908a5) (w 0x217e22b830108a5 0x218622a82cb08a5 0x10f2431c2c50565 0xcac22047cd8f9a)))) (q (q (q (w 0x78c28e821890cb 0x219e28d855683c7 0x1652434c37309dd 0x10342a745958a22) (w 0xfc417d83ea90d7 0x21b6057812287e3 0x160a437c1d70429 0x1efc09248718c6a)) (q (w 0x21ce12c813b048a 0x21d628d851f08c5 0x74c1ea88170401 0xb0c2414817867a) (w 0x1efc1234877859a 0x21ee1db838e90f3 0x21f610087df024d 0x9ea43fc26104f5))) (q (q (w 0x56c19946298c52 0xa7c14e845108a6 0x121c27c852a9103 0xdf43f384409107) (w 0x221e0aa8288910b 0x1db42f5c8710bd5 0x1722438c0ef07ae 0x14e219fc33f066e)) (q (w 0xf0c15048898a26 0xf04428488b8792 0x7bc0fc824a90a3 0x223e3bc8440911b) (w 0x1b41928891824a 0x225607181229127 0x225e150834705cd 0x226631d812f0cad))))) (q (q (q (q (w 0xb7c2b185bb0bad 0x7bc27b489b8002 0x764278489d89de 0x228626086c0913f) (w 0x8023eac7d50bc5 0x228e09187df8fbe 0x22961bd87d9024d 0x48a447c88f0245)) (q (w 0x229e05c87db8fb6 0x110202dc05f00b5 0x994443405f8642 0x17462e882989153) (w 0x155a3dac7b50a89 0x18042f148ab8a22 0x22b60b084568bc7 0x16ba457c7790245))) (q (q (w 0x97c12245af8b8e 0x22ce0b182889163 0x17fc30086370a89 0x18de2d782048bff) (w 0x22d621f87790249 0x84c10a802902fd 0x117c28c889c82ff 0x1eee3dd843e916f)) (q (w 0xdea45cc0b90245 0x25c10a48bb8bc2 0x12140158218917b 0x227e282889e917f) (w 0x230617380030565 0x1af22e6c5cd0531 0xaca461c6c10982 0x11fc462c481005a)))) (q (q (q (w 0x2326248847e918f 0x1212465c1f90499 0xb841f4417d82fa 0x233627c854287d3) (w 0x233e28281d909e5 0xa62468c0ef07ad 0x1f142ce45cf8b9e 0x189429547c58532)) (q (w 0x17be30085ee91a7 0xb9a46ac0b90401 0x235e25284a300b2 0xa1a46cc77304f5) (w 0x99412648db84a6 0x237e28c855691bb 0x84a470c06d0249 0x14ea471c2150052))) (q (q (w 0x148440248e5846a 0x64e0b58192900b 0xb7a244c4690911 0x11a424542df8522) (w 0x140623685008917 0xd1225ac46b0969 0x5a40b943458526 0xa3e14782ac82e7)) (q (w 0xd2a0b6c16d08b9 0xa0440042ad817a 0xd2e20e88808503 0xcfa22ec2911135) (w 0x1584000433f8526 0x158e2b180008ac3 0x22aec55d0001 0x16340b740018abe))))))) (q (q (q (q (q (q (w 0x16362c7816e8abf 0x5ba2c7c59102dd 0x172c14c416f8b26 0x15f631a857c8533) (w 0x15fa2bac6010ae9 0x171c2b9457f8c02 0x15de2e385768ae7 0x165a2c8c62d0c09)) (q (w 0x18bc2ae45938c5a 0x1636317858c8abb 0x214cc62f0531 0x18842c740018c42) (w 0x165e31085cc8b1f 0x173a2b0c5f50ac1 0x16ec2ce45c78bea 0x168e2dd85a28b3b))) (q (q (w 0x5b22b1c5bb0ac5 0xa020b6c467052a 0x4f444942818a42 0x16ee07388b0852b) (w 0x13c22e5c25704f5 0x4922e6c355013a 0x1f741bd45cf8bd6 0x39445c45f58a5e)) (q (w 0x18161b488688c03 0xdae278836b09ed 0x1152310c17b042d 0x18b6210832d02b6) (w 0x18be2a285810249 0x18d613f87730a61 0x21b23b9c2390511 0x7443c0480181ca)))) (q (q (q (w 0x16141d288ba8f03 0x220610d88da90d3 0xdea449c7c307a9 0x2c42fa489b8ffe) (w 0x22c628985568beb 0x150a45dc5eb07a9 0x224e12f80e71126 0x228a090c7d90241)) (q (w 0x1edc2a148db83a6 0x1ede27d83ff04c2 0xdea434c0af10d1 0x9400448e78162) (w 0x1e3e0e8878e91d3 0x22922fac2250be9 0x23ae1d280af026a 0x155a476c61709b9))) (q (q (w 0x171c30848ef8a42 0x1b43f448f1896a 0x136c29747e98552 0xffc44948f38402) (w 0x12c4257877e9127 0x12c60f8854e895f 0xffc1ea48f58a76 0x8cc44348f781ca)) (q (w 0x9c1ca48f984ca 0x109421382a091f7 0xe3404b835891fb 0x183c25a48ff8726) (w 0x240622f84a28c1f 0x146c283834909dd 0x240e15784828a0f 0xd12482c1590515))))) (q (q (q (q (w 0x23e26f84dd011e 0xd1628d84330aad 0x12023d4c7a90879 0x93a483c485058e) (w 0x151c277490984ce 0x240417d88d69217 0xac41c9490d88be 0x7ac127490f8a3e)) (q (w 0x3dc127491184a2 0xd5a48ac19b1227 0xb841f483ed0136 0xfa6217829f0816) (w 0x37a3bac5190ee9 0x23fa48bc28903ee 0x23fe14e851f055e 0x104e20b84130541))) (q (q (w 0x246625183070975 0x167e2c7859f0325 0x85a2ffc5ff087d 0x14ea48dc21903d2) (w 0xec4150491d872e 0xb1446343b18776 0xf14150491f88fe 0x8fc14643c5879a)) (q (w 0x214e24688529243 0x9ea491c23f0a79 0x96413e492584b2 0x142c1188538924f) (w 0x142c135854e9253 0x24b62cc81729257 0x24be09c80af1109 0x932498c2310a75)))) (q (q (q (w 0x24c2499c26903aa 0x13da498c5110a0a 0x2b4091493586a6 0x188605f8620926f) (w 0x14da2e6c5cd09dd 0x16342d249398a0a 0x175416f41c7838e 0xe8447345a58fd6)) (q (w 0x239e20983ec8bab 0x24ee15084b7106d 0x134629884d104fd 0x10aa312c6250879) (w 0x70c2b2493d853a 0x99c125493f837e 0x250e05c81269283 0x120a4a2c2350511))) (q (q (w 0x14cc2e64947890e 0x25260fc82888a67 0x173c1ea494b83ea 0x25361cf84408b9f) (w 0x11024a7c36706b1 0x178c30d48d391a6 0x254e19e837a92a3 0x18a24aac33d06f1)) (q (w 0xcf4452462989f6 0x1ef41234957815e 0x24ee3e3893a8f7b 0x153a4acc50b0a75) (w 0xf1c3e3495b8a16 0x152a4aec45708aa 0x2b443e454b896e 0x2586284854e92bf)))))) (q (q (q (q (q (w 0x14ea4b1c8ed0bbd 0x39c1ea49659292 0x25a622f88c892cf 0x25ae01480970011) (w 0x1b4a4b6c3b90725 0x65c128496f8456 0x25ce22f84a892e3 0x15124bac1c9036d)) (q (w 0x1ed4493497784be 0x3a407585628f6b 0x108420e82a092f3 0x25f6098827c92f7) (w 0x1104057806d0ef5 0x25fe26086ce8ef7 0x1b436349818d8e 0xdc41b384ee9307))) (q (q (w 0x261603b81b686e3 0xd524c3c197049d 0x1f9c3bb498986ce 0x21161b788448fcf) (w 0x200a4c5c2750a9d 0x7741254803815e 0x129417e82e6931b 0x4fc349498f8952)) (q (w 0x264e13787729323 0x24024cac26f0511 0xb4415049978976 0x93c04c824a9333) (w 0x267603181189337 0x19da4cfc0e50249 0x10441f541498292 0x137440c82029343)))) (q (q (q (w 0x14dc29e84f90436 0x121c0b8855a9033 0xfaa4d1c47f090a 0x9fa4d2c2a106de) (w 0x253c1c947d18fa2 0x269e04a8008929f 0x26924d4c1951221 0x5dc10b49a587e2)) (q (w 0x1f4610f87d09357 0x26b612b814704f9 0x7440e982510db1 0x26c615782a0935f) (w 0x153c2a683070855 0x26d60e984e09367 0xe4a4dbc1d303fd 0x1212163c2d1058e))) (q (q (w 0x26921c9c025004e 0x26961ca838f055e 0x26660f489990a71 0x26e625b81eb0a99) (w 0x26624ddc1e90a71 0xdc428184f11372 0x7a429d49998a22 0x140c27889991373)) (q (w 0xbf425449998a22 0x65c46142fd894a 0x26fe168848e937b 0x19124e0c0b906f5) (w 0x270e37a8697027a 0x144427889bf1375 0xc431817c9377 0xde4383417d833a))))) (q (q (q (q (w 0x6762fb85dd0982 0x1b6434c80e30cfd 0x1a94071868a86f3 0xde426089c58dce) (w 0x1ce4260870a938f 0x272e202843c9393 0x130438c867f033a 0x27043ec88b8833b)) (q (w 0x27240ce87210d4a 0x3540958981138e 0x1214151802b0042 0x5f40cc800902f2) (w 0x7ac0ee81ed023a 0xc2414d8535079e 0x24044cb84a9123e 0xf8c1f283db085e))) (q (q (w 0x266446f83810b9a 0x13c4277809d066a 0x26ec2888371072e 0x5f605c887c8043) (w 0x144427880211371 0xbf425d84a48043 0x6cc02788e8833b 0x93c4cd81dd836a)) (q (w 0xe06312852e86e3 0xaca1edc5210909 0xcf444943e3920e 0x14d60f8824a87cb) (w 0x14d2312c36906a9 0xcac389453583d2 0xfec3484893864a 0x5d40dc469187f2)))) (q (q (q (w 0x1cc41d5866691d3 0x26e60f482189333 0x108422a8305023d 0x148c0ba82189377) (w 0x1a0c2028732938f 0x20f438a46918d22 0xb7416c833e907b 0xcfe18384b885bb)) (q (w 0x27362a7854d032e 0x263a4e7c1f50a6a 0x14d414449d1832e 0x65c25449d384c6) (w 0x275e182845493ab 0x10b614d829d0859 0x1eaa309c6910c25 0xcfc2a746918862))) (q (q (w 0x27660fa833f8a9a 0x273e13189cf0511 0x13d428d83df0c49 0x5e40db462589e2) (w 0xcbc15049db8726 0xa40db49dd865a 0x27864d389df8046 0x278e2aa82170426)) (q (w 0x14e44dfc9bf0a75 0xb9407c83ec93cb 0x223402a824c81f3 0x35a4f3c1ef03f2) (w 0x10c44b649e98066 0x142c135854c92db 0x27b616d83d693d7 0x1dd24f7c2d10921)))))))) (q (q (q (q (q (q (q (w 0x26924f8c2d1058a 0x141aa49a58866 0xe942fa49f38566 0x27d611a82128beb) (w 0x27de37583a50cbd 0x27e636983a50cb9 0x19a24fdc2cd0921 0x1cea4fec39f074a)) (q (w 0x27f64fe86730742 0x27fe38d83ab0cc9 0x280614e829f0665 0x27f64fe89ff0e45) (w 0x27fe33183a10e0d 0x1502501c1ef0425 0x1440d9456f8ade 0xc240314051836e))) (q (q (w 0x46c08f85510092 0x254c4a884e28613 0x4b449b4a05867a 0x93c0ca89a6926f) (w 0x168c2eb4a07849a 0x18fc0a8869e8b47 0x65c44645d78f2a 0x282602680648f2b)) (q (w 0x115a505c40f0f3d 0x7c01a4a0d909a 0x283e05280de803f 0xf3a422c3b51089) (w 0x1f2a508c29b053e 0x145c49447cb8866 0x175e2eb89c29253 0x233a4c9c1551325)))) (q (q (q (w 0x145c47248cf8a2e 0x270e06289c691cb 0x24ba400c12d1001 0xa442d2492f8742) (w 0x12be23584ae8523 0x213a2d2c51912d1 0x15c4039484f8862 0x13ac23140738002)) (q (w 0x8c47d457188f6 0x25a60ba891a91f7 0x169e4aa84fb0b4d 0x1dd428c845f1189) (w 0xb423c8180918b 0x8b41388286805b 0x6cc028819e88f3 0x271e116828692ab))) (q (q (w 0x279628b817713c9 0x124202ac05503b9 0x1c2a483c481120e 0x26aa193c64d064e) (w 0x97c2dc49ab8a42 0x28560ec82129427 0xdc21f1c3e30909 0x24c0804a17832e)) (q (w 0x23dc3e185429433 0x286e049824c8f87 0x241a50ec4211099 0x1d5a50fc52102ee) (w 0xa1a510c75b09f6 0x1a1e1318687035e 0x266c12780570201 0x289605789529447))))) (q (q (q (q (w 0x942513c9f90d91 0x1dc0dc4a2983aa 0x28ae027800880ef 0xe3c1ca82c51091) (w 0x28b61d28952872b 0x85a1f0c3e11445 0x14f2517c0250046 0x1382518c2cd0596)) (q (w 0x24c128495192a2 0x28d604982149467 0x84a3e9c0c30fa5 0x28e62908a3782ee) (w 0x156a51dc0fd03b9 0x156e11283a50162 0x137a51ec1d30401 0x15544ed456f8ade))) (q (q (w 0x28fe219870893b7 0x1a0a520c1d70425 0x18642c24a4381c6 0x14442818538948b) (w 0x14fe1e2853e948f 0x1532521c0ef1485 0x6440d94a4984ce 0x2b43324a4b82e2)) (q (w 0x3bc33b4a4d8172 0x39433d4a4f81ce 0x1a5405786da94a3 0x2bc3644a538cbe) (w 0x1932364ca4d0cba 0x10ea52ac1350272 0x9c41444a578756 0xfc41ca83ea94b3)))) (q (q (q (w 0x1f2a1a6c433069a 0x80a165c2c30596 0x38c49b4a5b8172 0x87c09b827a94bb) (w 0x28de2aa8a3694bf 0x7e44f38a1b0011 0x7d410982150052 0x23da530c1ef0aaa)) (q (w 0xcf44da4a638bd6 0x10f427c891c936b 0x724145491d8a86 0x9841ff87c294cb) (w 0x1ef63de83d68f87 0x299e38f84c50e0d 0x171a25ac6110969 0x72435f44018802))) (q (q (w 0x184617284a88b8f 0x100202fc3a900bd 0x60c0b944018806 0x29a60ed824c8d7f) (w 0x6d200cc01902e5 0x20be4178a6b8332 0x14ea1c9c39307c5 0x163c3074a6d8796)) (q (w 0x183e26087208b1f 0xfcc22c4a6f8e0e 0x10744ee4a71872e 0x222c20ec45708a6) (w 0x19243408a738c5a 0x29de07083ee94eb 0x4ec0988a750e35 0x4dc332812b027e)))))) (q (q (q (q (q (w 0x13dc1b5835494eb 0x29ee03381b694f3 0x14ea0b7c40102dd 0x29fe2828a7d8476) (w 0x1722540c0b70ab1 0xd940448013057e 0x10fc2a182f50072 0x43c0928123087a)) (q (w 0x15ac3d786310222 0x9142db85b10afe 0xe612f80e3080a 0x9fa044c1c91209) (w 0x60217ac32b0f66 0x9d44b0432b804a 0x15fe181888a86cb 0x14023d9c3fb12cd))) (q (q (w 0x164c2af435d86ba 0x7ac0f7854e8a03 0x2a0e21783ea920b 0x2772542c9dd08b1) (w 0x2a1e22984550786 0x20e2544c5030a9d 0x22ca545c5bd0b62 0x7d42a748b38472)) (q (w 0x2a060598a80951b 0x2142547c23b0511 0x2a4622a84570842 0x138a549c13f0d35) (w 0x187c0b684df06ba 0x157c2b2859106bb 0xd76304835c8c3f 0x189254ac6c90d35)))) (q (q (q (w 0x20da312c4f50136 0x103422a84530afe 0x8fe11f8a6c8aff 0x227a54bc45f07c5) (w 0x179c1d6489f8a2e 0x1444f043ad8532 0x179e0bb89ab0426 0x16c43b6878f0489)) (q (w 0x3bc13e85bd0eca 0x7d40f8854c8f1f 0x278e02889e293c3 0x145c494850b137d) (w 0x26fe01980da9253 0x2a660f581f10425 0x2a6e0bb89b91355 0x2a1a54ec85108a5))) (q (q (w 0x131438b4a8782c2 0xecc3a447538ea6 0x88413d43b38f22 0x1bbc26286f88e93) (w 0x138619e84e08df3 0x244a3c8c17513c5 0x15543c24913832a 0x42bc80f08f0b)) (q (w 0x18cc2aa891c8003 0x3c63b285f70b06 0xfba2bcc1b71185 0x774461435786ae) (w 0x278e0e0827e923b 0x6e44614a9f843a 0x2e43ef88b89543 0x2a961fc85429547))))) (q (q (q (q (w 0x244251dca3b1185 0x65c03b4aa7832e 0x13a4276802080ef 0xe74190888489d3) (w 0xe7c21e44ed854a 0x131425e87129553 0x2aae16a8034897b 0x224c32383230ca1)) (q (w 0x2abe260868a955b 0x14e41b782d1079d 0x25bc32e4ab18a76 0x210c330496f9052) (w 0x2c432c48299052 0x238a421c3770d92 0x8f429d48e38aaa 0x251a559c5550a16))) (q (q (w 0x8bc10a49478546 0x1f644a14ab58aaa 0x1a2c130875a956f 0x2aee02781009573) (w 0x2af634580e50e59 0x14aa55ac1d51569 0x1792234c46d08d2 0x14080446d8c6e)) (q (w 0x15543d246378006 0xc00281068f4b 0x2b060308118957f 0xe4a561c0a70231) (w 0x12b438943938aaa 0x9a433f44ad8e22 0x1b1c1108716958b 0x74c19e84e2958f)))) (q (q (q (w 0x1d04382877e9593 0x7a4278477f8d6a 0x14e2566c5551597 0xcd41f74acf8a0a) (w 0x169614d85a495a3 0x267a569c1330cf9 0x18f256ac3fb0b56 0xcfa56bc133027a)) (q (w 0x7e42784ad984e2 0x1dca56dc55503d6 0x52431f4add84e2 0x1304373414995ae) (w 0x2b7e22f8ada95af 0xa2a570c1331129 0x4bc3424ae382aa 0x2b9e284833e95cb))) (q (q (w 0x40612687f30201 0x1982574cab10a9d 0x1962575c13f0272 0x195a576c13f029e) (w 0x19da577c1390266 0x2bbe5778659028a 0xeae33183ab0e2d 0x1c1a578c23112b1)) (q (w 0x10cc4cc4a3f947e 0x21b24ccc43713fa 0x1c62579c66306f2 0x1a2a57ac67f080a) (w 0x1daa57bc75b080a 0x10f421f83ab0646 0x53432c4323886e 0x4e431d4af9827a))))))) (q (q (q (q (q (q (w 0x1db257ccaf90c7e 0x78a57dc9530fb2 0x3bc39941e38046 0x3140044afd8dda) (w 0xe1c4314aff8186 0x39436e43878056 0x2ec43748638cf6 0x22543b6868290df)) (q (w 0x19bc1d087209603 0x27d628b89f49607 0x1e8a421c1fd1085 0x7c44ec47a38a2a) (w 0x286e04a8a1a93b3 0x23c21a6c51b0699 0x11ac2c748f188d6 0x163e0a98a7288d7))) (q (q (w 0xe24d2c51f1349 0xf8412740398266 0x15fe217857e87c3 0x29ce22f851909dd) (w 0x1a1a2f3c5210bcd 0x4cc56a4687845a 0x1c84510885695ab 0x253a582c66f0eb2)) (q (w 0x296247dc8fb004e 0x2bc44a494f845a 0x826104824a94b3 0x18f24fbc9f70db5) (w 0x4bc4cf4b07826a 0x226644c86589613 0x2c2e352812d0d15 0x115a586c12d1129)))) (q (q (q (w 0x102c4ee8b0f9116 0x2c1a204ca870812 0x19b2205c899025a 0x482336c71f074a) (w 0x14841d9412181ca 0x2c1e0f080088e3f 0x12fe39c84bf0e69 0x1b6e36d839f0dbd)) (q (w 0x1d843a584c70e25 0x31a589c8ef1623 0x131c38c4b15812a 0x2b9434f474f8e9e) (w 0xeca572c1490c9a 0x19ba58bc463094a 0x5dc4aa4b199616 0x2c6e096868492ab))) (q (q (w 0x96e124825b0325 0x97c58ec0e30489 0x19c4096868c963f 0x2774426881e9643) (w 0x8b44ca481f865a 0x284e1ff8a129647 0x18fa119c2330519 0x102c44c86770282)) (q (w 0x102e0e482868283 0x1ce244ccaf30d31 0x2c963ac8721073e 0x1baa090c1211459) (w 0x4f443246db8db6 0x31c0498a06964f 0x84c0d7824a940f 0x281e4ef8a069653))))) (q (q (q (q (w 0x29aa594c1d51651 0x2bb434b4a6b80ea 0x4fc3524aeb95d6 0xfe43d48aa495db) (w 0x2c1e583824c8f53 0x1a5a595c22b0ce1 0x6643084ad395a6 0x45e0a981168c23)) (q (w 0x17ec2e2877109a1 0x133c31a44d18c06 0x1346268844109a6 0x2b4c0a5813f0ced) (w 0x1bbc09f86988297 0x2b4e20c83ea8c6b 0x352583c26d160d 0x24d2413c0d9104e))) (q (q (w 0x1c220f2c51d03ca 0x278a28ec729098e 0x131c36c42298452 0x27445e47298dc6) (w 0x26404d84f6917b 0x1a8c4f68698926b 0x181630284288d47 0x9124f1c4c70e2d)) (q (w 0x170c2db827b0f02 0x1d364f1874c8f03 0x23ea4f1c1370cc5 0x12b42a048fb800a) (w 0x1b641ff8976965b 0x12b625687090cfe 0x1a6433f8b1f0db1 0x189e313883892ef)))) (q (q (q (w 0x1292597c21b1479 0x210c54a44a5937a 0x2cc651184a8952b 0x2052599c3af1275) (w 0x1f2a59ac26109f6 0xee422947cb9362 0x35c0f980dc9363 0x2ce641486c4966f)) (q (w 0x2cee25e84c10ea1 0x2cf609d81310c79 0x17ac59fc0ef07a9 0x295434f4b418eda) (w 0x1c2a52acaf90cd2 0x9bc54746358c6a 0x1a74098868295f3 0x198409686969687))) (q (q (w 0x4dc32b4b458cfa 0x1fc628d87f0968f 0x297e52f80ad0ed1 0x10a614d829d0851) (w 0x1cae39584c50e11 0x18124f6c5eb13d9 0x1816486845f060e 0x2d2619285ab11c1)) (q (w 0x1c4625e8b3b0e21 0x2c425a5c32f08ad 0x146c38887f10c0a 0x1cb426087088c0b) (w 0x29f628d8a7c8fe3 0x2d1a5a6c4c10eb5 0xcbc4564b478262 0x1a6409d8646915b)))))) (q (q (q (q (q (w 0x4c434f4b4f8dde 0x52e0a586f50d0a 0x1a1638584c50e6d 0x35a39bc7d70245) (w 0x10aa3ebc0a1017a 0x243422f83070a0e 0x141e26087388857 0x219c5a8c4311391)) (q (w 0x24f614d893c96a7 0x10dc5aac42b1621 0x13043964b578c0a 0x17a459f87f096b3) (w 0x7b406d83230bee 0x7a416a83350712 0x151c3ba8a7309e2 0x243422f87ed055e))) (q (q (w 0x1094150851b07e6 0x2d4c4338b57084e 0x2d5e58886050e22 0x117c2a38acd141d) (w 0x2bac0198b11121a 0x109c21282a116a6 0x219c21885d70296 0x18143888b570256)) (q (w 0xe240f487a48297 0xda40f889b28713 0x146c56684750722 0x146c28185370862) (w 0x2b2a1c4c5950712 0x140c2ca838908c2 0x118456643898a36 0x16541c488fd091a)))) (q (q (q (w 0x52c28d85030a6e 0x21621c4c8670c0a 0x146c281893d0856 0x123458843918862) (w 0x219c1c4839111fa 0x146c0a585030a6e 0x5945a5414b8c0a 0xe465aa87108713)) (q (w 0x109643386050862 0x2952215c54709e5 0xc8c23ac12b14ca 0x117c19a890a8647) (w 0x1fb45888b3f121a 0x272419185f70bd2 0x264c302851b07e6 0x230c30282730862))) (q (q (w 0x52c21287110fe2 0x293c122432390ce 0xc8c2818a7c8f4b 0x1bea0a5c6050296) (w 0x27c458843238f16 0xe4430243d187a2 0xe46433814b0886 0x110c1b783d10e21)) (q (w 0x18141c88427077a 0xe421b7c14b10ce 0x52c1b783bb11fa 0x50c33b414b8c0a) (w 0xdbe5a28b470cb2 0x198a1c8c22b0ccd 0x24da1e8c67f025a 0x1aa4369878b81ca))))) (q (q (q (q (w 0x1a62433c6730d1e 0x1b92485c67f11ee 0x261249ec6d9098a 0x27b4092498582f2) (w 0xac40bc84849367 0x6ec129837093db 0xbec3fc49f184f6 0x130437d4a0f860e)) (q (w 0x2b2e56b86d894fb 0x51c31f414b8296 0x27c413f41478cee 0x26464c886cc93e3) (w 0x52c212826d15cd 0x65c4c64acd8c0a 0x52c56688c304da 0x1a620a5c605084a))) (q (q (w 0x51a212c6ef101e 0x20f438b4147967a 0x284c41585ba8c0b 0x25ec50e88fe8b77) (w 0xc5c18688b49057 0x494189843e861b 0x17c42f4858b0bee 0x22186c30d07ae)) (q (w 0x148c10c89c30186 0x86c0e8881c8187 0x20760bb89ab0432 0x83c00480230371) (w 0x8c47448b583c2 0x19c0da88c291d3 0x248e1e589229427 0x1b263648a950d25)))) (q (q (q (w 0x2a5628885050b99 0x1a623ecc7d906fd 0x2b3638386c702fa 0x6d253fc51114fd) (w 0x112c29d432b8656 0xcac0d9444b8aaa 0x1c2419e890a8657 0x2942485c7070e32)) (q (w 0x49a528c1230eda 0x23b42c14ae780da 0x2cc60cb8b3091db 0x20aa47dc02311f5) (w 0x1d9c492482b881e 0x280c29d4b3d8f26 0x1d9c0924b458462 0x1f4a5a3c0e3135a))) (q (q (w 0x4923e9c00903ae 0x1c0634b4b81c6 0x22c2e44b538006 0x22c091436386c6) (w 0x1c52045c0ab019a 0x129a055c7570982 0x1c02a45c98606 0x2d562c5812680ab)) (q (w 0x5845abc88b08b1 0x7860f08a3296b7 0x215a519c8e9018d 0x1f7651684fb0fba) (w 0x215a5aec17707b5 0x244c598485789f6 0x22fa489c42f13a2 0x1cd245fc55502f6))))))))) (q (q (q (q (q (q (q (q (w 0x155415182a90906 0x74c0718aa28e6b 0x2d7e3ea837c9663 0x23d25b0c33d07b1) (w 0x26d247ac5550a16 0x17ac1ec46278c4e 0xbee17d82e68bd7 0xf525b1c8311185)) (q (w 0x2d9612687fd01c2 0x13ca5b3c0b91681 0x1b9a281c5030a22 0x1e842034b6983a6) (w 0x17ac30047a18746 0x5dc4614b6b81ca 0x25be4b78b3896db 0x2ce6211815b08a5))) (q (q (w 0x15925b7c7831185 0x4dc37a4b71837a 0x10442a74b7395d6 0x290c43c8b0096eb) (w 0x2c0452886dc96ef 0x128c17c88d69603 0x2bc628b8af08947 0x1f4605681370fa1)) (q (w 0x142c5bcc5350a75 0x297e09b8a5e96f7 0x1b644f8c19713e1 0x1cdc08280ef0b7a) (w 0x1b1c56380b914b6 0x5c43888b1102ee 0x2e454d86c696fb 0x11fa54dc7070152)))) (q (q (q (w 0x1e0a463c8c70586 0x11f416182b3004e 0x29c562811a96ff 0x2774331867f0f82) (w 0x2df45a781370262 0x120c0bc89d30dde 0x10bc384819716fe 0x113422286990e0e)) (q (w 0x10c44fd88c70d7a 0x274e58887110aaa 0x1b1c56481d31049 0x1c54241880502e2) (w 0x185c56486c6904b 0xdfc01585df1236 0xa8c23e82c30566 0x274c36c8a9b104a))) (q (q (w 0x116c22f8715067a 0x1c242aa89fb118e 0x10c434c8707085e 0xace35e8b110e22) (w 0x5dc3638ac714b5 0x296c36342c382e2 0x173223ec17102ee 0x1554486841b0a8e)) (q (w 0x209622f8431085e 0x9b4377897d0cfd 0x1bba463c25304ce 0x2bc1bd490d958e) (w 0x2b6c489497d874a 0x9b4125491388be 0x1f7438c88d503a2 0x28b42f285af044a))))) (q (q (q (q (w 0x72437749d3815e 0x49c47581370c8e 0x201c0bb80670366 0x200433f89d30d8e) (w 0x2bc51685e50b16 0x1f0451449d3867a 0x1e24fdc19700ee 0x94c10d8915145e)) (q (w 0x27ec5a787a7084a 0x1a642aa88f90dde 0x65c0d981bb00ce 0x138c463881a884b) (w 0x1ff430b85bd1216 0x39409485830eca 0xcf434c84250cfe 0x6ec03387090e0e))) (q (q (w 0x2ad2212c1970366 0xe4c22d84250152 0x10960cb880702ee 0x2b1c33f88a90ddd) (w 0x4a446a80e50436 0x138c30e858b0b5e 0x206e36380b9067a 0x16f426e88c70c09)) (q (w 0x4a42c187650c2e 0x7444d7824b01c2 0xe4c0dd845b1036 0xcf43c181b300ce) (w 0x65c38a89d30cc6 0x1c1c36380b90e2e 0x2df40988ac49037 0x2df2454c2630dde)))) (q (q (q (w 0x1af2463c6ef0262 0x231c33f48a99152 0x22a412787c11166 0x198c212881b02f2) (w 0x65c489871513a6 0x1a64383842f0e12 0x2c4438884310e2e 0x4ac53844258d7a)) (q (w 0x17bc0918953167e 0xcf4077856b0bc6 0x116c1c981b89037 0x92427181710322) (w 0x16b42db861b040a 0x3bc19e81d31036 0x1c1c05c842f0e12 0x241a454c6990862))) (q (q (w 0x6bc4c748c78aaa 0x29e40b18007051a 0x86c11281d10cc6 0xb0c23e82050dde) (w 0x2e438b842f0aaa 0x117c34c84310e0e 0x29c459f42c382e2 0xcd444e447d86f6)) (q (w 0x17bc091812b08fa 0xb0c2d6856b0bc6 0x22a438a845f118e 0x1c1c2aa86c70172) (w 0x2c4438882b30862 0x109436c80ef0d7a 0xb0e21787090d32 0x2cfc1f98a990a9d)))))) (q (q (q (q (q (w 0x25f4117866288fb 0x28dc23e85ed0bc2 0x138c27c860503a2 0x155440d861b09ba) (w 0x116c0bb86990e2e 0x1c1c22f8715067a 0x11f621787090862 0x231c23e80a91235)) (q (w 0x109436c82c302ee 0xacc3888b110d7a 0x168c0c942b38aaa 0x114176819385be) (w 0x91459f83d90346 0x186c2b685ef0492 0xb0e07784e30c3a 0x1b1a16fc231146d))) (q (q (w 0xb0c0e882df03a6 0x1a6422d84650926 0xb7e3838715067a 0x112425188f50e49) (w 0x246c36388a9088a 0x6e4001802b033e 0xb7c1c9848507c6 0x10bc15987090aaa)) (q (w 0x67e21887150db2 0xaec176849b0521 0x924564803f06be 0x27041bf8b3f07b2) (w 0x17bc2d986170252 0x16b42d4856b0bc6 0x1b1c05c81d3040a 0x1c340cf817102ee)))) (q (q (q (w 0xcf434c86d901de 0x1c2421887070e2a 0xf1c247419f885e 0x155429d85390523) (w 0x1c4c0cf87608577 0x117c588419f9186 0x2a2438c42df8e22 0xd7e13d892504a6)) (q (w 0x21b436382370cc5 0x108c33f43939172 0x24941af82570e32 0xe4c3b285bd04f6) (w 0x1bba1c9c1370436 0x8f433183930476 0x3bc15984310e0e 0x10bc38486990db2))) (q (q (w 0x16042564393833e 0x117c38c83d115e6 0xa242e6827104de 0x29fc22582bb0782) (w 0x1c1c21785550a0a 0x67c15986990862 0x141453642bb8726 0xacc15d8555084b)) (q (w 0x2cb215dc393033e 0x13e438c845f04b2 0x14f429c8a47123e 0x11dc50a86c688fb) (w 0xf041af85cd043e 0x11f4282853b0886 0x1d9431985bd0ec2 0x155409b886d0b06))))) (q (q (q (q (w 0xacc21887070e26 0x1c2434c86d901de 0x1bbc1c9819f085e 0x109433142bb8576) (w 0x67c15985550576 0x1d84389419f8726 0xd7e09b886c8577 0x19fc0ae8265151d)) (q (w 0x1c1c21787091002 0x67c15986990862 0xe4c49186628727 0x198a212c2b30aaa) (w 0xe5c1e58953015e 0x116c0b8881888fb 0x11fe2aa847f0906 0x13740b8845b0901))) (q (q (w 0x177c2d7861714b6 0x11fc151837f0bca 0x14dc36384f90172 0x1a642aa83cb046e) (w 0x1c1c38a833d0436 0x11fe21787090862 0x1af44b880e106bd 0x1094240c1d10dde)) (q (w 0x11942c5861709c6 0x247c2f285df08b6 0x198c0fa853708fa 0x155438a833d08fe) (w 0x10c4383842f0e12 0xaec0cf82b30d32 0x11fe4628710884b 0xacc15d8431078e)))) (q (q (q (w 0x117c3884485884a 0x121449c448f8576 0x10961598555084a 0x121619e896308f9) (w 0x116c242847f0e29 0x14e41e3891f09f2 0x155415d84250a7a 0x10c4383842f0e12)) (q (w 0x14ca15dc2b30d32 0x10c421785550782 0xf1e4de819c8783 0x123c1e08595033e) (w 0xaee38882b30576 0x14ec221854b10a1 0x26f417e43c18aaa 0xf0628583c0884b))) (q (q (w 0x11fe0cf84a50e21 0x12ec0cf84250e21 0xacc38883c108fe 0x28141c98480884b) (w 0x198c2f280af0b16 0x14ec536839708fa 0x67c15986990aaa 0xaec38a842f0e12)) (q (w 0x116c38884310e0e 0x1e5435e42b3884a 0xace388819f0566 0xacc0cf89bd0a69) (w 0x2ca4143419f8e22 0x2b9a159c2630aaa 0x18f415dc657015e 0xe4e095816502c6))))))) (q (q (q (q (q (q (w 0x2172212ca930e35 0x2b0223ec12b0b8e 0x183c0cf447f8842 0x11f4378869b14ea) (w 0x109623e86f1084a 0x1a6c09d89930de1 0x1a6a23ec4250c92 0x192423e8681025e)) (q (w 0x4d434d447d884a 0x1094324847d0cca 0x11f61fc843c884b 0x462240c76f0249) (w 0x8ec56744858142 0x126e1e488ac891f 0x12b654384a58f8e 0x14ce25b82e10ff1))) (q (q (w 0xfba2a5c3fb07ad 0x26c1aa458181f6 0x26d21b4c36907be 0x2e44e08a3d0a52) (w 0x18642f085f10b5e 0x1bca1efc33d0bda 0x39c2a545958f1a 0x340d488208a97)) (q (w 0x33c13f808b0316 0x7042af418b824e 0x2cca0d4c27d037a 0x14843f243b5876a) (w 0x171e09885ca8b47 0xeca307c1771621 0x6741d94665832e 0x1a2c09886a48d7b)))) (q (q (q (w 0x84410482188e0f 0x183c0ea821103e2 0x8260ea85a30cca 0xeca0c5c18b04f5) (w 0x1e0c1be8531128e 0x170403385dd0ee2 0x6ec13f880f0b7a 0x2a439083a5140e)) (q (w 0x19bc35281370eb2 0x6e403a81ce8423 0x19960ca805180a2 0x83410d80c30421) (w 0x199410482070416 0x7c411782090416 0x836118822d0df6 0x8240dc88e91455))) (q (q (w 0x4c43b4827c8423 0x7740dd82630df6 0x1a2c07086a504a6 0x94410881750f82) (w 0x75410481e10152 0x6e402788b483bb 0x774125824f041e 0x65c38f41dd8412)) (q (w 0x75410941e183ba 0x78610681e10413 0x65c0f081770765 0x13143a841dd83ba) (w 0x83619e886883c3 0x1bca107c2590f79 0xffc34442119686 0x8442ca42518eaa))))) (q (q (q (q (w 0x98c45945958dba 0x1cb407786e68ccb 0x1c7e4b888c28e37 0x59a273c4e71195) (w 0x15242a3841910d6 0x14bc26d837a8a8f 0x24dc2c287710bc2 0x15261d280ad1546)) (q (w 0x2c7a3aaca630f15 0x74c52e87698f7e 0xace11682b28edf 0x28f23c6c4c10c8d) (w 0x2c43dec37d0faa 0x25023f2c3a50fab 0x13ac2308a49093a 0x2492272c51909ca))) (q (q (w 0xdf2275ca3d0f9e 0x54c4f4480f8632 0xcc61a583309033 0xd2e211815708a9) (w 0x2aea40dc88d0a9d 0x4dc4af48218132 0xb4c4244851843e 0x24ea169c0d501b2)) (q (w 0x14fa1e1c3c30792 0x8f44f5850b096e 0x2e43ec89428793 0x21264a8837a8a7f) (w 0x1a7a435c7250945 0x22a6575866916e6 0x2a72456c3a10c75 0x22d64bd862d02b6)))) (q (q (q (w 0x1b0217fc2ff1411 0xbe42e446c183ba 0x1726581873885f3 0x231e37d8ab904f9) (w 0xc9e55683270e71 0x2c5a159c2b31185 0x7bc1098a37035e 0x155428489e108f2)) (q (w 0xd140a548cb8a9a 0x232e13888ca868b 0x2fc06285470869 0x253c10b84790392) (w 0x155410989051196 0x49c3f64547845a 0x2ab421f86030b16 0x151c004885b00ce))) (q (q (w 0x290423c81c90256 0x2b644a782170152 0x84c48283f303de 0x11e6307822d0aaa) (w 0x1c5a2a3c4c10db1 0x272a307c7590982 0x19cc4cc8a590ef2 0x1aa409984330e46)) (q (w 0x57c11948cb8e62 0x2d2432a81c91196 0x1aa420280e30266 0xc943bd42338e2e) (w 0x55432a86731332 0x1a3c591812b02b2 0x1aa438b87230466 0x1c5a119c7310866)))))) (q (q (q (q (q (w 0x195435480ef1692 0xfe4591812b02b2 0x1d7c15986eb0466 0xc3438b440588f2) (w 0x39c3af83f90d52 0x1dee15986eb0d1e 0x1a3c3bd81330d51 0x1bac3af8233080a)) (q (w 0x287a119c4790566 0x2d1442d81d908ca 0x8b42aa8177146e 0x11e40d786bc880b) (w 0x7ac0ec89c708c6 0x155410b82151356 0xd5a35ec22d1392 0x129c25d829f060e))) (q (q (w 0x6c40298465086a 0x10140278479143e 0x3040688009168a 0x290435e89c90f0a) (w 0x7640bb85550bce 0x14e1168b11146e 0x234c41e84c11441 0x272411989fd155a)) (q (w 0x92456540d1890e 0x38422086030ada 0xa7c031811d155a 0x2ac42468397079e) (w 0x12742a680d111ca 0x1df40c8880507b6 0x2d4c5198a2f0056 0xa044e482b3018e)))) (q (q (q (w 0x7b40f781d11482 0x14c0b38a3703b2 0x179c0e4812b0d7a 0x8b458881770aaa) (w 0x10a4023811c80c7 0x11e42488405009e 0x3144028b450012 0x18c219838b070a)) (q (w 0x7240f6805302ce 0x179c51b82811482 0x155435e8b1102ee 0x2c42023c22d1392) (w 0x11c14682890502 0x230a023c8c3045a 0x72414640538b46 0x179c4c0406382ca))) (q (q (w 0x87c10d81bb1186 0xe84058837c818b 0x241408983e0818f 0x34613389411212) (w 0x230a08ec7691129 0x2a408e41b18392 0x145c4fa821703a2 0x2a641444217846a)) (q (w 0x136c552422d845a 0x1ff43198245167e 0x1e4c07785830b66 0x67c023423387f2) (w 0x7540bf42819626 0x1a1c109417f846a 0xace28b823503aa 0x78a183c9df1185))))) (q (q (q (q (w 0x278c34c41e3804a 0x82628b820886af 0xd1e14e83471341 0x12b21c2c5150b11) (w 0x1234208438b885e 0x11e0238b1287c3 0x19f434b812f0c89 0x147c4f64147828e)) (q (w 0x1046117886e880b 0x2d12214c15b08fd 0x4f45a444798a2e 0x5ae0b5859e88ff) (w 0x2d1a248c4311419 0x8943f2449d8262 0x1626218881e89b7 0xcc2090c0af0241))) (q (q (w 0x14442474331853a 0xd1e2198346891f 0x482288c2311251 0xa7c1984121825a) (w 0x167e290881c8663 0x19f6000803d1285 0x139e27b84e709e9 0x13d6154806d0a7d)) (q (w 0x18941b484e509e5 0x1396133824d1082 0x1a4a29fc39f0701 0x1ec45544625906a) (w 0x1af60dd8a7a8d0f 0x1d7e023842f1625 0x10c40ae83930d01 0x1d621c9c12b133e)))) (q (q (q (w 0x1da614086818982 0x1d5a3bdc4c10501 0x19bc34587210242 0x5740b1875f0e5a) (w 0x11c58984310fda 0x1dd2090c77b0ed2 0xa8c3a58a731106 0x200c3f483350ee2)) (q (w 0xe9405788eb0b0a 0x2af433786510726 0x5740b1812b0e5a 0x1dec090872102ca) (w 0x1fb43af82810ed2 0x48658980470862 0x2cea1c9c27112c1 0x1f6a090c2810242))) (q (q (w 0x19241d280af0632 0x19540958b130862 0x18f407281630c76 0x484036864b02ba) (w 0x5943af87ed0502 0x5dc1164121808e 0x155409088c31622 0x279446141219626)) (q (w 0x8d428b822d03f2 0x85a0b2c121128a 0x1b9c3ad86a516da 0x57409581210d16) (w 0xa042608b1102ca 0x5945b6820882cb 0x5fa10bc121046a 0x59409085170566)))))))) (q (q (q (q (q (q (q (w 0x14440904165842e 0x112c458417f82ca 0x48411a894f0a16 0x11e023817f02ca) (w 0x1cc2090c33d1175 0x2c6c33441658722 0x394186417f95de 0x664482819c842f)) (q (w 0xd4427884050012 0x146c1a28a7308be 0x240cc819c845b 0x101428488b706a2) (w 0x12ec46b423588be 0x2c4411a822c8503 0xdba116c8c30e22 0x47a11ac12b0236))) (q (q (w 0x12608381030092 0x36c06c815f0069 0x1c2407786d88207 0x1c03c41078d32) (w 0x18943544079800a 0x1bec11087588567 0x88449243458d9e 0x1a940e2863e8723)) (q (w 0x14462de89f089e3 0x1bb2312c3f90e31 0x986405867b04c2 0x1c22024c0490235) (w 0x264c57246258c4a 0xf8447a464994aa 0xf862aa850b0a6e 0x168a32ac2590f69)))) (q (q (q (w 0x116c23184e303a2 0x1e1400446ed89b2 0x1d7e2aa822f0822 0x823b4c3bf071d) (w 0x1a923bdc505113e 0x1e161a286cf11aa 0x1aa2028c19900a1 0x1e923c9c6590456)) (q (w 0x15fa3d2c67704ae 0xcbc45a457f82c6 0x98c14547b19522 0xcc619889dc8517) (w 0x108c59c88611095 0x124442683308f6b 0x293c40b43318c5a 0x16ee0e985ba8fcb))) (q (q (w 0x29b23f4c33d0be9 0x198a405c517046e 0x9c4532481d898e 0x20d613888b2903f) (w 0x20f63658b310d39 0x37c0f680a30201 0x21be21787f09097 0x1a9c0c8842b094d)) (q (w 0x1a8c12381d105ae 0x1e941eb8335067a 0x1a5c4b380e704ae 0x16c41f986770d2a) (w 0x2094588442b8bd2 0x1e96557867e8d47 0xc5c38a48838846 0xf541eb899f067a))))) (q (q (q (q (w 0x17a43b280e50262 0x22d62628688913f 0x220e1f9889f1105 0x40244fc8b50cfd) (w 0x185433d48cb9436 0x234e07080e5149e 0x208612788210495 0xcf4472c4c10ead)) (q (w 0x13cc3fe819f07aa 0x32409480970b06 0x7d4054802314de 0x155459b822f03d2) (w 0x110c22383f30862 0x23e603387ed10de 0x23e2484c13104fd 0x1fb4437842311a6))) (q (q (w 0x2cdc11780c891f3 0x20c0328003000e 0x107c211843111f2 0x23e62218447088a) (w 0x12a40e58a3908c5 0xc02580c90972 0x20c042806505fe 0x2403a88c28097)) (q (w 0xd54279804b0046 0x7ec0f680a30a9a 0x23e406f80dd03ee 0x108c21784310aaa) (w 0x111c222841f0836 0x212c56b404b8886 0x9f410d825304ae 0x267c3b285bd1212)))) (q (q (q (w 0x20e260865080cb 0x110c223806500da 0x21bc21181470376 0x29f40cf804b085e) (w 0x19621187a5033e 0x1a5421585bd1359 0x212a042c6970cee 0x232a0e5c0df03ee)) (q (w 0x72c59b81f103d2 0x19434d863f010a 0x10bc21885550376 0x21bc22184470846) (w 0xc1c06440658096 0x2cdc50d88cb040e 0x7de0e581f10396 0x43c13d809f0f59))) (q (q (w 0x39c12b85bd0af6 0x1a5c0fb86950856 0x10c42aa869b0cee 0x110c22383f3085e) (w 0x108c025814710de 0x179c064409f80ca 0x28c58888c313be 0x110c22380df01ba)) (q (w 0x1b0a073c43100ca 0x296c33c86c50b96 0x15e410d81710416 0x16143b285670b7a) (w 0x7cc06b80a914a2 0x111c2188a6f01ce 0x12c0a3886f0886 0x27e04f80650846)))))) (q (q (q (q (q (w 0x72c59b8a190c29 0x27c46181b5032a 0x110c223842f00ca 0x8bc07340658846) (w 0x1e459b80230192 0x111c218804b00ca 0x16f42e5404b8886 0x1a5c34a842b00cb)) (q (w 0x201458840798cee 0x293c33d409f9186 0x2d9c33c40e781ca 0x172c362410f8cf6) (w 0x2d042f880b90b8a 0x1dd437141cb92ce 0x1b0c26284f50dca 0x43c0e586d90c86))) (q (q (w 0x7a40fa84f3066a 0xfcc3e382d50592 0x29bc10d814700f2 0x43e2aa84230862) (w 0x1ba4036833d0b9d 0x1920fbc6d90c86 0xcf437e80659106 0x1f920e5c3f30396)) (q (w 0x72c33c868d0172 0x1e4073810f03ee 0x108c1f98555028e 0x43e10d843114de) (w 0x43c0e5c0330f8d 0x27a087c04b10de 0x43c3e382d50592 0x8a45b8409f8096)))) (q (q (q (w 0x1ad43ac849d0ba2 0x234416c868b0e82 0x13042de8293066e 0x160c3b285cf0ffa) (w 0x43e15b88e100da 0xcf458888250ca5 0xfcc4d985cf0c9e 0x19020fbc423149e)) (q (w 0x17bc05480b90f02 0xc5c2aa83d710e2 0x43c31e825703ee 0x108c4378a4f07e6) (w 0x43e0cf804b0066 0x43c31f84f10109 0x155416a80330a7a 0x12c43784430846))) (q (q (w 0x2b2c04f843114de 0x51a042c7ef0f8e 0xcfa04fc4230396 0x220c2de88c313e2) (w 0x86c0fa836909e6 0x286c53780d9049a 0x2413580a303b6 0x110c22384310aaa)) (q (w 0xc404f808510de 0xb4a087c04b0f8e 0x7b40ea81e90192 0x43c003826b0202) (w 0x107c211842f0862 0xc404f8085088e 0x1fbc3f6804b0f8e 0x290c4314031906a))))) (q (q (q (q (w 0x1a5444d89668097 0x29bc27984e5066a 0x1a545b285de810b 0x1a9c19e87e512a6) (w 0x7d435483a5010a 0xa2410d823b03d2 0x19dc32c869304e2 0x29bc1f985550d3a)) (q (w 0x196a042c0470d92 0x48c4be8141103e 0x17c42f6858b0bc2 0x1b2453783f307aa) (w 0x111c0188085008e 0x27e218842f0846 0xaac1eb82a505b9 0xe942c188a70ffa))) (q (q (w 0x1adc36886711172 0xcf459087150e86 0x11c53783f3013e 0x108c2238031010a) (w 0x219a064c42f0862 0xfcc064875d0242 0x234c11d804714de 0xc404282710512)) (q (w 0x108c2238431085e 0x1bac0968b408193 0xcd404f868f0ce6 0x234c06484f309ca) (w 0x21436483f30aaa 0x7a421784230062 0x9c4144823b03ea 0x27e0238431088e)))) (q (q (q (w 0x139419a88691601 0x1522064ca6f09e6 0x20f436e824d01c2 0x199c09680c90e5e) (w 0x27c34186cb0e62 0x86c11d81e903ea 0x29bc2aa82710512 0xc404280470d92)) (q (w 0x10c42178423088e 0x27e260866e810b 0x172c40680c504f9 0x1bf4338868d0dd2) (w 0x16f458883d5067a 0x2c042c187650ffa 0xfcc2188a6f01ce 0x108c018808506de))) (q (q (w 0x22ec09140c5885e 0x13042b387848193 0x92c09181d10b0a 0x261c0cb80e116f6) (w 0x110c2aa819f1186 0x9ac211808506de 0x10c401886c914de 0x26f412540e78fda)) (q (w 0x1c4413580e703aa 0x1e603c869c81cf 0x1b72080c6a30e21 0x1a0c39786cb1662) (w 0x1b2410d8079018a 0x10bc2aa8af112b2 0xc4042836f0886 0x10c40738a6f0846))))))) (q (q (q (q (q (q (w 0x1524365410f8202 0x1a0c333872f0e62 0x25bc03c804b018a 0xdbc21785550d92) (w 0x29bc2118031010a 0x43c080843101ce 0x2c043b385948243 0x2141b7842f018a)) (q (w 0x40407384230062 0x198403286568397 0x72c0578a530cce 0xc4042836f085e) (w 0x10c40738a6f0846 0x17bc3c040658202 0x195c19e83d504ae 0x2bc52986670cc2))) (q (q (w 0x12c537836f0152 0x3140b286f28397 0x10c42aa80650396 0x214018842307e6) (w 0x43c217810101ce 0x8ac03c40c58242 0xdbc32c86970d52 0x1d7459586fc80f3)) (q (w 0x43c03c8065018a 0x2140738a6f0202 0x10c42aa84230062 0xc540cf4031885e) (w 0x19619e83d906fe 0x17842c187fd015e 0x10c4537886d0b0a 0x21604f866280f3)))) (q (q (q (w 0x2c443138a390d9d 0x67c260872d0eae 0x29bc217890503ea 0x230c2a784f90862) (w 0x130419140c58062 0x19fc12b86ee81cf 0x12c06280e70203 0x2a62062cacb085e)) (q (w 0x1802087c55502ee 0x43c36788390f7e 0x1a2c39687570262 0x67c26088c31622) (w 0x10bc025843114de 0x1fbc56580c504a6 0x31456f8b10818b 0x27745ad410f8e22))) (q (q (w 0xc408789608243 0xe4c062c7ed018a 0x220441c410f8062 0x159c2c185b3147a) (w 0x20d406241658b0a 0xe5c47a89f88397 0xcf42c285e106f6 0x1b4436586791002)) (q (w 0x20cc4da41f78cba 0x81e30b85b31072 0x230a105c58311ca 0x4a40a0806712ea) (w 0x1cc2114c04b1602 0x94c112854f0a16 0x199c3978839147a 0x29bc01881f70416))))) (q (q (q (q (w 0x160c2d9810f0096 0x67c11485850ace 0x72c21880470d92 0x82e21780c50fda) (w 0x254c375839711e9 0x197c36e86e9145a 0x8a42c285e10416 0x43c3f68a6f0062)) (q (w 0x31402386c9085e 0x1b92105c1cb0862 0x89416d86eb0782 0xcf439b8b6b0436) (w 0x1ba433d86c3025a 0x1fb4025865f0dba 0x1b24537810f085e 0x67c21880c5008e))) (q (q (w 0x8a610581710396 0x74c10385a90409 0x1fb4025803111ca 0x1b24537810f085e) (w 0x67c21880c5008e 0x8a410581710396 0x1cbc3f18b0c8097 0x10bc02586830cce)) (q (w 0x72c364810f0fda 0x5c421880c5008e 0x1b240fb82290416 0x11c3f6810f0396) (w 0x29bc018842f018a 0x1943f8404b8862 0x10c4537842f0156 0x16142f085830ffa)))) (q (q (q (w 0x41c260871a80cb 0x46a032c42f00ca 0x56c13a854f03f6 0x1bcc09b8ae70c96) (w 0x41c07786cb008e 0x12c018842f01c2 0x46c51a86c4818b 0x7d40fd82890092)) (q (w 0x4ac48282750a9e 0x194062835f0246 0x29bc018842f0aaa 0x46a032c04b0862) (w 0x7ec10a80490126 0x241413a854f03ea 0x316333876d0256 0x17841ec831506fd))) (q (q (w 0x3142c185850ffa 0x197433880ef067a 0x155403286630cce 0x29bc217804b0062) (w 0x2bc04240658862 0x1fb42188a6f00ca 0x196025803106ca 0x316025803106c9)) (q (w 0x16a2087c1370df5 0x19c40778a3d040e 0x136c39841cb8cce 0x2a8c4af80ef0632) (w 0x1304087875703a6 0x4dc03c410f885e 0x1c2437781070e2a 0x20a401881cb021e)))))) (q (q (q (q (q (w 0x10c45378843018a 0x1963f6842f00ca 0x9cc0ae8a8d0511 0x142c025803100ca) (w 0x2b2c02580311316 0xc24030812080cb 0x1940ab8031023e 0x4ec32040798096)) (q (w 0x4ec32540c58d8a 0x143c03c410f8de6 0xc413a80a50a9e 0x206a025c04b00ca) (w 0x230c388819704d6 0x2442018c04b0062 0xe9432c404b8c6e 0x148431040658d52))) (q (q (w 0x4861ab86ee80f3 0x12c203cc23700f1 0xc3c3bb41cb83ea 0x17dc2c285e106fa) (w 0x167c3a641f78eca 0x11c37f825701c6 0x48c054868f0dd6 0x81e34786eb01c6)) (q (w 0x1cec39883fb0619 0x29bc21884330e2e 0x38c10386d31172 0x81e461868f0dd6) (w 0xcf44a987ff12cd 0x8a622f89348417 0x2152149c2c106c5 0x98c4c642a58936)))) (q (q (q (w 0x194409d86a4856f 0x31434942c18df6 0xcf41ef8b3e818b 0xb5627d89b48593) (w 0xb6619e80ef07b1 0x862087c10f0d39 0x2894354421983aa 0x1c8c3ae87310ce6)) (q (w 0x1c6c1af866e85b7 0x2bf443642dd8d4a 0x12b217fc6750d56 0x5e448343078062) (w 0x9e426a85408613 0x2fe05f8968866f 0x6721abc4c10cfd 0x134c2ff419d832e))) (q (q (w 0x2b43b6435f899a 0xd9611587dc86c7 0xa32198c15b0661 0x8943ef436982aa) (w 0x23721c9c0ad126e 0x3444e740fb81f6 0x1e0a068c19713aa 0x80a1e0c0290046)) (q (w 0x223429c43df844a 0x10ae2aa81970a6a 0x111e58f87bf1695 0x69401d805d0325) (w 0x1ff4088824707ae 0x85201dc57d0b66 0xdd202ec2370a2e 0x96412341938a1a))))) (q (q (q (q (w 0x91e1368a16834b 0x1da24dc06d1679 0x58c587449d82f2 0x12c629a8a38895b) (w 0x48a25cc0470fdd 0x207433544cd8cfa 0xb2c42a44d38d22 0xfe410742cb8296)) (q (w 0xfd41fb87ea841f 0x13964c1864089ab 0x99c15b85091399 0x155c0188434856f) (w 0x13c42d80ff0ae2 0x99c0cb824b130e 0x1a64448870a89e3 0x141c1cb889089eb))) (q (q (w 0x36c1cb84f50fda 0x12c2068167064e 0x5e43c18067003a 0x118c27880090782) (w 0x92c4cd81ed01a2 0x261c0cb80e10226 0xadc1338841067e 0x273c141812b0392)) (q (w 0x12c3ca87108097 0x14d40cb89d88097 0x230c133804b050e 0x19bc05886ce8097) (w 0x199c1d2873081a3 0x44e1be837f067a 0x134a0b3c8df0155 0x10345414267815a)))) (q (q (q (w 0xade27b80aa8507 0x4a20b2c1650245 0x2e40778ac9148a 0xb161628482867f) (w 0xb12278c5030155 0x2932162c513091a 0xec44ac426784ce 0xdac05543b18a2a)) (q (w 0x13de45580aa89eb 0x285a281c7e115cd 0x10bc204450984c6 0x10261b781470256) (w 0x1fbc09883570e0d 0x203c4a141318fda 0x180c2fb858b0bba 0x76445f43578172))) (q (q (w 0x15544618177152e 0x1c44588845f045a 0x2274274830883b3 0x8b42aa800514f2) (w 0xa7446444e988be 0xb422f81ef0b9a 0x143e1168555152e 0x117c28781ef0041)) (q (w 0xa740f785cc8043 0x155422f8021118a 0xa6c1404021845a 0x10bc018822d118a) (w 0x1694140450f88be 0x143c016828188be 0x2a5c010836b152a 0x8b42aa88c309d2)))))))))) (q (q (q (q (w 0x76422f842f0062 0x2bba010c7111622 0x2482016c12b15f2 0x15c56141d98392) (w 0xcb4173804d13ba 0x36400f80de80af 0x15545368a3103f6 0x7e11e844d0892)) (q (w 0x8f4536850d13b9 0x1bea00fc01f0aaa 0x1dbc33f40df85ba 0x1c6433186c70db2) (w 0x1d5434542dd8d32 0x1d6c337872d0d9e 0x46c260836b8d4a 0xdd419a835b0136))) (q (q (w 0x10bc0cf802113ba 0x7cc22684450062 0x7c218823103e2 0x1b9a1adc44903ea) (w 0x1d6c37d872d167a 0x6dc03384c10d4a 0xbe44618477032e 0x47c0a0871110d6)) (q (w 0x73c1998859060a 0x1114018842f033e 0x7cc11d821b089a 0x14dc166801f03e2) (w 0xd6c224855503ea 0x10bc435871083e7 0x1e5446142cd8062 0x7cc29d82cd08ca)))) (q (q (w 0x11aa17cc5550892 0x150413e82270356 0x18cc2de83fd04f6 0x160c3b280c904b2) (w 0x1b9c0578137067a 0x1cb435a80df0e36 0x1fb43ad86fb0cde 0xbe453784bd0982)) (q (w 0x13e400f80310862 0x155422481f30a76 0x252421780ab033e 0x11240f9853b089a) (w 0x7cc29d85050aaa 0xfc5550892 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(12,1324114368224616471),(15,136904298979537),(16,16309297375),(22,1121502420288675873),(24,16980386015),(28,2535548817783202240660741470543901),(29,567608602161276519391595796357003050434577),(35,1581239),(36,544759510679549847462585991314),(37,139102583791803),(40,1058451477293744267),(41,127005875388566),(42,96768768565387),(43,4564086920333080235047883591852177),(45,61057026490673648194666635),(46,1121496924475826326),(47,12987052816778052313120),(49,1013416031379906705),(50,1116976276444995614),(57,193138594659002634868287946758),(59,8670811983992216232071),(60,1121523313090437255),(65,9664323600),(66,1245208),(68,869298093920854161),(69,708186330525489717430808944659),(71,916177787583101432530488442964),(79,10201194520),(85,1982578),(95,1107986125392388231),(97,7932924208295196278922),(98,864791193677381665),(99,12618009843414642122777),(100,27808651527870649867649046),(104,819738702582046743),(111,86446239747655516593979479),(115,864776895664201787),(120,5821668117791996939387748397580320),(124,8670969634721742692491),(125,986394433817034909),(128,864776895597092923),(129,534850550383536969121187135622),(130,3383607),(131,119859250315291),(135,981890281547448353),(137,846825948315481241548315213846),(139,56825306493165181198278796),(142,37781108803955435071840278),(144,105563317452833),(152,12886179873),(160,85772108693537),(163,105563586428961),(164,85771571437601),(165,133605495619799),(178,3914940843157395123115444261830678),(179,15503966322),(181,3911160127781303812106),(182,194620672491619),(183,2535548817784198423396313706332194),(185,1324114368224616454),(190,26296202859679909463449614),(191,1008892088638775327),(197,239478555724302879372056982676053456799775627191435274),(201,9187469459386929922196),(206,1135036313881764015),(207,15101321294),(210,11585118263981107396634),(212,960738188240665845361017094161),(216,12953460881),(227,33853612518724932483694608),(229,16980345017),(236,9187347839653445312657),(238,102816619552880),(240,15704391759),(241,1094477526070321287),(242,1094498968963309715),(243,1094477525801844870),(251,710606902247952746125117874198),(259,708176664100139236426242064415),(260,1121499123901980838),(261,284754017687192385712879280150),(262,86744892187379471762055193),(263,309514329630111447007919161370),(264,981890282352754721),(267,29319845736435318991872029),(268,1107988324952621206),(276,9076892588182670106771),(278,1990871),(281,2535585955985303143781221217329166),(282,66498004475290311619412001),(287,9187586568371209511065),(291,9335110950025614975133),(296,9298212941231439978587),(301,6369414459848823588067810228781066),(304,1135009371148263485),(307,1013393482733314071),(320,76171477315286115515318470),(321,1139534415481421978),(325,106115422879904),(327,12027736546106405347334),(328,1121524415756771545),(329,136128400686889749762659555718424179056646),(330,3579064710499651502097),(332,14499591248083033849922),(338,8302034753797307441297),(342,9076798001594171072659),(345,1116998272918429726),(346,74357424408490929508499590),(347,1108009767241400434),(349,5801155429879026014521381324292113),(352,105562780860449),(353,2332739577330310856690096788619295),(354,1121523315372531878),(355,9076847545038497456278),(356,299616249518986732075724759071),(357,1094498419341975761),(358,124259915260113),(361,66800678634040638034854036),(362,916113412467674390415538610231),(364,104576326557677776622018591),(365,846825949201222249091968204888),(366,76169189644257962249576526),(367,1990883),(378,279803768724115271212572344337),(381,121510666264714),(382,129207784546474),(383,708177872841491408119566884896),(387,139103321661585),(388,9150693073077031788679),(390,29319845736435318991872026),(401,864776897878794299),(403,15033565265),(405,1035927981665935530),(408,1013431976378736785),(411,7708107968795989421022639869624376),(415,284755831075917288663582760974),(418,1116998272918880313),(419,1139531116678127770),(421,9335065933272942092441),(422,1094495120403939478),(427,106690950599804599530684447),(430,1010270902270517682980631920690),(431,37783101264017565484982304),(433,86441553675610017862246425),(434,309521584070549423609721593878),(436,869295894964707481),(437,76170370235878679660855378),(439,105563586494497),(440,846779546095444138),(444,102265051004955),(448,36574286124867380446691360),(450,1121530462063755417),(451,14564253847),(452,8302034751047320739985),(453,1139534415480955025),(456,96718677800160054364004384),(457,36572035410387666330664985),(458,74357129256082150528745622),(469,1116976276981882958),(470,2434136767347830231678982132613144),(472,1139547609352470712),(473,1917158),(474,1139539913442271447),(478,119311441690777),(480,1058448728514551943),(481,1139539913442271385),(482,136903761952921),(483,138554237534395),(484,9335174026812435423385),(488,702645109988270111),(493,1040455772025577638),(495,11437526291493953937430),(496,9335174024612808450264),(497,9076838540038198575238),(498,37783212025546253091168285),(500,8929282601297611768013),(504,999919527894032538),(512,122408351372412926619615298),(514,1040455773166362759),(516,1013430325567782945),(517,869298094524981393),(520,135252212392083),(521,121510733349021),(522,139102986403957),(526,8302034751044568981649),(530,14362001441),(532,8301958157414907936913),(533,9187537022178104402095),(534,1135028616763613340),(547,37781108803955435071840270),(549,9187577550726460014753),(558,262466865186225991416331452422),(564,206716307021912),(565,33853944816841030470271010),(566,1544764912113598486),(570,8265010643115799937057),(572,136903694672038),(574,12987070831177367224352),(575,3579082724898160984081),(576,19647110820264355939172366),(578,66496823744058005826723980),(580,13282160193960348811304),(581,13282196222757367775272),(583,136905507012801),(584,1013428127618662560),(589,2535526529422292022065112981692433),(590,8671010148973494280327),(593,1062978719844090065),(594,9335065933273814474897),(598,8302034746649475555481),(599,309519165997517732023195992098),(600,8523238035801391882410),(602,14905473674646081077292),(604,1499200),(606,107),(607,15436873824),(609,1035930179346415643),(614,26125345419253054536899987026500122338348176130054),(616,36574175444400737622622240),(617,123709487775768),(618,117269494288334069109948482),(621,36574249186331140179812377),(624,13651113095329869389874),(626,819734300642762767),(627,8966135548799899549850),(629,309519768837001462063827255318),(630,3579060206902842753046),(632,1139547609016713330),(634,1108009767442727026),(635,16711925874),(640,1328616868608802850),(641,195611150781955346336275677201),(643,15033172047),(644,1058452027854946479),(648,124528030232290790432243744),(654,15436824666),(665,9335110967619747274927),(666,12550873258),(671,36574286124867380379582496),(675,12483174458),(677,12765583798203610259485),(684,14351864145614343323654),(685,4464580488031405129753),(686,14499438098204019736582),(687,1747451633954258978),(688,14942159955973048975366),(689,15089733908562725388294),(690,1842027226129039394),(691,3449143),(692,3481969),(693,3514655),(694,3547451),(695,37783212025555599678210098),(697,3547409),(698,3514649),(699,3547417),(702,3416349),(703,1139534415481282713),(704,8117553796212875288733),(708,74357239909521693131063441),(709,3547423),(710,1769969632091111458),(711,1013431972486389905),(712,3187043),(713,3186983),(715,14647165200672710262850),(718,3350823),(719,4685689757393953241241532473016346),(721,1040432131183337622),(723,309521584070549424160954171448),(725,1292586425543950368),(727,3547447),(728,3383611),(729,3416379),(732,14020088512500852293692),(733,37783396492986988307603485),(738,3547457),(739,11806208973589243486237),(740,1008923974476628057),(741,11806208973589243494429),(742,74357941011906633402073300),(744,15052993570294320398402),(746,12618009843415447429145),(747,123158188392481),(748,3383631),(749,3187027),(750,3383639),(752,3449175),(753,3514711),(755,1040432681274704047),(756,3383643),(757,1292583126337929242),(759,3514715),(762,4464634531228745654297),(770,1135043461780512846),(775,2031736),(776,1058470171944280203),(777,1135030266030686301),(778,12550873242),(779,3416435),(780,3449203),(783,503638508511097502809358322311511610294306),(786,1135026959375114318),(787,287236849089221411937397956634),(788,309521584070535900715876286496),(790,1013431975707648145),(791,309517654212945806846964482062),(793,3416445),(794,123158187851809),(795,119857237680263),(796,3383667),(804,123158255501345),(810,37782916774043986778521632),(818,123708011667609),(822,8634040080387332194393),(832,16643981391),(834,15705309280),(835,11843354684208932642848),(862,96218407903247),(863,1324114368828596230),(864,12550856816),(868,117659959230487),(877,9150593984536695742522),(886,111834013960417611940257874),(892,15705047104),(899,85769423691809),(904,234),(909,981886980864598043),(910,135797739929686),(911,129205167079578),(914,16913375441),(916,15436562490),(917,15705260122),(922,574471886302310373981977960519),(923,16926990787607296603275286),(932,11806461178467179749408),(934,16644882552),(935,16913318012),(937,16644915320),(943,1004403333962866826),(944,1884273),(945,119311240405195),(946,3383583),(947,2629919),(948,75264709069012260095205526),(949,1117015863091658841),(950,10551947470165694996502),(952,3449209),(953,106115489857689),(955,12986944725439260139551),(956,2892063),(957,136905507037410),(958,8633913992245169733770),(959,4132449016665912737832),(960,8681480432176133911903036615426074),(961,1058448728514674830),(963,981870488190722141),(964,86441553801713007995387935),(965,10551947467966604615705),(966,9664602128),(967,40877493286866794838342464823359701023),(968,8228076619823022727303),(969,1116976274834137118),(970,134705946517679),(971,11437526296992653131814),(972,10551974489564368805902),(973,2629947),(974,309514328670813196232205615135),(975,1013430877135569050),(976,168796671290074395025922142542957067337753),(977,1121523864993988761),(978,1277980),(979,19647258394216945615552526),(980,37783211944481459865616416),(981,15503966423),(983,3514721),(984,9187491980680044454033),(985,12765583798204147130397),(986,626471714886888559583406825617),(987,309521584070549411513952895005),(988,120407060603014),(989,1562802403186180128),(990,284752808613717738307371589654),(991,2580767),(992,102814874558598),(993,37783211917454912755327005),(994,10884029409635961733186),(995,139103322218696),(996,1040432131049119914),(997,73450766923757856256327884),(998,29319845722916825407553568),(999,2629943),(1000,2398324453952576544793),(1001,968375087236464774),(1002,284752808613717738307371589657),(1003,65289927079803932852248712),(1004,1292580927314640918),(1005,26599578080260235488083990),(1006,309521584070549423609117614102),(1011,12654903332112488210463),(1012,36574286205931623916429337),(1013,14315123807345938333762),(1014,30),(1015,1572928),(1016,1785946),(1017,103366643826827),(1018,842269349062525062),(1019,1058448728581857446),(1020,1062978718233223343),(1021,2580791),(1022,3416411),(1025,26599578080260235488075790),(1027,1040432130981970062),(1028,1884190),(1029,1121530462734835865),(1032,15436611648),(1033,15436791894),(1034,37783211921949166198521888),(1035,2332704912893443004169322554933270),(1036,65289410557456870878118033),(1037,1139531664621789354),(1040,8043627195683057139855),(1041,1135043453391888414),(1043,55616491349509745386061958),(1045,73148535495879095664435357),(1046,129207784136843),(1047,1058470169058599051),(1048,1058448728581857422),(1050,139103321989273),(1051,16980476124),(1052,11585073225236054728730),(1053,1103514963975757970),(1055,1693481561116835896),(1058,1013431426891849943),(1059,7084252354570109820987),(1060,35063091916325800731099158),(1062,123709622509772),(1063,609134509523300706304889806998),(1064,2398324455051618361358),(1065,1121531562649387209),(1067,113643639274792352479641625),(1070,12953452704),(1071,1013431976446238880),(1072,1013431976714641568),(1074,12987016787981636993041),(1078,10551929440923711389721),(1081,309504657042854804172140847118),(1082,16577749207),(1083,1108012515953549478),(1084,1292566082363932698),(1085,75264709082526907604025494),(1086,16926990841650492131688462),(1087,11806479192865420607517),(1090,29319698144468883111936022),(1091,869298094524833945),(1092,1121530463204991160),(1093,123709622419609),(1095,29319698112917294823981078),(1096,29319698112917294823981070),(1097,6510223377),(1098,10551803340134145040406),(1099,7933050323380293140618),(1100,86445058993886516537311264),(1102,135256239522002),(1103,15704752156),(1104,1425487),(1105,16926990841650492131721238),(1106,26599578134303431016497166),(1107,26599578080272879938953242),(1108,123158188458017),(1110,5608458770086332391440),(1111,1589788262728417302),(1112,16711999710),(1113,123708011675801),(1114,128653330079772),(1115,133606435250386),(1116,10551929453568162258970),(1118,1108001519159402643),(1120,8043744298621432561863),(1121,174),(1123,96723363592960381469196320),(1126,1711502556964552764),(1127,136905506832567),(1128,12765561280205473407007),(1130,11437373169657520209951),(1131,1062978719844090060),(1132,1697892797673570336),(1133,284744042757759830836367278102),(1136,10551893412126692425745),(1137,1004403884255756423),(1139,8191340768109532520602),(1140,824254950485975175),(1141,36573216146123571549315086),(1142,1292596872448065618),(1143,15503966391),(1144,277331515939597768003812868140),(1145,7626953570371634206016490371997718),(1147,12765709898993713274909),(1149,74357867130350348140667015),(1150,139103053611165),(1151,73148535482366097423524041),(1152,1094504467595583690),(1153,9076843046386672410790),(1155,1117027963022098598),(1158,1116998272918601785),(1159,8523395679932774531207),(1160,12550750362),(1161,73450914551758589800177839),(1163,7969862735736417230984),(1164,1135036313882042570),(1165,135252212498582),(1166,96768433021074),(1170,11806479192865622130720),(1171,11806479192865622065184),(1173,139104932823227),(1174,1765467131706925062),(1175,3579060207452397232153),(1176,136905506881719),(1177,102816619405466),(1181,1139539913442230472),(1182,15704997946),(1183,15089945614032249954338),(1185,10551929453568162258958),(1189,16443252896),(1190,12987052816778589241376),(1193,12618090910408166268950),(1194,8634116660276856488111),(1195,284753715345052483775252078606),(1196,1139547611432943800),(1197,139104932823228),(1198,9335174021314206367904),(1199,16926990841650492131713038),(1202,9187586552975899164832),(1204,1107986125392363655),(1205,116009685147786),(1206,9076811512392046551190),(1207,1116998272919207993),(1208,1058448728716075162),(1209,1094503917571096746),(1211,11585393033590585540658),(1212,123615100291544634567647238),(1213,123709890822301),(1214,12618117929806504124441),(1215,12214460470),(1216,1490998),(1218,1040428282691068039),(1219,1058449279075868826),(1220,981904030141407378),(1223,1058470171877130378),(1224,1008906376451637281),(1225,12953297049),(1226,106115221422237),(1227,9298253517067185127626),(1229,103366643761299),(1230,544755278406032920444406988938),(1232,9335052420824927109274),(1233,4990044759108075033841701747089430),(1234,8523382168583801094294),(1235,98416425255046),(1236,102816082509963),(1237,1040432681274695830),(1239,6272586602631016144947),(1240,8302034753247283249305),(1242,111829918476942290041921591),(1243,11437499272096421175334),(1244,1107987225440993430),(1245,68010268631032906560807060),(1246,15772115115),(1247,65289410679054060817121425),(1248,12617969311018801094687),(1249,968374537145409671),(1250,102265051283483),(1252,1835104),(1253,12987070831177165439005),(1256,8670987648018593210506),(1258,1058470170803527855),(1259,8302034753246612160653),(1261,8523413698176957669511),(1262,123709286916241),(1263,96768768532615),(1267,16443203723),(1271,16644907225),(1272,96722736381154319414001696),(1273,8043744303020015943879),(1275,9150548933144977547322),(1279,963853889651286094),(1280,14295900304),(1281,1108020210857074854),(1282,34760233285634986286137366),(1285,1013430323420307610),(1287,1058467422225785007),(1288,1008925627905581208),(1289,11812552719),(1291,1058449279075877039),(1294,1013431426757615773),(1295,1117019716348993711),(1296,1135040155125457008),(1297,8043694750228364476572),(1299,9150548930945954291766),(1303,1107986675684991111),(1308,1040432681274720431),(1309,986391134543888539),(1310,11437499272096421175318),(1311,122601586999374),(1312,1107986675685179539),(1314,3039519),(1317,96768767647783),(1321,963872585039691799),(1322,123155504037921),(1323,12987052816778924785689),(1327,2398346975798534291481),(1328,134705141211319),(1330,869298093920878737),(1331,15705227350),(1332,103366643630227),(1333,1058442681200550027),(1334,9187586568371209437337),(1335,1753174),(1339,990912328639266843),(1342,12885549120),(1343,136905506881729),(1344,117570471175457090184601610),(1345,1013430877135978650),(1346,8302025743848803926161),(1347,1013431976714248337),(1349,11843327642267988451354),(1356,135252615291046),(1359,11806208971389213605905),(1360,11409866894),(1361,26296202859679909463449626),(1363,129205167055002),(1364,12987052816778924843040),(1365,128102769434758),(1366,9664471121),(1368,616568497505045712391198146712),(1369,1139547609889439897),(1371,12654858277971051143182),(1372,1134992875521056829),(1374,981870488190181403),(1375,119859250946183),(1376,66498483964537087903039633),(1378,103916398821404),(1380,111829881506892948957519927),(1381,1523770),(1382,64684246315537051739750414),(1384,990912328102002771),(1385,9335052420824926757018),(1386,3579078221848289452046),(1390,139101174235289),(1392,10551974491763392094230),(1393,869298093987963033),(1394,123155772473377),(1395,10551893412126692392977),(1396,5132066198221377662967195737981080),(1398,61579161247777),(1400,139104932790455),(1402,1134992874514653262),(1403,1134992875521319005),(1405,284753715345052498618726211606),(1407,118209782145162),(1408,86446239720617418101612566),(1409,963853890657984601),(1410,931007081019916737689854804024),(1411,76471457997153916479946886),(1412,10551947454772330766350),(1413,85769423429657),(1416,230),(1417,1818807),(1418,963868736749756550),(1420,85772108431393),(1422,11584825526706189361181),(1423,11585118260681968443421),(1426,1117015867252408409),(1427,12987016787981636984849),(1431,11437814554856864014358),(1432,284752505349182113926925770781),(1434,309521584070553915114117136413),(1437,1917007),(1438,309512515282083774287235506190),(1439,12765561280206010277919),(1440,27808651527885493341773846),(1445,10551803340134145040398),(1446,16912449615),(1447,105562780581921),(1448,14967038048),(1449,117657945956491),(1450,1950076232918024206),(1451,8302025739450220544153),(1452,14630469711),(1453,8302025739450220486801),(1454,1040455772025577647),(1455,1400667868462891030),(1456,12765664862997775466522),(1457,129205167063182),(1460,837732760126152755),(1463,129205166981262),(1466,1139544860841803964),(1467,539789007449265794708884676630),(1468,9187586568370605482154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c420f9c4c1033d 0x230c10d83450bce 0x1b9c16086510936 0x1a943ad86fb0e5a) (w 0x86c51c834485f3 0x2cf40e681d11622 0x1c6c37382f910e6 0x1b409d84c10eb6)) (q (w 0x10bc0cf8b590106 0x67c53e8031003e 0xb7c2e6413b8fda 0x252c218842f0aaa) (w 0xcfa0e6c44d0276 0x1944367845b00da 0x1304251872d0dce 0x10c4537842f0e22))) (q (q (w 0x4ec392819f008e 0x1fb40e680ab0062 0x20c323413b9402 0xb044c9868a8107) (w 0x18742c589431612 0x116c0558a2109ba 0x1b3c0ce866f1226 0x29bc475813b0e96)) (q (w 0x1c4401880830862 0x131c260808300da 0x244c588419d9186 0x67419e80ab0e22) (w 0x230c2188a6f0276 0x67600f84c10eb2 0x1fb40ce842f16b1 0x13040ee419d833e)))) (q (q (q (w 0x4ee0cf819d0276 0x230a0e6c7650a21 0x1c6c0d2413b8276 0x129c3fc81910dce) (w 0x15c4c984bb0df6 0x25f447b866f0d16 0x186c2b685e30bde 0x288419e84dd0c3a)) (q (w 0x1d6c3ac88c30156 0xb7c38887210e5a 0x1fb4166845b0982 0x7c09d832d033e) (w 0x10c42178445089a 0xc4c442401f8062 0xe840fb81270632 0x16ac5734057815e))) (q (q (w 0x1d402d413b864a 0x1d622f877a80b7 0xe020d2c7fb0491 0x2aa166c60515ea) (w 0x77c05542f98a36 0xcb627780aa83bf 0x2aa19fc4f30155 0x79c055435b88be)) (q (w 0xdd626c846483cf 0x2aa1acc4d906b1 0xd4c05543498692 0xd461a880aa86a7) (w 0x20ea1fec5190155 0x1364231444589b2 0x113644e80aa8893 0x2aa22fc8cf0155))))) (q (q (q (q (w 0x24040554463916e 0x126e26c88fe88cb 0xfa2251c9310155 0x265c05543e989b2) (w 0x13be26c8a2089d3 0x2aa1a6c34d0155 0x136458244f392e6 0x7960f280aa8a0b)) (q (w 0x2aa287c4d911f5 0x1f2c055414b8296 0x145e26c86048a23 0x2aa28cca7f0155) (w 0x139c055448f891e 0x78e0f180aa89cf 0x2aa116c22d0155 0x136416d42298452))) (q (q (w 0x146e26c882a85b7 0x2aa165c2cb0155 0x8405542818502 0xb7e16f80aa8043) (w 0xb3203ac0750155 0xa9454340ab89b2 0x114c0ce8458854b 0xb360d0827c833b)) (q (w 0x7d62aa81f51405 0x26fa26cc3230dcd 0x88459a4537879a 0x836106886c8a93) (w 0x153614f829b1275 0x1aea2b8c3070c81 0x19e42bcc2730112 0x5340a286c50c82)))) (q (q (q (w 0x4b43494145829e 0x1b34211814d8cf2 0x1b320a2c65d028a 0x1a4c099812f0ae2) (w 0x1dca2b8c145029f 0x108c4c886c504e6 0x4ac0a285710cf2 0x26442bc86c4828b)) (q (w 0x53c33c4571860e 0x53432e414f8ae2 0x1ed42a7414d829e 0x1b14018862d04e6) (w 0x1a4c09c81370d9a 0x4ac0a7865d029a 0x34c4dd414d828a 0x67414480311116))) (q (q (w 0x4f4139865d0d9a 0x4ac34980c5026a 0x3160a68641028a 0x31433c812f0d25) (w 0x2a1a062c14d0c82 0x222a069cb5b003e 0x45454241458852 0x2045ab40a7814e)) (q (w 0x206019897b00c2 0x18444580a701ad 0x35e0ad841c814f 0x52a08ac6330a81) (w 0x55c4d8414b881e 0xd2c1818550829b 0x227a0a7c03104da 0x2b4220ec72b07f6)))))) (q (q (q (q (q (w 0x2364296442981c2 0x243438b86ef0a9f 0x153e110854e8aa3 0x163412e84b30a89) (w 0x6c14785d30532 0x7fa0c3c187057a 0x175a00cc2010032 0x11d4461425d8c92)) (q (w 0xb24347428f84e6 0x199a14cc6830cf6 0xa64096865f0416 0xcbc1c4895d072e) (w 0x99c01881410256 0x10940bf8047018a 0xfcc3e3836f0096 0x1242062c17f081a))) (q (q (w 0x106c20f80c513ba 0x316095814102fe 0x314211828f1151 0x8e448b40c58fda) (w 0x51c062812b059e 0x1f1c2568ae5089e 0x2b94018841f028e 0x12940624141818a)) (q (w 0x1182062c1410062 0x9c4574414182ce 0x13ec2fa41478a16 0x2ae055871682ff) (w 0x26044a981d308d9 0x27fc385420b872e 0xa66456864c851f 0x1c0215ec49d0011)))) (q (q (q (w 0x1d22197c261108e 0xe7c268436f8d0e 0x3bc2f543898442 0x98436b441b8eda) (w 0x1f9c1bd4261865e 0xf7e05883de865f 0xbcc0668293019d 0xcde19b852c8527)) (q (w 0x285a20fc7ab0095 0x3d408d444f84d2 0x130438144618826 0xc40b3446d8e0a) (w 0x1296018855688eb 0xfaa12bc2571639 0x49a256c2e1112e 0x17142c5827f0d7a))) (q (q (w 0x1cf402586f48967 0x53c19984548a5b 0x108c0188861060e 0x15c60bc88c2829f) (w 0x59c01880750501 0x1c1aa844c8503 0xff415082af05ce 0xa041ad82fd09e6)) (q (w 0x13cc1a488c085cf 0xb9c14e828105fa 0x7bc27a429d86b6 0xd6c1fe832d05ce) (w 0x9f436b429d853a 0x1d942d985bd0486 0xd4400442e78b06 0xa6c23189f30562))))) (q (q (q (q (w 0x164140835b11ae 0x235a02cc29d08ca 0x1661ad8059053e 0x127c23a829f09d1) (w 0x27ca17ec29d00b2 0xbf41408463045a 0x11d414d84e88503 0xa0414e8059093e)) (q (w 0xcd4278870080b3 0x1bc41d085d508fa 0x8140e881d3045a 0x25bc2b385e10bee) (w 0xd8c39b85850eca 0x1bd433086c5015a 0x1bcc25c80ef1152 0x3b409242818dae))) (q (q (w 0x9a4534406f80de 0xbf61168434853b 0xcb6091876704f5 0x11221a4c50d0541) (w 0x1e0c00489d502f2 0xd5643c812286a3 0x1bcc33381370d39 0x1196077835488c7)) (q (w 0x172a0a8c15105e9 0xe4437341438286 0x1d6c37d86cf0eb2 0x93c14e87f485eb) (w 0x11d651c88c2849f 0x113223ec42f1391 0xc24308800906a6 0x1942184c55506b6)))) (q (q (q (w 0x113626089c5052a 0x1fb422684c11649 0x12e408081a8889b 0x17142ac86c7008e) (w 0x1ac03480b9016a 0x2194448888f0c06 0x191c38b8713073e 0x1c3435786d906f2)) (q (w 0x10cc53787ed089a 0x10bc193847d15ca 0x95c37740b588da 0x1b1c02e804703a2) (w 0x15b457088b90152 0xf8457a41a98b16 0x110421f8761072e 0x6a430183270e26))) (q (q (w 0x1a6436c867f06f2 0x10bc572843314de 0x2bda0d4c0b508fa 0x10fc1cb8ab30982) (w 0x10bc57283270882 0x11360d480b508fa 0x17432281d104ad 0x22e405484e5008e)) (q (w 0x18f40718ae11696 0x26aa02ec6430c7e 0x1b0c261849f846e 0x250c5a584c70152) (w 0x1fb403688e115ce 0x15b402e81a91186 0x2d422686030b16 0x29bc2178ae508fa))))))) (q (q (q (q (q (q (w 0x127c33c44e98866 0x250c26384c30152 0x19dc03688e115ce 0x162c2b6805d09d2) (w 0x2d40d4844d0c06 0x10cc53788c308fa 0x19da02ec42f15ca 0x2d2c52940b58576)) (q (w 0x2d43f6806d15ce 0x2b942198a6f1132 0x110205ac42f00ba 0x29bc28381a98742) (w 0xaec19285068577 0x2c0a15dc7650bee 0x19a419284410982 0x2d43b285f70576))) (q (q (w 0x10bc2198ae500ba 0x198c55681a88577 0x10cc53782bb0e16 0x17dc02e842f15ca) (w 0x1f6a05ac0b50eca 0x2bc4478a6f061e 0x190c31f863d01c6 0x193432382990c76)) (q (w 0x10bc572805d016a 0x31a05ac43314de 0xa662c285e1061e 0xaee22083570fd9) (w 0x26a20ecc15f03b1 0x230c192c9d1105a 0x11360708aa68743 0xb1c481447d9172)))) (q (q (q (w 0x66c00442c78a3e 0x11dc444419b9222 0x230c3c1853513ce 0x24416804f0892) (w 0x72437d419b8336 0x1c1c55c862e893f 0x11aa261c75b0d4a 0x1ad4261811105ee)) (q (w 0x6242c1857d1572 0x231c345875b10fe 0x1a9409287650b7a 0x231c26181ab04ee) (w 0x9dc09287650b7a 0x158425a41898d4a 0x4c1778041035a 0xf5c0888545011a))) (q (q (w 0x15f4319812311ee 0x16f42df87650bd2 0x2d8a046c46d07fe 0x19c04688c70376) (w 0x1d6c55c83ff0312 0x1a9424982770d6a 0x8a2088c72d0d16 0xe2c32841ab87fa)) (q (w 0x2c64099812f0e72 0x297a0d6c68b0d4a 0x2d2114c6fb09b2 0x144c0b285570392) (w 0x2b411483930eb2 0x74c34586a51616 0x1742ab42298dce 0x217217bc51303b2))))) (q (q (q (q (w 0x2d40af838b8392 0x223c0e483268727 0x1c8459280b902ca 0x15fc39c83930f56) (w 0x1b9c35281ad05ee 0xe4e07082290cde 0x4bc235c8e10e25 0x10bc2b582a50ca2)) (q (w 0xe458f87390b6e 0x1d0435a83930eb6 0x1b9c0e9868b0d4a 0x3f407a82290cde) (w 0x1da21c9c46d01c2 0x1c841a2871d0866 0x16f445c85c70e92 0x95c2db85b10ad6))) (q (q (w 0xe4c37d84d90e0e 0x24c07082290cde 0x3d434586a50136 0x3f437381d308de) (w 0x10bc15243938d9e 0x4bc39c8651054b 0x1a2c3528b190266 0x24c2d18392896b)) (q (w 0x2664618b110132 0x2c4404c81ab0e21 0x89409c83808133 0xeec42287590e72) (w 0x1ce20d5c3f3072e 0x1a9425a8139081e 0x6ac2888b108703 0xcfc27c83730542)))) (q (q (q (w 0x2f404a86a50cde 0xfac1f882f9069a 0xcfa17cc3530132 0x160c0e88633119a) (w 0x97c05c8895023a 0x9bc0d8828484bf 0x61a0acc1590472 0xf7c1be853108e6)) (q (w 0x16bc2ee86330ee2 0x17e42fd835709fe 0x2aa429f86030bee 0x1d0435a8381044a) (w 0x11b435280b907e6 0x4f409d8712830f 0x61c33781590ca2 0xfac1f98ad30eb6))) (q (q (w 0x1d6437383530132 0x1ce439086a50172 0x2aa20acc2f9164a 0x1a2c25a88950ef2) (w 0xfac1f9873902b2 0x1d6437383530132 0xbe439086a50172 0x97c1fe8b1082b3)) (q (w 0xa0c34584b50eb6 0x1a9437383f3081e 0x964569875a830f 0x1bec09f836f09b2) (w 0x1a940c3873902b2 0xd4c04c83eb07e6 0x1d6417c87210dce 0xdbc56984d882b3)))))) (q (q (q (q (q (w 0x171436786fb05ea 0x61e3ac8aa90c06 0x5620f2c2df03c9 0x5660f286cf09ee) (w 0x56400281e70e3d 0x139a0f2c0070132 0x140f381e50282 0x1c04c835302b2)) (q (w 0xd4c16f82b68283 0x5060ef81410aaa 0x76c0f5840b0169 0x89433788c31326) (w 0x1d640fe821b068a 0x1bec138811a816b 0x1ddc09581ad07e6 0xc6418789430876))) (q (q (w 0x188c1be852f09de 0x4142b585e30f5e 0x2c9405a88d50b5a 0x7440a080990eb2) (w 0x10bc39c87130122 0x10cc39086a50172 0x31c18881a8816b 0x1a94337802d0f32)) (q (w 0xb63d785e30ad6 0x2a9c1ae879d0dcd 0x6042378b3b098a 0x284c2b181b70322) (w 0xf403380711186 0x9fc551817d0376 0x1ad40438005027e 0x1ce438981410132)))) (q (q (q (w 0x16a430b81fd085e 0x1a9446a81050b7a 0x56623684330e42 0x764328813d15cd) (w 0x56437d802d1186 0x1c4c46a85ad0ad6 0x1a9405c842f0e72 0xb629284330e42)) (q (w 0x19440e481eb050d 0x5ca0acc0b915ce 0xaa419c82f30f8a 0x10f422081850556) (w 0x17dc102837d1382 0x16143b285670bc2 0x7443a084ed02b2 0x566236821b0172))) (q (q (w 0x4ac25a81eb08c1 0x564461417d8122 0x18408b41598e42 0xc9c3ad80390d16) (w 0x1b9c0f582bb16ea 0x87c33783c503b6 0xb440be81590df6 0x86c29d8539072e)) (q (w 0x1d0435a80b5005a 0x2440e881410132 0x10cc39087130aaa 0x11b4352842f0e72) (w 0x1c8402b866e8073 0x1b3a05ac739027e 0x2c4201cc03903ae 0xfcc23f41598b3e))))) (q (q (q (q (w 0x1d6c14183eb0e72 0x1a944e2806d088e 0x194438986e70d16 0x7040b7417d8256) (w 0x1e9c276813b037a 0x1ce405c806d04b2 0x55c352875b0df6 0x4ac0be8ad302aa)) (q (w 0x1ad40028651104e 0x1c4c37380990e82 0x1a2a09dc46d0d9e 0x5560958153023a) (w 0x5be34584b50239 0x55406a803308c2 0x1c4d3809103a2 0x61a019c6a5000a))) (q (q (w 0x1ce41f982d302be 0xfc41f58537096a 0x1d6c4d08ad3060e 0x4ec35280b90066) (w 0x269c04881d10132 0x1b9c04e8005000e 0x75c0f481eb0d9e 0xa0c39c40338e42)) (q (w 0x1ebc3118a570a0a 0x80418785ad020a 0x22c43ac822509b6 0x1b9c58883eb07e6) (w 0x34433787210e26 0x2740e880990d9e 0xe401987210282 0xcc01c8b128067)))) (q (q (q (w 0x269c4d28b108067 0xcc04e8005000e 0x5bc35240338132 0x24638f8b3a8073) (w 0x221a068c4ef0eb1 0x86c19640d584de 0x2a404a813b8426 0x2f41ca415582ee)) (q (w 0x230c553871082df 0x7bc019417d8132 0x14c588403382fa 0x20604080a680a7) (w 0x46404089d71339 0x1c0508157081e 0x95c0b186fa8103 0x160c20685b30f3e))) (q (q (w 0x12d401c88950eb6 0xfaa053c6a50d16 0x29c2078081012e 0x2060be86e70132) (w 0x1bec328806d10a1 0x1c4c505815d02b6 0x2c42053c6cf03a6 0x29c4e288c30452)) (q (w 0x74c05c80810cde 0x1b9c04c8b130d9e 0x1c84352814102fa 0xa6418987988103) (w 0x11c36780a78576 0x2d42e481390df6 0x1c8435287130cde 0x1efc12b40b58e72)))))))) (q (q (q (q (q (q (q (w 0x22c4592411995c2 0xc4c15d41819622 0x7dc09f8127824e 0x2adc1be41878172) (w 0xaec0d6c30f0626 0xda425a41bd8172 0x4f432881c90472 0x6040c386fb037a)) (q (w 0x1ce439086a50e26 0x4f64618081016a 0x60636780bb00a5 0xcc04080b5027a) (w 0x4f64e282288103 0xe341dd80d10355 0x4f45698413055e 0x5bc57f866f0d9e))) (q (q (w 0x230c1f583f1134a 0x2041a78b110a3e 0x5f40a08099000e 0x264c37d40818d4a) (w 0x1c843528713030e 0x10cc21780b50e72 0x1554429413d8102 0xb840c982a082df)) (q (w 0x61e0b7841307de 0x36c06c81531555 0x86c29e8187012e 0x4f41cb8b25005a) (w 0x155404c80050142 0x1c44588842f016a 0x5040be86e703a6 0x2c92016c0810866)))) (q (q (q (w 0x4640de86fb05ee 0x2e4016868b096a 0x1a94373871303a6 0x2d446187390e42) (w 0x5040be8433085e 0xcc0c08b110102 0x204219842f016a 0x1d243b38942805b)) (q (w 0x20602c87108067 0x26601680979622 0x1c6c198846b0ca1 0x1e042b5802d0d4a) (w 0x1bec0038aff0a46 0xb4352871b008e 0x104406f413d8dce 0x1a9438d87810ad6))) (q (q (w 0x1bec3738259005a 0x5644614141808e 0xb4352871b02b3 0x11c37d86e704b2) (w 0x16f4166816a82fb 0x1d940228499044e 0x1194196841b0cde 0x5f405480bb0246)) (q (w 0x1d0409e8721067a 0x1a9438d82590132 0x1cb402386fb0dce 0x5540a04045805a) (w 0x155421887211622 0x1c6c12c88c3008a 0x1bec01686a50dce 0x2c1a022c6c1008e))))) (q (q (q (q (w 0x2ee003800501e6 0x1143ad85230949 0xdec1cd87a0827b 0x2d0420d85e105da) (w 0xcf406f80af0b0a 0x1b9c352872d0e82 0x1c8206fc46d0cde 0x10dc01680df027a)) (q (w 0x2ec02380990212 0x78205dc0450eb6 0x55c22987130786 0x1d6c21180310176) (w 0x163c1604045808a 0x1a9402281370cde 0x25ea05dc0470df6 0x104206fc4591032))) (q (q (w 0x4dc33780bb0aaa 0x1a9402386fb008a 0x2ee30b89b4808b 0x1f042ef84ef0dce) (w 0xf2c0a289c10eb2 0x1b3c3528005072e 0xcf418380a1008a 0x4f6016872d0132)) (q (w 0x1d6416480910dcd 0x254049844902de 0xfcc4bd82fb1232 0x78409e845901be) (w 0x10c40cf801f0e42 0xb4352872d000e 0x28404c80450d9e 0x2462c7830702ae)))) (q (q (q (w 0x1b4034849508b9 0x2b240948b6100d6 0x1cb435a86e70e36 0xd1429740938172) (w 0x53c08d84ef04ca 0x185c311809301e6 0x177c2ee858b0ffa 0x108419e89c10bca)) (q (w 0x222c390875905d2 0x21c1cb83b90796 0x1b3c352802d0e5a 0x55c0508099008a) (w 0x230a043c0910ca2 0x24e38981e1154e 0x86c06a409581e6 0xfcc5a088170582))) (q (q (w 0x1cb404c833d0122 0x1b9c02286cf0172 0xb435280950e36 0x2440ab8045033a) (w 0xb3c2484095810e 0x1c843eb80350536 0x55c0488087012a 0x1fe43734035800a)) (q (w 0x257c461875103a6 0xc0c389806d098a 0x1d6422a82250ec6 0xedc42683af143a) (w 0x2c42043c431026a 0x10c4043819d0a36 0x194402286cf0132 0x21e35280350cde)))))) (q (q (q (q (q (w 0x32437380e10125 0x1b3c13383f31682 0x19bc3288135008a 0x1c8419e86a5006a) (w 0xb43968099010e 0x255c03687128123 0x1c84048819d072e 0x1cb43288135010e)) (q (w 0xd43378099005a 0x230a043c0450d4a 0x246352871108fa 0x24e352886d0e36) (w 0x1c6c13286150511 0x256352802d01c2 0x4a45b083170e25 0x24c09b86fb012a))) (q (q (w 0x17942ef858b0ffa 0x1a94133839712a6 0xd433780450d9e 0x24e016872d0132) (w 0x24643ac816f0891 0x1d6c4bd82fb02fe 0x7c01881e108b2 0xcf404980d70e26)) (q (w 0x264016872d000e 0xd433780450d9e 0x10c41984093810e 0x21c0498721012b) (w 0x1b9c38d88da810f 0x24c079829c8127 0x19bc0ae86fb043e 0xd413380870256)))) (q (q (q (w 0x1a9404c80450d9e 0xc543894035805a 0xcf4022cb6106fe 0x17842c187fd0e5a) (w 0xd455e81230b0a 0x2c42043c6a5005a 0x21c39084310f56 0x1d642dd86e6810f)) (q (w 0x230c0e481d90516 0x1bec32883070eb6 0x4ac3838b19025e 0xd4345872d010e) (w 0x2462043c02d0d4a 0x115c17d858910ea 0xee42188007150e 0x13143a88161060e))) (q (q (w 0x1c8413380a9005a 0x1c4c35280870172 0x23dc49d875a8133 0x1ff4156838f066a) (w 0x1c442c1849b0a3e 0x194409788e11622 0x1a2c39687130132 0x2a40168035157a)) (q (w 0x2e439083b90862 0x21e352808704ce 0x167c10d88bd0569 0x62404688c3124a) (w 0x1a9455e86b5000a 0x11c37d8ab90e0e 0xb4396875b07fe 0x148c0038aff0d16))))) (q (q (q (q (w 0x1b043738713098a 0x21c36780350862 0x19bc4058758811b 0x1f0c05784f909de) (w 0x234390833d0192 0x1a2c396875b07fe 0x1c1c01686a5157a 0x21c36780470df6)) (q (w 0x13640ac408d806a 0x11c37d87070dce 0xd455e80870d9e 0x1b0435280a9005a) (w 0x11204cc0870d9e 0x160c2c287fd0bc2 0x1cb419e80990246 0x1c1c01686a5157a))) (q (q (w 0x21c36780470df6 0x15343884035806a 0xd4390808d109a 0xe3c04e8052808b) (w 0x1c84291800715fe 0xc404386cf006a 0xb404b8045011a 0x1162368560806b)) (q (w 0x165a029c46d0ac5 0x11b43f5408d88da 0x27623685d08133 0x1572064c46d0ab1) (w 0x11b425740d588da 0x37e236897881af 0x100208dc46d11e1 0x11b4540413d88da)))) (q (q (q (w 0x623680008283 0xeb20a2c46d0315 0x11b4039414f88da 0x55623684cc80e7) (w 0xa4a0acc46d09a9 0x2af4088416188da 0x2bb437d41118d4a 0x21ea0bfc73902fb)) (q (w 0xd2a0c0c5150862 0x4cc10b41898062 0x15e09c80568317 0x64e290817b1235) (w 0x67605c87d91171 0x26aa0d5cb4d0e31 0x5820ebc5a303d2 0x32404c41d9844a))) (q (q (w 0x8c445e898883bf 0x23ca0f0c4a308be 0x16740b941e58442 0x5bc1a441e7813a) (w 0x144c1e2823d0a76 0x8c4dc8a2e83d7 0x19ba011c555004a 0x64c05f80a906ca)) (q (w 0x25c461875b0eb2 0x10bc01885550982 0x2c440cf843114de 0x67c2178b590972) (w 0x202c0f788e2804b 0x25a20c9c025046e 0x2dda0f7c8c30aaa 0x8d436e869d04c2))))))) (q (q (q (q (q (q (w 0x7440f68a050092 0x238c22583970886 0x8c454c81f508f2 0x6e43be819100b2) (w 0x11c1ed845b1186 0xc42aa80050006 0x10c4537842f157e 0x2a40c980250046)) (q (w 0x1660f780290056 0x9841738b011011 0x7440f68049046a 0x11e422588e30886) (w 0x11c54c81f50462 0x2afc0188555000a 0x6ec0c98025085e 0x8c0dc89df0322))) (q (q (w 0x16446180290152 0xdd41ed402383de 0x8640bd802b0782 0x5ec01185551186) (w 0xa61d980258042 0x27443c1844903c5 0x9446181750052 0xe001842f0046)) (q (w 0x1d042af81410d49 0x10c12240238d6a 0x163c33740258486 0xb0409f81370e72) (w 0xa637d86a50e0e 0x374050802f0011 0x72c015c15301b2 0x1c0528048805f)))) (q (q (q (w 0x19bc0548153005e 0x1e35286cf015a 0xd143cb87cf04fd 0x74433783c90eb2) (w 0x5c423b824b0fa2 0x4443c181bb04d6 0x15441686a50e0e 0x244407b80ff009e)) (q (w 0x1bec0cc81dd0d9e 0x10e545827c805f 0x1bec26c89c50e0e 0x16c0e7404f8dce) (w 0x20e438d82e500ab 0x16637381990b62 0x1ce417181eb0f61 0xb0409f834500b6))) (q (q (w 0x16f413e82790256 0x1f44337819900b2 0x6ec02786fb0d4a 0x45a02cc02f0d9e) (w 0x2a7c011405b814a 0x16c32882c10a06 0x74c01b804d0e26 0x1b9c12a8253009e)) (q (w 0x1bec35287d10cde 0x66402a40238376 0xb043b288e080ab 0x16c38985bd0ca2) (w 0xb9402680230e36 0x1f44129866f00aa 0x13c35286fb00b2 0x8e01786cf0376))))) (q (q (q (q (w 0x13610f80ad0125 0xcd410781811391 0xc5c02983d906ba 0x4c0e984c700de) (w 0x48c05980a9024a 0x1cb435a81a10e26 0x1d242da86190bde 0x7f41a288b914de)) (q (w 0x16c42de827b04ee 0x10c41c85b70ad6 0x502029c71b0dce 0x14c2af81c700d2) (w 0x494091827b043a 0x16dc2d8856b0b7a 0x1ad43a088390086 0x1942029c71b0dce))) (q (q (w 0xefc01b80690056 0x48c53780a90282 0xae35a81251172 0x185c30f846f1621) (w 0x8842af802b0b06 0x1d0410d821d068a 0x1c6c0e981fd0d6a 0x136412a804d0cde)) (q (w 0x124c029825904ee 0x440aa402b8dce 0x178c067808b06fa 0x23542d685750ad6) (w 0x340004011815a 0x601e80cf0116 0x3638b82250cc5 0x1fb201ec12b10b9)))) (q (q (q (w 0x264c52a40538272 0x5f202ac149086e 0x34202cc6350982 0x1b3a02dc5170982) (w 0x109c1d8408b96d2 0x30a068c27512b6 0x5dc2f3819903d2 0x96414040d98f92)) (q (w 0x1ea41438acb02e2 0x13e40fc87950906 0x14e43d183970706 0x10c421987ed0a7a) (w 0xc3437740dd8aaa 0x285c565825901de 0x230c3888253050e 0xc9423b87f6822f))) (q (q (w 0xefc051810282ab 0x2402186630dde 0xd7c1b181790332 0x1c4c36381b7036a) (w 0x1db418680670152 0x55456580ef0466 0x374246811701e2 0xbf438888c30bce)) (q (w 0x28e3f684310866 0xcec17582bf029d 0x234459f843f087a 0x15ac2f787af06c6) (w 0x6440e982490b6e 0x1c34077832b0d8e 0x3743c887d281bb 0x274439480ef061a)))))) (q (q (q (q (q (w 0xecc22488c3105e 0x10cc17e83770146 0x1fc429287ed0862 0x91c38d40a38866) (w 0x62c186875b0d16 0x91c33f40dd8982 0x198c1b1878b1596 0x260421e86030b16)) (q (w 0x1c443f68397077e 0x256421987f11186 0x1fb42aa80dd0e32 0x230c2f387110146) (w 0x28e58884330fe2 0x74c06ec0ad1145 0xc34078c6c70cc6 0x8f450b8acb01de))) (q (q (w 0x1c4410d823103e2 0xbf405187f11186 0x28e3f684310866 0x19fc068c1cb01a1) (w 0x40e1f984330c4a 0x13043ad80d10f0d 0xfec1fc83f30206 0x28c068c4330fe2)) (q (w 0xfe45a686248147 0x2b445741038fe2 0xe5c4c08663087a 0x75429d8385061a) (w 0x261c125853501c2 0x1c442aa8795032e 0x10cc3f687f101a2 0x63c24540ad9186)))) (q (q (q (w 0xbbc17884d700fe 0x1174449860b052e 0x1041a180730192 0x48c46883d50026) (w 0x15cc2f48569024a 0x180c2fb85fd0b16 0x1fe357871301de 0x2bc4559821b01e1)) (q (w 0x1bbc32a871912b2 0xc9c26583970392 0x1c4c03f843f087a 0x14942aa80ef061a) (w 0x2c4423784bd0376 0x1f34377407f9186 0x14ec0708397061a 0x14d4488825304c6))) (q (q (w 0x2b2c3ca8197015a 0x1fc446180d100fe 0x10cc17e85550e22 0x28c0dd87ed0862) (w 0x37203fc4311392 0x1dac14a40a3844a 0xc343c386511326 0x1eec2a540ad8982)) (q (w 0x198c4c9867f07f6 0x1c5c36389af0146 0x3bc0e78aad015a 0x1f3c4db40c98fe2) (w 0x1bbc48686c704fe 0x3240e480230982 0x263c254882d05ae 0x15544838171035e))))) (q (q (q (q (w 0x1c4458881bb05fa 0x92401f80728047 0x228c2d88343016e 0x12040e985bd0586) (w 0x1bbc48686c704fe 0x1a01fc0ef0d5e 0x20dc33784b7077a 0x40c13a804d1146)) (q (w 0x22c24f834507e6 0x130418687870d9e 0xbf403d81c9007e 0x1c4425e81bb0482) (w 0x8c22d87f101de 0x10c43f6807f16a2 0x2b43f840078866 0xec2d0825a807f))) (q (q (w 0x180c2fc80450ada 0x2b5421f806b00d2 0xd0c4c9867f07f6 0x74c05182c30cc6) (w 0x1abc38b86470d8e 0x1c0e78aad007e 0x10c417e802308b6 0x3bc25e8b5100fe)) (q (w 0x1e3f684330fe2 0x5dc0eb805115fd 0x2c443888007008e 0x8e0e980a2800f) (w 0xeca003c0071185 0x364588403b92aa 0x1c46182410076 0xfe07787f08077)))) (q (q (q (w 0x1ae41c879b0e91 0x40c3c3827315c5 0x56203dc6fb0cde 0x1bc02f80ad8282) (w 0x1ae43a3856b0f5e 0x292c12440c987f2 0x3462d685b70f2e 0x17c3a086b50159)) (q (w 0x3442b587af00de 0x8c03d82211146 0x1fc418684c103a6 0x1fb400388c3007e) (w 0x2d44219843105fa 0xec26086cf0eb2 0x6944db405f80fe 0x6dc0da81710322))) (q (q (w 0x3442b5812500ce 0x74c38b890d0dde 0xea40ef406f8d8e 0x10fc17580410676) (w 0x23443d9807b887a 0x15ac2f787af024a 0x5c40ff40d187f6 0x64414381b30436)) (q (w 0x16dc41c824904a6 0x19fa06cc1d30b5a 0x2cc06c80d11326 0x198c0378165016e) (w 0x1abc38b86c70046 0xfc02f8a3f0e1a 0xddc00388c30076 0x1fb4218843305fa))))))))) (q (q (q (q (q (q (q (q (w 0x932003cb5100fe 0xee562867f0f82 0xfec1eb807b07a9 0x101400481db0076) (w 0x6d41ba83b3032a 0x19c05b80b31062 0x17bc3d781250246 0x10c421982fd0ad6)) (q (w 0x1c3451f8b510fda 0x1b6403f87170d5e 0x1c4201fc377000e 0x10cc00386d9064a) (w 0x98c3a486ee80bf 0x17c1ba8a1704a6 0x1c5c218843305fa 0x170c00386d900fe))) (q (q (w 0x76c3fa403f807e 0xecc1b8824d080a 0x19fc227826906ea 0xddc51f80e101ca) (w 0x17e219843105fa 0x5dc0ca81d50185 0x20bc4e8406f8f92 0x1bc03dc3b30892)) (q (w 0xbf402f803f0d8e 0x1b643f684310866 0xc3201fc8c3000e 0x1cca02fc8c3089a) (w 0x1b2c34186f30a92 0x98c135861300be 0x230c50b860f089e 0x9440c5868880bf)))) (q (q (q (w 0x2de262826904d6 0x3843e0841d0619 0xdc43fa81db049a 0xdd43958405016e) (w 0x1fc3f6806f00be 0xbf401f88c316a2 0xbf403d84330862 0x2b2c46184310866)) (q (w 0x1014127403f800e 0x65c1ba88b5016e 0x62c21882fd1222 0x2b2c18680e11186) (w 0x10cc3f68b51000e 0x6bc061405f9622 0x1c64135824b0fe6 0x7544e1803b0f6e))) (q (q (w 0x2b2c0dd843105fa 0x1c5c2198007007e 0x230c02386ef00fe 0x9ac38c403b80be) (w 0x1d242df86330b72 0x1be12986c70e2e 0x1be03782630ddd 0x7fc26f852709ad)) (q (w 0x17f42d786390ad2 0x5c425586030bee 0x2ab43c187f9087e 0x264c0e488211446) (w 0xc9422d87130376 0x92c0e880a30cc6 0x1bc4c380e1032e 0x1c44461843105fa))))) (q (q (q (q (w 0x2d44003803f1596 0x1c5c01d86c70866 0x1ee02f87ed00fe 0x2cc009803700e5) (w 0x54424088a3057a 0x1ec48686ef039e 0x92c4cd80e103a2 0x230c0cb806f130e)) (q (w 0xbf458887110e26 0xfc56581bb0862 0x1fb403f8b51000e 0xec36386af0866) (w 0x4e21987f100be 0x1e1c0cb826d1035 0x130446187110206 0x10cc5a880071596))) (q (q (w 0x206a01bc01307e6 0x9b44618711032e 0xfec01b86250cfe 0x2b2c00983f30fe2) (w 0x1e2198b51000e 0x1baa009c5551235 0xde07080ef1266 0xee37980ef0dad)) (q (w 0xf40e489930291 0x10c45a880591186 0x4e4042403f800e 0x1fb4003803f16a2) (w 0xfe0298084800f 0x8b202fc4d30cd1 0x1be003851f0a1e 0x4ac03dc1f114c9)))) (q (q (q (w 0x4d4041407f80c6 0x1fb403f803f00be 0xfc1c58a54807f 0x2c4201fc8c30256) (w 0x103c4bd814b0936 0x17e00383b908a6 0x115c42f842d0665 0x1c1dc8453018a)) (q (w 0x1fe095803f00be 0x1fb4041c12f0f19 0x17c03f84b50f4a 0x114a02fc12b007e) (w 0x1c1dc84570596 0x17e095803f00be 0x17c461807b00c5 0x6c401e405f8256))) (q (q (w 0x2b944c9803e807b 0x4c201ec05f007a 0xb0201fc03d012a 0xfc02fcb4f0982) (w 0x12141ac403f807a 0x1ee14f8301060a 0x1ee03d809b06b1 0x5fa03fc0070f55)) (q (w 0xf401f86350982 0xa8404d8ac0807b 0x2f405082ad071e 0x4fc283403f800e) (w 0x130431a40958c6a 0x130401a80088137 0x13f41cc88488143 0x5410240a38672)))))) (q (q (q (q (q (w 0x2e43b281051286 0x2de0e982048167 0x15541188a610a75 0x30e0038a6e817b) (w 0x101a062c0070869 0x17cc11389250286 0x16f404e808d0aca 0x1db45a0876505da)) (q (w 0x1722046c0af0836 0x346003828f0982 0x21b43988037040d 0xde0038a6f074a) (w 0xcf420d83150225 0x161439887170bc2 0x10bc01b83a5015e 0x1c537806513ee))) (q (q (w 0x269c09d403781a2 0x167c0bb80a916a6 0x131c12c88c30cd6 0x19d4331866101de) (w 0x11c00180370cce 0x27dc21780310aaa 0x3440038a6f00ca 0x106c18a819c806f)) (q (w 0x1cc438b833d01de 0x1e2452282d481bb 0x3741d286670cea 0x19401b8a270d92) (w 0xc421789f714de 0x12c201bc00701a2 0x3c646180e5832e 0x7540038a671026)))) (q (q (q (w 0x1d4c078874c8207 0x39433640f183aa 0x131c26288c30cd6 0x40c07883a50cc6) (w 0x183a072c00703aa 0x1c53780f1874a 0x11f422d88ec8207 0x1314461866d064a)) (q (w 0x19d4331833d09f6 0x19408186730cce 0xdc0728a2714de 0x1c068842f0062) (w 0x1960d08354806f 0x23407780e58f1e 0x1cfc39486b304b2 0x22843ad81770dee))) (q (q (w 0x10dc2aa84c1098e 0x40e05780470062 0x1bbc12c80e50119 0x1c3435787190db2) (w 0x155419e8103020e 0x11c2178031086e 0x8c423c87f1015e 0xe5c05e408d885e)) (q (w 0x3441cb87ed011a 0x30c1cd83a3006e 0xc543fe8b60811b 0x1c6c436819d0b06) (w 0x1b3c3f884c1067a 0x2f6217819f0982 0x15540cb879516f1 0x40e38888c301cb))))) (q (q (q (q (w 0x1fb4061808d017a 0x2141cb80d1006e 0x1bec11d8964806f 0x155407887ed026e) (w 0xdc0958007084a 0x19bc06881f3072e 0x34201bc0d103e6 0x230a01bc0370042)) (q (w 0x512046c86d089a 0x3ac2e2858b0aee 0x2f60d4888f0c06 0x1bfc38b80570d51) (w 0x34626880b480af 0x30c02b80070456 0x1cd202bc047006e 0x18ac1be8531090e))) (q (q (w 0x230c0bb84b30bca 0x1c2c25f80af0456 0x12e402b869f0e76 0x83202bc0370186) (w 0x1c5a01dc6f30076 0x3c636986a9014e 0x29bc07882251301 0x41e01b800700ae)) (q (w 0x44e36180a70db1 0x5c0d481610879 0x21f407585750f5e 0x8c38686af0b5a) (w 0x29c3ea8a3d03a6 0x3c436481131302 0xdc003805714de 0x3440784113820e)))) (q (q (q (w 0xdc003805714de 0x74400840d1820e 0x12c055810901f6 0x260405386af0dde) (w 0xdc089824101a2 0xf4c003805714de 0x463f68107018a 0x1f540e9831910f9)) (q (w 0x215c4f8852c8097 0x16143b287710b7a 0x230c02586df08fa 0x1b34342870b044a) (w 0x1b24008869f0e76 0x1c01b805714de 0x29541c588c28023 0x44025c12b1152))) (q (q (w 0x15a055c2fd0023 0x268a02bc0471152 0x11cc2ad40d186b6 0x3c0ec40fb88e2) (w 0x17dc0678203087a 0x177407585770b5e 0x31c453892f0bca 0x33e2aa80d0801f)) (q (w 0xa8c06780fb0e1d 0x42c21e40cf844a 0x15dc2fb80cd0002 0x3c2f285dd0b16) (w 0x89406388a71006 0x406787108003 0x29c1e9870d0d5e 0x1b244c080f10fda))))))) (q (q (q (q (q (q (w 0x1c02b8a6f0156 0x14c4e480370022 0x23437540019392 0x1794057858b0eda) (w 0x3e39882db0d52 0x25ba008c03b0d2d 0x1cca01dc22b0972 0x1794315895310ae)) (q (w 0x15e3ee86dc80a7 0x4413d82ff04b2 0x230c4f884b88023 0x14c2e2858b0022) (w 0x30c00780310076 0x1c01b8001085e 0x27c434a4011808e 0x18ac12c88c30b8a))) (q (q (w 0x1a5c3c988570c52 0x11c00880af0d56 0x10bc003800f1302 0xdc00080c30062) (w 0xbfa008c0010042 0x16bc51e809100ae 0x7cc11280530b16 0xc42178007001e)) (q (w 0x406180110162 0x42178097006e 0x40f98758801f 0x1c0409b86aa8023) (w 0xee01d87dc80a7 0x230c31c86ed16b9 0x169c35086230546 0x2a406580af10ae)))) (q (q (q (w 0xcf426380530076 0xdc02384630242 0x10bc00384250062 0x1fc201dc0110002) (w 0xec4c0805b0fd2 0x4018842f0022 0x3c04b8007084a 0x2652000c001085e)) (q (w 0x4388400f82ba 0x460fb81268003 0x159c2f081e506f5 0x404f403b8ee2) (w 0x2ac2000c0010cc6 0x24ac28583dd0c2a 0x10bc00080070aaa 0x15e58a8a3880a7))) (q (q (w 0x236003855503c1 0x147202bc05703ad 0x230c02b872915f6 0xdc06280030462) (w 0x1c53780af0002 0x512046c001011a 0x15dc10f886d01da 0x1ab437085c50b16)) (q (w 0x2bec2f286c30dae 0x512048c0af12a6 0x3ac2ba856b0b7a 0x28f445185ad020a) (w 0x1b2c36e821f03a6 0x24435887270de6 0x840624091815e 0x29bc0468091014f))))) (q (q (q (q (w 0x11d2046c037000e 0x24600081d50462 0x8c44e88b530429 0x24422483b31186) (w 0x4003855503aa 0x1dc0cd4091811a 0x55423b8087039e 0x26040cb83250856)) (q (w 0x244046871103e6 0x1de4618001018a 0x1c4403b84490741 0xd5203bc0a7011a) (w 0x644250825914ee 0x130447483670db2 0x6ac16283cf16ba 0x1c4402b8ab115d2))) (q (q (w 0x2a6423c8387016a 0x5dc0eb823103ea 0x10bc00085550972 0x5c0394057800e) (w 0x1f5407580e91126 0x214410f8aa3017a 0x1c3435786ef0e16 0x260456584c103a6)) (q (w 0x15c53780af016a 0x2bc03b842f006e 0x15e461800714de 0x65c3fc83e71221) (w 0x230c043c7110976 0x1c02981031422 0x1dc02b842f0002 0x1d438840539622)))) (q (q (q (w 0x2c44029800100af 0x1d645480538fda 0x7cc37d81370fd9 0x51a029c05300ea) (w 0x400385550476 0x354111892c80eb 0x16bc0598201040a 0x180c2fb80eb01d2)) (q (w 0x22455681a9111e 0x2b2c16e81d304de 0x1abc46180471302 0x284408140778e16) (w 0x230c2608077010e 0xdc03a87ed016a 0x1b242378a6f0002 0x14c0238007018a))) (q (q (w 0x1d6588800100ae 0x230c03680630ca1 0xdc0cf87f112ae 0x1fb4003805314de) (w 0x8ec03a842f03e6 0x10bc04b80530002 0x12e025803780ea 0x4b4341823b001d)) (q (w 0xdc02980010d3a 0x9bc1b5400f885e 0x14c023823b0512 0xc421780370256) (w 0x3c19e81f30002 0x3e025800714de 0xde025842f0102 0x3c28c8291091d)))))) (q (q (q (q (q (w 0x12c02980370002 0x3844884001810a 0x166a007c1970246 0x183a01bc173008a) (w 0x1443af404b873e 0xf8c1ba81770002 0x40038555017e 0x2604029c8c302ee)) (q (w 0x1b6400886d680c7 0x19fa03ac0b90db6 0x38408689db049e 0x2aa41ba81bb04a6) (w 0x27c413f827b0246 0xec2e085850bf6 0x2e40088717121a 0xdf203bc00714de))) (q (q (w 0x16144a685e1061e 0x1bbc37c800f06ae 0x230c02580770dfe 0x14c53780630172) (w 0x12c5374077800e 0x1f40394081800e 0x3a4075827f129a 0x228c2e085fb002e)) (q (w 0x2434566803b0f7a 0x2e400886af0e2e 0x253201dc1d314de 0x1bfc3778357035a) (w 0x1dc03a80810076 0x14c53780630172 0x734007403b800e 0xee01d89c8801f)))) (q (q (q (w 0x8244d380511279 0x5dc03c89ab1472 0x1c42031c001046e 0xcd42c0407581ca) (w 0x17dc4e5837b0cfe 0x16143b281ab0bc2 0x11f42998a0f05c2 0x260400883c50e22)) (q (w 0x29bc0008075072e 0x6f43774077800e 0x2e403a8077072e 0x18c5378acb1302) (w 0x1940214063800e 0x61c17480e10efe 0x87412c80a503d6 0x13ac10d853b088a))) (q (q (w 0x2e400083e10356 0x1c2aa86fb14de 0x1bec08c868b005a 0x1c53780b90982) (w 0x1b3c59d806303a6 0x29bc1cb8399073a 0x1bea032c4c1000e 0x19436780b90022)) (q (w 0x460038a6f0982 0x164406b816d0add 0x9642758099043a 0x14ec0d582e909f2) (w 0x155411e8ab303d6 0x1c4c0e9846f0002 0x2e4357870d0926 0x196388800714de))))) (q (q (q (q (w 0x29bc1cb8399073a 0x10a41974075800e 0x1941948077911e 0x6ac17084170146) (w 0x19fc0008ab303d6 0x29bc05c81d30232 0x1c443898075000e 0x16f405980de80cb)) (q (w 0x74c49f89270086 0x6ac051809d04b2 0xca4030830b096e 0x1c4c03b831d064e) (w 0x1d4357870d05c2 0x46433f83cd0826 0xba453780b903a6 0x1c21a8065078a))) (q (q (w 0x1bbc36387110002 0x230c03180530022 0x272401d8007086a 0x1ce402c80118fda) (w 0x4600886350982 0x2c4201dc0b9016d 0x2e457d40118022 0x754416897080b3)) (q (w 0x1162031c42f13a2 0x41e5816f12f6 0x2d5430e401f803e 0x74440384e300ce) (w 0x116c05482130332 0xf8c009822f0ebe 0x4003855502ee 0xcf446180110006)))) (q (q (q (w 0x37437540038186 0x3c04940138172 0x2e446186fb085e 0x30c00881f30d9e) (w 0x4440ab801e801f 0x1b3c00783450056 0x10bc00080030df6 0x1c4400881f30062)) (q (w 0x6ec417875e8007 0x1ca412c822f0f1e 0x1124000855500c6 0x230c40880310e9e) (w 0x3e00880030766 0x964015c06b1301 0x13e4313898080c7 0x18c3a6823d14da))) (q (q (w 0xc9439480ef04b2 0x1d3c40888c3001e 0x155400184490766 0x44018842f0002) (w 0x4421787f10186 0x7cc018875a8007 0x14e0298b10801f 0x189a017c02f0579)) (q (w 0x1c6c373806384b2 0x1c1c00f805b005e 0x10bc01a82c10df6 0x4ac06181f30062) (w 0xc00780531302 0xe46187110022 0x1d342b38b2f14d9 0x20e427c84fb0b6a)))))))) (q (q (q (q (q (w 0x1ca407782590c4e 0x1d3c40888c3064a 0x155400184490766 0x44018842f0002) (w 0x30c02989810172 0x1fb4008842f0fe2 0x26045988aca8007 0x57c146821b0f4a)) (q (w 0x29bc000805d0392 0x3e0038003008e 0x1ce2008c9930001 0xe5c2b4889109ae) (w 0x49406d84870b0e 0x19c00e80270906 0xd440bc83c10956 0xc9c00481ed094e))) (q (q (w 0x92c07083e701fe 0x24440dd81c91336 0x65c29a850904c6 0x15540628011001e) (w 0x972007c0030002 0xc007812b0716 0x1d6c1f286e6801f 0x7cc3f8805b0f4a)) (q (w 0x155445981f9047e 0x4018800714de 0xc008842f0006 0x19940004007801e) (w 0x1c44001800f000e 0x63f68b111186 0x1c4406288c30612 0xe588800100ae)))) (q (q (q (w 0xa003c5010031 0x1d12000c0010042 0x4477400388d2 0x460008166801f) (w 0x1a00ec0c11235 0x16b413f89b70306 0x228c12a80c90b86 0x1b540e9822100d6)) (q (w 0xc341fc86b90e8e 0x964035400781de 0x1c39e86cd003f 0xe4438c400781de) (w 0x1bbc36c87170d8e 0x7600e83aa8043 0x1dfa013c0010aad 0xa5424083a90382))) (q (q (w 0xdb4024402f80da 0xe3c24d803f06b2 0xc600081530a3e 0x1842a981fb023d) (w 0x54c01883bd096e 0xfd41fb802f0ca2 0x2a4537830d07e6 0x19bc129832304aa)) (q (w 0x1ac38880931546 0x1b3c1a2808b009a 0x1c260868101de 0x2b2003c46f0d02) (w 0x714240815100d2 0x126c47e80310c8e 0x1c641cb83a90152 0x198c129810114de))))) (q (w 0xe2400f84d11146 0x24340e9802300d6 0x1c3435787170d8e 0x2b2c07780070e26) (w 0x1fc44e48001001e 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(1,206724829847640),(3,41210753660613866737292768190006558751),(6,1116976275706552375),(7,1892535),(8,1892466),(9,5030577379782221039558510847983647),(12,93702598165047054264844328),(14,614092616356379117737101434958),(15,309521584070432314625576140826),(16,792357796619728951528634564640),(17,299616248301339463385859964953),(18,1414163272303001611),(19,246),(20,122058676502561),(21,450646748548965666514100551706),(22,14698045552),(25,299607786041985620508739362830),(27,30829084315358019092299782),(28,66194444571063474727567382),(29,93695994163116321102151711),(30,1761313),(33,284745856294081232413839851546),(34,1823976541990764550),(35,1581239),(37,136345952133207),(38,4422025842051427991240077463511065),(39,58035302232922391644135472),(40,1058451477293744267),(42,106112536551457),(44,284753715345052498620269723679),(45,138555109056627),(47,12886081569),(49,2535588437305548024408092587778074),(53,299616248522722925113529073690),(55,1040451375119589511),(57,23575307942155871548686342),(61,4422090243951269800677452645867635),(63,1892567),(65,648580470963167261),(69,837769593967476787),(71,916177787583101432530488442964),(73,4422025842051427950707680817176598),(74,1008911874009604127),(77,123158188138529),(79,10201194520),(80,123704320245839),(93,126034796857414182844719159),(95,1107986125392388231),(105,1013430876128878737),(106,1769933346462318598),(108,1059735010793124028277760385050),(111,15089702383366206349318),(115,864776895664201787),(124,8670969634721742692491),(128,864776895597092923),(130,3383607),(135,981890281547448353),(138,1878069771875745852),(141,33853944816845430664527916),(142,37781108803955435071840278),(144,105563317452833),(152,12886179873),(158,14942425704640249831496),(166,8302034753247283224729),(179,15503966322),(181,3911160127781303812106),(182,194620672491619),(185,1324114368224616454),(196,1139534414742790297),(222,29319698144468332349489183),(243,252569994259103259348777099270),(261,537320987417808517285672173590),(264,981890282352754721),(299,11584848044704326213661),(302,15033565217),(304,1135012671697158205),(307,1013393482733314071),(338,123709756219537),(345,1116998272918429726),(350,71032915140390865211629706),(353,2332739577330310856690096788619295),(355,8523395679382079324310),(356,299616249518986732075724759071),(364,104576326557677776622018591),(387,139103321661585),(401,864776897878794299),(403,15033565265),(411,63145956778113885530151118148204986424),(418,1116998272918880313),(419,1139531116678127770),(444,102265051004955),(452,36574175444400187866800160),(474,1139539913442271447),(481,1139539913442271385),(483,138554237534395),(488,702645109988270111),(500,8670983144970533838963),(516,1013430325567782945),(522,139102986403957),(527,1139537714217492667),(530,14362001441),(580,13282160193960348811304),(589,69823657419017042332819571),(590,8671010148973494280327),(598,4766915968734585979564082393727114),(602,120406993141793),(606,107),(616,36574175444400737622622240),(617,123709487775768),(624,13651113095329869389874),(626,819734300642762767),(629,309519768837001462063827255318),(651,1135043453391888462),(666,12550873258),(675,12483174458),(679,36574286156377732552253472),(680,614076294640027436117242904608),(687,1747451633954258978),(691,3449143),(694,3547451),(696,15503515783),(703,1139534415481282713),(709,3547423),(710,1769969632091111458),(711,1013431972486389905),(712,3187043),(713,3186983),(727,3547447),(728,3383611),(729,3416379),(738,3547457),(748,3383631),(749,3187027),(752,3449175),(753,3514711),(775,2031736),(779,3416435),(788,309521584070535900715876286496),(793,3416445),(795,119857237680263),(796,3383667),(810,37782916774043986778521632),(832,16643981391),(863,1324114368828596230),(877,9150593984536695742522),(904,234),(932,11806461178467179749408),(946,3383583),(952,3449209),(964,86441553801713007995387935),(971,11437526296992653131814),(978,1277980),(981,15503966423),(983,3514721),(988,120407060603014),(992,102814874558598),(998,29319845722916825407553568),(1005,26599578080260235488083990),(1014,30),(1015,1572928),(1016,1785946),(1022,3416411),(1034,37783211921949166198521888),(1035,2332704912893443004169322554933270),(1040,8043627195683057139855),(1041,1135043453391888414),(1046,129207784136843),(1050,139103321989273),(1052,11585073225236054728730),(1055,1693481561116835896),(1063,609134509523300706304889806998),(1072,1013431976714641568),(1083,1108012515953549478),(1086,16926990841650492131688462),(1095,29319698112917294823981078),(1105,16926990841650492131721238),(1106,26599578134303431016497166),(1112,16711999710),(1116,10551929453568162258970),(1121,174),(1130,11437373169657520209951),(1139,8191340768109532520602),(1158,1116998272918601785),(1159,8523395679932774531207),(1160,12550750362),(1166,96768433021074),(1171,11806479192865622065184),(1181,1139539913442230472),(1185,10551929453568162258958),(1193,12618090910408166268950),(1205,116009685147786),(1206,9076811512392046551190),(1211,11585393033590585540658),(1215,12214460470),(1216,1490998),(1218,1040428282691068039),(1225,12953297049),(1243,11437499272096421175334),(1246,15772115115),(1248,12617969311018801094687),(1250,102265051283483),(1252,1835104),(1256,8670987648018593210506),(1271,16644907225),(1280,14295900304),(1282,34760233285634986286137366),(1285,1013430323420307610),(1295,1117019716348993711),(1308,1040432681274720431),(1309,986391134543888539),(1310,11437499272096421175318),(1312,1107986675685179539),(1333,1058442681200550027),(1335,1753174),(1345,1013430877135978650),(1360,11409866894),(1361,26296202859679909463449626),(1381,1523770),(1385,9335052420824926757018),(1390,139101174235289),(1416,230),(1427,12987016787981636984849),(1432,284752505349182113926925770781),(1446,16912449615),(1447,105562780581921),(1455,1400667868462891030),(1463,129205166981262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xe3c1998a0100f5 0x55c183851f0936 0x2a453781890786 0x2a8c33783230eb6) (w 0x1ac00f87110126 0x1b3c1a2808b009a 0x1c0078acb01de 0xbe34084c10002)) (q (w 0x1c6453784230299 0x7c55181010cc6 0x24340e9806b0046 0x3bc01787170d8e) (w 0x4003800f1596 0x401480078fe2 0x7c04d8006803f 0x18c410d83368053))) (q (q (w 0x18e451c85c50c46 0x137412c81d10c3a 0x116c28b87190586 0x4845a78a1f060e) (w 0x130425e88c30e2e 0xf4212833d0a8e 0xbe014801f000e 0x844087858f0ccd)) (q (w 0xa40038137005e 0x18c38c402f8002 0x4845a783070a2e 0x10942a380ef0982) (w 0xbc4c087f1007a 0x1e003801f0052 0x2a8c2c185290175 0x1fba00fc0590f12)))) (q (q (q (w 0x10fa003c011000e 0x1832014c31f0806 0x22017c489027a 0xba018c38f069e) (w 0x20542a783a9031a 0xc6a017c4fb0c52 0x4f40388321054e 0x138c0b68607008a)) (q (w 0xfac1f6833505ae 0xd6000849307e6 0xd840d383210235 0x1f342a18655087e) (w 0x1ebc1218029006a 0x16c42ec86390c66 0x170c07080eb01d2 0x249c02185bd0b7e))) (q (q (w 0xa612c81d30926 0x407c84ad11cd 0xe5c41f8482806b 0x29bc487851f0562) (w 0x5e451e88d50152 0x2446181050ee2 0x106407c85bd0b82 0x4016804f04fe)) (q (w 0x16bc35f8796807f 0x166c0b684e30c3a 0x2c06f80450c12 0x106407c83350012) (w 0x3ac07489c515a6 0xb435a849301c2 0x27bc241400b8002 0x240bc82b1121e))))) (q (q (q (q (w 0x2a420c80f90a3e 0x228c461832314de 0xfc005806b1546 0xb404586cf068a) (w 0x42378681000e 0x2e565800f0982 0x290400480bf0cc5 0x29ba01fc21b0456)) (q (w 0x7638b839f003a 0x742688051007d 0x148438b871302ee 0x10643dc8034803b) (w 0x2a433f890f058e 0x26dc51e825702e2 0x40e981050b62 0x185c20a808e806b))) (q (q (w 0x176c0b680190b52 0x157c20c85910b26 0x6fc0e182530202 0xd42de827f0e92) (w 0x13445378397074e 0x1b1c48681d30712 0x1abc38b88c3003a 0x11bc00587130e1a)) (q (w 0x2b2c003849307a6 0xa412c802e8033 0x1d0436783450eb6 0x3c26086810d6a) (w 0x64565800708de 0x16fc26481148053 0x230c00e80210aa2 0x1c4c28b871904b2)))) (q (q (q (w 0x272456580190052 0x2e427540198022 0x6600c87ee803b 0x24ec172896b10ed) (w 0xd1c1f68a83109e 0x41da84510a3e 0x984071802a8053 0x1c207840d0f4a)) (q (w 0x25fc073806a8057 0x55c01184d2805f 0x40403540359302 0x38401a802f0d8e) (w 0x41da802908a6 0x38c035897e8053 0x2d32017c7a504c2 0xac4018403589d6))) (q (q (w 0x2a4133896d0772 0x260407c8221006a 0x147c0038019005e 0x13242a0402f8002) (w 0x16fc12c86330a9e 0x1b1c01085170e32 0xac014802f0e26 0x183c00380191596)) (q (w 0x7143234021801e 0x16f4505827f02b6 0x2a8c33f810501c2 0x2e40e98b31147a) (w 0x2c38986c7121a 0x3c0108a6f1596 0xd2005c0070032 0x664c080b90442)))))) (q (q (q (q (q (w 0x1b1c486801d0e31 0x29bc565800b0032 0x44007860f0042 0x6604a800b8fde) (w 0x48200ec40f01a5 0x4dc02f801d013e 0x2c01e83e90812 0x1fbc0088019000e)) (q (w 0x2e00088b0800f 0x660c28169006d 0x29ba00ec15f15b9 0x6410240218f56) (w 0x660e98a3d01d2 0xae400d82f303cd 0xdf4220843d0672 0x2602014c8a50006))) (q (q (w 0x614014402b808e 0x159c2f085f70076 0x21f42c287650ee2 0xa60e980b91286) (w 0x1cc2d687af164d 0xbe07480eb0032 0x5400b8b5f0409 0x7428b852a802b)) (q (w 0x198c19384cf0ee2 0x22e4011888f0b0a 0x6f43578713005e 0x11bc0148015086e) (w 0x12c30780b903a6 0x6f200bca6f0056 0x5c36c86c30db6 0x5e5378047086e)))) (q (q (q (w 0x9412481a30b19 0x5cc2cc80d501d6 0xdf40b4801b030a 0x159c2f080030076) (w 0x16141a085b30ee2 0x250c452887d0b06 0xde2001c1d30172 0xcd418c83eb081e)) (q (w 0x16b42f189c106fa 0x5407080eb0032 0x5600080b903a6 0x20d44c989770e31) (w 0x160c18c800d0b66 0x5445c87db1146 0x272400181d30172 0x1d6c20780388007))) (q (q (w 0x19bc0b1857f08a6 0x41cb8759074a 0x103c08e867e801b 0x58c2bf84530e32) (w 0x130438b83a50cc6 0x41cb89c9001a 0xac05c81d30006 0x11bc00b8acb14de)) (q (w 0xe00080110f56 0x3bc0e9801f0025 0x260400187f10042 0x445658001008e) (w 0x972001c0011162 0x36095828d0392 0x5aa009c0f51415 0x1040c281a3092e))))) (q (q (q (q (w 0x28f441c824905b2 0x16bc2b687fd0252 0x17942ef84670b16 0xe5c1058953140a) (w 0x74c01e84250172 0x198a00ac0ef1302 0xb4260867f1326 0x7244c28a6b0012)) (q (w 0x1c4402a81330272 0x5e46180031392 0x178c40b843912a5 0x109400680d90436) (w 0x3bc0238981007a 0x109402389810172 0x1540e487f1007a 0x5c4618acb1392))) (q (q (w 0x4c1e8400d8006 0x261453580090142 0x1c4409581c9054a 0x115443083328027) (w 0x20c3d240178002 0x4c00b840f096a 0x1c4401e812b07d2 0x4e001800d1186)) (q (w 0x114c1f982c90c1d 0x4ac00987f1002a 0x11c4c0803d084a 0x22c40008003001a) (w 0x40b38acb0002 0x107a001c7ed1622 0x274446140018002 0x4e24e88c2801b)))) (q (q (q (w 0x1fb200ac2bd1185 0xe0018b11000e 0x1c44001800b1621 0xa003c9110007) (w 0x9ac001401784c6 0x6e4de80028033 0xa00ec0ff0005 0x3dc001401f81fa)) (q (w 0x8e13280028043 0xa012c0f30005 0x3400140298496 0xae5b78002801b) (w 0xa016c5350005 0x1f04001402f9476 0xd641080028063 0xa01bc3c70005))) (q (q (w 0x5400140138026 0x60008002802b 0x1392001c82d0019 0x1c42006c1251172) (w 0x1e003801b8036 0x2052013c47b004d 0x1aac411867707fe 0xe634b82b30d3a)) (q (w 0x1c00e801f0011 0x600081ce8013 0x6c0098007005e 0x73a00ec0091622) (w 0x16c26f401f802e 0x29bc00685830c2e 0x7c01481d10fda 0x7401b845b00fe))))))) (q (q (q (w 0x2c4401780090026 0x2600d800701c2 0x3601a80270055 0xc400480030032) (w 0x6658880070036 0x16f44c087490fdd 0x19c30781250eca 0x5c01c80271542)) (q (w 0x2400180e104a6 0x2c44003801b0062 0x2c44018800d0032 0x1c00480030036) (w 0x1fb401987ee8007 0x3612980231302 0x1fc402d861709c1 0x7443f681250b06))) (q (q (w 0x29bc000800d0052 0x2a84033860f00de 0x4c2b88637123a 0x2c440048003000a) (w 0x1c4400d800701c2 0xb400b82888003 0x540e740038256 0x2c440128021123a)) (q (w 0x1c00181310006 0x4438880010036 0x2c588800f1622 0x1622) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h90 h95 h97 h103 h119 h120 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),Z2341,Z3763⟩,⟨Z392,Z1643,(R Z2642 u119 119),Z3950⟩,⟨(R Z666 u79 79),(R u98 Z1942 98),(R Z2991 u26 26),Z4078⟩,⟨(R (R Z967 u81 81) u84 84),Z2197,Z3460,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1401,Z2370,Z3854⟩,⟨Z486,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,(R Z3975 u79 79)⟩,⟨(R Z746 u47 47),Z2016,(R u127 Z3062 127),(R Z4120 u120 120)⟩,⟨(R u18 Z1077 18),Z2230,Z3524,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z548,(R u34 Z1812 34),(R u63 (R u55 Z2814 55) 63),(R (R Z4030 u23 23) u120 120)⟩,⟨Z788,Z2080,(R (R Z3199 u61 61) u64 64),(R Z4145 u120 120)⟩,⟨Z1199,Z2261,Z3616,Z1199⟩⟩,⟨⟨Z288,Z1516,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3925⟩,⟨Z618,Z1886,(R (R Z2935 u59 59) u61 61),Z4057⟩,⟨Z821,(R u34 Z2131 34),Z3325,Z821⟩,⟨Z1273,Z2311,Z3719,Z1273⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1371,Z2356,Z3774⟩,⟨(R u1 Z408 1),(R (R Z1655 u95 95) u128 128),Z2670,Z3956⟩,⟨Z671,(R u98 Z1950 98),(R u90 Z2998 90),(R Z4104 u103 103)⟩,⟨(R u18 Z981 18),Z2209,Z3465,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1412,Z2376,Z3863⟩,⟨Z512,Z1763,(R (R Z2752 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z2028,Z3087,Z4127⟩,⟨(R u18 Z1087 18),Z2240,Z3574,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1473 u31 31) u61 61),Z2466,Z3907⟩,⟨(R Z564 u79 79),(R u98 Z1829 98),(R u55 Z2860 55),Z4039⟩,⟨Z792,Z2093,Z3223,Z4153⟩,⟨Z1216,Z2267,Z3632,Z1216⟩⟩,⟨⟨Z302,(R u90 Z1532 90),(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨Z630,Z1905,Z2948,Z4062⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3335,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2323 u125 125),Z3733,(R u90 (R u82 Z1316 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1388 u95 95),Z2361,Z3816⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3960⟩,⟨Z695,Z1965,(R u127 Z3045 127),(R Z4109 u103 103)⟩,⟨Z1023,Z2220,Z3491,Z1023⟩⟩,⟨⟨Z176,(R u90 Z1424 90),(R u127 Z2414 127),Z3873⟩,⟨Z522,Z1792,Z2768,Z3997⟩,⟨Z780,(R (R Z2058 u103 103) u120 120),(R (R Z3096 u59 59) u64 64),Z4131⟩,⟨Z1158,Z2252,Z3589,Z1158⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),(R Z2482 u128 128),(R Z3914 u120 120)⟩,⟨Z598,(R u98 Z1839 98),(R u55 Z2866 55),Z4047⟩,⟨Z797,Z2106,(R (R Z3227 u125 125) u128 128),(R Z4158 u120 120)⟩,⟨Z1235,Z2275,Z3641,Z1235⟩⟩,⟨⟨Z318,(R u90 Z1539 90),(R u55 Z2600 55),Z3937⟩,⟨Z643,(R u34 Z1912 34),(R Z2960 u125 125),Z4068⟩,⟨Z917,(R u98 Z2157 98),Z3385,Z917⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2328 u125 125),Z3741,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1393 u95 95),Z2365,Z3837⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R u55 Z2716 55),(R (R Z3969 u79 79) u103 103)⟩,⟨Z719,(R u55 Z1977 55),(R u127 Z3055 127),(R Z4113 u103 103)⟩,⟨Z1065,Z2224,Z3500,Z1065⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1432 90),Z2448,Z3881⟩,⟨Z531,(R u34 Z1800 34),(R (R (R Z2802 u86 86) u114 114) u120 120),Z4015⟩,⟨Z784,Z2067,(R Z3119 u128 128),(R Z4137 u120 120)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2256,Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1504,(R Z2487 u128 128),(R Z3919 u79 79)⟩,⟨Z614,Z1854,Z2912,(R Z4053 u103 103)⟩,⟨Z817,(R Z2115 u97 97),Z3317,(R Z4163 u120 120)⟩,⟨(R u90 Z1265 90),(R (R Z2302 u47 47) u61 61),Z3680,(R u90 Z1265 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1628 u31 31) u64 64),Z2630,Z3944⟩,⟨Z653,(R u98 Z1932 98),Z2965,Z4074⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z3445,Z962⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2332,Z3759,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),Z2343,Z3764⟩,⟨Z401,Z1649,(R Z2645 u119 119),Z3951⟩,⟨(R Z667 u79 79),(R u98 Z1943 98),Z2992,(R Z4079 u103 103)⟩,⟨(R u18 Z971 18),Z2201,Z3462,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1402,Z2371,Z3858⟩,⟨(R u90 Z488 90),Z1746,(R (R Z2747 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),Z2019,(R u127 Z3063 127),Z4122⟩,⟨(R u18 Z1081 18),Z2232,Z3525,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),Z2462,Z3902⟩,⟨Z554,(R u98 Z1826 98),(R u63 (R u55 Z2817 55) 63),Z4034⟩,⟨Z789,Z2083,(R (R Z3200 u61 61) u64 64),Z4147⟩,⟨Z1200,Z2262,Z3618,Z1200⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1527 90),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3928 u103 103)⟩,⟨Z621,Z1888,(R (R Z2938 u59 59) u61 61),Z4059⟩,⟨Z822,(R u34 Z2135 34),Z3327,Z822⟩,⟨Z1274,Z2313,Z3722,Z1274⟩⟩⟩,⟨⟨⟨Z88,Z1375,Z2357,Z3793⟩,⟨(R u1 Z411 1),(R (R Z1656 u95 95) u128 128),Z2671,(R Z3957 u120 120)⟩,⟨Z678,Z1955,(R u90 Z3004 90),(R Z4105 u103 103)⟩,⟨(R u18 Z982 18),Z2214,Z3467,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1413,Z2377,Z3864⟩,⟨Z513,Z1764,Z2753,(R Z3980 u79 79)⟩,⟨Z777,Z2031,(R (R Z3092 u59 59) u64 64),Z4128⟩,⟨(R u18 Z1089 18),Z2242,Z3575,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1495 u95 95) u125 125),Z2468,Z3908⟩,⟨Z571,(R u98 Z1836 98),(R u55 Z2862 55),Z4040⟩,⟨Z793,Z2094,(R (R Z3224 u125 125) u128 128),(R Z4154 u120 120)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z2268,Z3633,(R (R (R Z1230 u84 84) u86 86) u120 120)⟩⟩,⟨⟨Z305,(R u90 Z1533 90),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z632,(R u34 Z1906 34),Z2953,Z4063⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3337,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z2325 u125 125),Z3735,(R u90 (R u82 Z1319 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1389 u95 95),Z2362,Z3829⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),Z2700,(R Z3964 u79 79)⟩,⟨Z701,(R u55 Z1968 55),(R u127 Z3049 127),(R (R Z4110 u103 103) u120 120)⟩,⟨(R Z1046 u23 23),Z2221,Z3495,(R Z1046 u23 23)⟩⟩,⟨⟨Z185,Z1426,(R u127 Z2420 127),Z3874⟩,⟨Z524,(R (R Z1794 u97 97) u103 103),Z2773,Z4005⟩,⟨Z781,(R (R Z2060 u103 103) u120 120),Z3111,Z4132⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3591,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,(R Z2484 u128 128),Z3915⟩,⟨Z607,(R u98 Z1840 98),(R u55 Z2869 55),Z4048⟩,⟨Z814,Z2109,(R Z3228 u125 125),Z4160⟩,⟨Z1248,Z2276,Z3644,Z1248⟩⟩,⟨⟨(R Z323 u23 23),Z1542,(R u55 Z2613 55),Z3938⟩,⟨Z650,(R u34 Z1916 34),(R Z2961 u125 125),Z4069⟩,⟨(R Z940 u23 23),(R u98 Z2160 98),Z3399,(R Z940 u23 23)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2329,Z3745,(R u90 (R u82 Z1328 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,Z2367,Z3840⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),Z2719,(R Z3970 u79 79)⟩,⟨Z720,(R Z1980 u47 47),(R u127 Z3056 127),Z4115⟩,⟨Z1069,Z2227,Z3505,Z1069⟩⟩,⟨⟨(R u1 Z200 1),(R u90 Z1433 90),(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨Z541,(R u34 Z1801 34),(R (R (R Z2805 u86 86) u114 114) u120 120),(R Z4017 u23 23)⟩,⟨Z785,Z2070,(R Z3120 u128 128),Z4139⟩,⟨Z1182,Z2257,Z3613,Z1182⟩⟩,⟨⟨Z244,Z1508,Z2488,(R Z3922 u23 23)⟩,⟨Z615,Z1866,Z2922,Z4054⟩,⟨Z818,(R Z2116 u97 97),Z3318,(R Z4164 u120 120)⟩,⟨(R u90 Z1267 90),Z2303,Z3697,(R u90 Z1267 90)⟩⟩,⟨⟨Z353,(R (R Z1629 u31 31) u64 64),Z2635,Z3945⟩,⟨Z654,(R u98 Z1936 98),Z2966,(R Z4075 u120 120)⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z3451,Z963⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2333,Z3760,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),Z2345,Z3765⟩,⟨Z404,(R Z1653 u95 95),(R Z2646 u119 119),Z3952⟩,⟨(R Z668 u79 79),(R u98 Z1944 98),(R u90 Z2995 90),(R Z4095 u120 120)⟩,⟨(R u18 Z972 18),Z2203,Z3463,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1404,Z2374,Z3860⟩,⟨(R u90 Z497 90),Z1751,(R (R Z2748 u119 119) u125 125),(R (R Z3977 u79 79) u120 120)⟩,⟨(R (R Z748 u31 31) u47 47),Z2020,Z3071,Z4124⟩,⟨(R u18 Z1082 18),Z2233,Z3546,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1470 u31 31) u61 61),Z2463,Z3903⟩,⟨Z558,(R u98 Z1827 98),(R u63 (R u55 Z2820 55) 63),Z4035⟩,⟨Z790,Z2086,(R (R Z3201 u61 61) u64 64),Z4149⟩,⟨Z1202,Z2265,Z3619,Z1202⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1529,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3929⟩,⟨Z622,Z1898,Z2940,Z4060⟩,⟨Z823,(R u34 Z2137 34),Z3328,Z823⟩,⟨Z1277,Z2315,Z3724,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1377,Z2358,Z3799⟩,⟨(R u1 Z421 1),(R (R Z1657 u95 95) u128 128),Z2681,Z3958⟩,⟨Z681,(R u55 Z1961 55),(R u90 Z3007 90),(R Z4106 u103 103)⟩,⟨(R u18 Z983 18),Z2217,Z3488,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1421 90),Z2380,Z3866⟩,⟨Z518,Z1769,Z2755,Z3985⟩,⟨Z778,Z2052,(R (R Z3093 u59 59) u64 64),(R Z4129 u120 120)⟩,⟨(R u18 Z1095 18),Z2247,Z3578,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1496 u95 95) u125 125),Z2470,Z3909⟩,⟨Z588,(R u98 Z1837 98),(R u55 Z2863 55),Z4041⟩,⟨Z795,Z2102,(R (R Z3225 u125 125) u128 128),Z4156⟩,⟨(R (R Z1233 u84 84) u120 120),Z2269,Z3635,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨Z309,Z1536,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z633,(R u34 Z1910 34),Z2958,Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2152 98),Z3339,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2326 u125 125),Z3737,(R u90 (R u82 Z1322 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1390 u95 95),Z2363,Z3833⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),(R u55 Z2712 55),(R Z3965 u79 79)⟩,⟨Z715,(R u55 Z1970 55),(R u127 Z3050 127),(R Z4111 u103 103)⟩,⟨Z1063,Z2222,Z3496,Z1063⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1427,(R (R Z2430 u79 79) u103 103),Z3875⟩,⟨Z525,(R (R Z1795 u97 97) u103 103),Z2776,(R Z4009 u120 120)⟩,⟨Z782,Z2064,Z3117,Z4135⟩,⟨(R (R Z1179 u95 95) u119 119),Z2254,Z3593,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1502,(R Z2485 u128 128),Z3916⟩,⟨Z612,(R u98 Z1841 98),Z2872,Z4049⟩,⟨Z815,(R Z2112 u97 97),(R u127 Z3258 127),Z4161⟩,⟨(R u90 Z1262 90),(R (R Z2299 u47 47) u61 61),Z3661,(R u90 Z1262 90)⟩⟩,⟨⟨Z329,(R u90 Z1545 90),Z2623,Z3939⟩,⟨Z651,(R u34 Z1918 34),(R Z2963 u125 125),Z4070⟩,⟨Z960,Z2166,Z3437,Z960⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2330,Z3756,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1399,Z2368,Z3841⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),Z2733,(R Z3971 u79 79)⟩,⟨Z722,Z2011,(R u127 Z3057 127),Z4118⟩,⟨(R (R Z1070 u81 81) u86 86),Z2228,Z3506,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1436 90),(R (R Z2458 u47 47) u64 64),Z3896⟩,⟨Z542,(R u34 Z1802 34),(R u63 (R u55 Z2808 55) 63),(R (R Z4022 u23 23) u103 103)⟩,⟨Z786,Z2076,(R Z3122 u128 128),Z4140⟩,⟨Z1196,Z2258,Z3614,Z1196⟩⟩,⟨⟨Z262,Z1509,Z2511,Z3923⟩,⟨Z616,Z1867,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨Z819,(R u34 Z2125 34),Z3319,Z4165⟩,⟨(R u90 Z1268 90),Z2306,Z3716,(R u90 Z1268 90)⟩⟩,⟨⟨Z363,(R (R Z1630 u31 31) u64 64),Z2636,Z3946⟩,⟨Z663,(R u98 Z1937 98),Z2971,Z4076⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2195 u47 47) u59 59),Z3452,(R (R Z964 u81 81) u84 84)⟩,⟨Z1341,Z2337,Z3761,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1370,Z2355,Z3773⟩,⟨Z406,(R (R Z1654 u95 95) u128 128),Z2647,Z3955⟩,⟨(R Z670 u79 79),(R u98 Z1948 98),Z2997,(R Z4103 u103 103)⟩,⟨(R u18 Z974 18),Z2205,Z3464,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1411,Z2375,Z3861⟩,⟨Z498,Z1753,(R (R Z2750 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),Z2021,Z3086,Z4125⟩,⟨(R u18 Z1083 18),Z2235,Z3572,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1471 u31 31) u61 61),Z2465,(R Z3906 u103 103)⟩,⟨(R Z560 u79 79),(R u98 Z1828 98),(R u63 (R u55 Z2823 55) 63),(R Z4038 u103 103)⟩,⟨Z791,Z2091,Z3220,Z4151⟩,⟨(R Z1205 u23 23),Z2266,Z3620,(R Z1205 u23 23)⟩⟩,⟨⟨Z300,Z1530,(R u34 (R u18 Z2551 18) 34),Z3930⟩,⟨Z628,(R (R Z1900 u97 97) u103 103),Z2942,(R Z4061 u120 120)⟩,⟨(R Z825 u79 79),(R u98 Z2145 98),Z3333,(R Z825 u79 79)⟩,⟨Z1280,Z2317,Z3726,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1381,Z2359,Z3813⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3959⟩,⟨Z694,(R u55 Z1964 55),(R u90 Z3010 90),(R Z4108 u103 103)⟩,⟨(R u18 Z986 18),Z2219,Z3489,(R u18 Z986 18)⟩⟩,⟨⟨Z172,(R u90 Z1423 90),(R u127 Z2411 127),Z3868⟩,⟨Z519,Z1780,Z2767,(R Z3993 u103 103)⟩,⟨Z779,Z2055,(R (R Z3094 u59 59) u64 64),Z4130⟩,⟨Z1156,Z2250,Z3579,Z1156⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),Z2472,Z3913⟩,⟨Z590,(R u98 Z1838 98),(R u55 Z2865 55),(R Z4046 u120 120)⟩,⟨Z796,Z2103,(R (R Z3226 u125 125) u128 128),Z4157⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z2271,Z3639,(R (R (R Z1234 u84 84) u86 86) u120 120)⟩⟩,⟨⟨Z315,(R u90 Z1538 90),Z2594,(R Z3936 u120 120)⟩,⟨Z634,(R u34 Z1911 34),(R Z2959 u125 125),(R Z4067 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2154 98),Z3341,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2327 u125 125),Z3739,(R u90 (R u82 Z1323 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1392 u95 95),Z2364,Z3835⟩,⟨(R u65 Z447 65),(R u34 Z1719 34),(R u55 Z2713 55),(R Z3966 u79 79)⟩,⟨Z718,(R u55 Z1974 55),(R u127 Z3051 127),(R Z4112 u103 103)⟩,⟨Z1064,Z2223,Z3498,Z1064⟩⟩,⟨⟨Z194,Z1430,Z2435,Z3878⟩,⟨Z529,Z1799,Z2787,Z4011⟩,⟨Z783,Z2065,(R Z3118 u128 128),Z4136⟩,⟨(R (R Z1180 u95 95) u119 119),Z2255,Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1503,(R Z2486 u128 128),Z3918⟩,⟨Z613,Z1852,(R Z2885 u64 64),Z4050⟩,⟨Z816,(R Z2114 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4162 u120 120)⟩,⟨(R u90 Z1264 90),(R (R Z2300 u47 47) u61 61),Z3670,(R u90 Z1264 90)⟩⟩,⟨⟨Z332,Z1606,Z2624,(R Z3940 u79 79)⟩,⟨Z652,(R u34 Z1924 34),(R Z2964 u125 125),Z4073⟩,⟨Z961,Z2170,Z3439,Z961⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2331,Z3758,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1400,Z2369,Z3849⟩,⟨Z459,(R u98 Z1739 98),Z2736,(R Z3972 u79 79)⟩,⟨Z723,Z2013,(R u127 Z3061 127),Z4119⟩,⟨(R (R Z1074 u81 81) u86 86),Z2229,Z3521,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z206 1),Z1439,(R (R Z2459 u47 47) u64 64),(R Z3897 u79 79)⟩,⟨Z546,(R u34 Z1810 34),(R u63 (R u55 Z2811 55) 63),(R Z4023 u23 23)⟩,⟨Z787,Z2077,(R Z3123 u128 128),Z4141⟩,⟨Z1197,Z2259,Z3615,Z1197⟩⟩,⟨⟨Z275,Z1510,Z2525,Z3924⟩,⟨Z617,Z1875,(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨Z820,(R u34 Z2128 34),Z3321,Z4167⟩,⟨(R u90 Z1271 90),Z2309,Z3718,(R u90 Z1271 90)⟩⟩,⟨⟨Z379,(R (R Z1631 u31 31) u64 64),(R Z2641 u119 119),(R Z3949 u103 103)⟩,⟨Z664,(R u98 Z1938 98),Z2977,Z4077⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2196 u47 47) u59 59),Z3456,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2339,Z3762,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

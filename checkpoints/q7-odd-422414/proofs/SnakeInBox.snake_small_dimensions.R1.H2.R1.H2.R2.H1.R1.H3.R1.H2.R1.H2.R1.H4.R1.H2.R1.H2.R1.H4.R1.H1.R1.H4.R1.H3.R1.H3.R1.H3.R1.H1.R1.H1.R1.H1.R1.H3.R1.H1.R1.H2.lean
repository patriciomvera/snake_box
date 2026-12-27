import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3342663) (lf 141838208024582) (lf 141838208024582)) (lf 720663361889681550) (lf 103916399599773) (lf 1843297)) (node (node (lf 918828891648401546) (lf 3375481) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046766631) (lf 129206375243915) (lf 130307900137643)) (node (node (lf 14161240211) (lf 128653464518686) (lf 14161240211) (lf 14161240211)) (lf 11142112670088899641358) (lf 132506252353737) (lf 68727597867061)) (node (lf 119309428072601) (lf 31339772796951) (lf 53332287234073) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 10625473221738958618640) (lf 1745097) (lf 1859683)) (node (node (lf 96216999387275) (lf 83572547584016) (lf 96216999387275) (lf 96216999387275)) (lf 32438747504683) (lf 13758980237) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 11215841098488869093392) (lf 14430134419) (lf 13872528070710125068344)) (node (lf 87421711769739) (lf 100617260679318) (lf 136904298930377) (lf 3359007))) (node (node (node (lf 110512261177481) (lf 3424615) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 118211393151111) (lf 1044962122311188646)) (node (node (lf 7600842271574514024582) (lf 86871619387416) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 837765199746654346) (lf 12322848423038629232654) (lf 1892527)) (node (node (lf 118208171548823) (lf 1966192) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 16443482325) (lf 68727329235005)) (node (lf 1286173) (lf 833265998702641304) (lf 1810525) (lf 3326247))) (node (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (lf 96218610196615) (lf 14564335817) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 1277980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 7896026205551422750854) (lf 136354475212896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852171315) (lf 118761685926086) (lf 778303)) (node (lf 8117414157133615939724) (lf 846779546229620890) (lf 14832738461) (lf 3506487)))) (node (node (node (node (lf 9799024774) (lf 3408207) (lf 9799024774) (lf 9799024774)) (lf 87421510402190) (lf 139100905906333) (lf 106390194929471083827036192)) (node (node (lf 43431850270727) (lf 3187075) (lf 43431850270727) (lf 43431850270727)) (lf 11879653543) (lf 1053955576194228362) (lf 68727060930667)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 8855446076609906966728) (lf 136905641074869)) (node (lf 7969822190145161576596) (lf 11437260579666835947542) (lf 123709622509781) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (lf 123705863954589) (lf 47834058006599) (lf 1917155)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (lf 58827831894059) (lf 15906611405) (lf 1135039063399416012)) (node (node (lf 30238650327059) (lf 113262180548666) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849705) (lf 7852433491) (lf 136905641107641)) (node (lf 10537361555) (lf 66524279136281) (lf 9150593986187843240136) (lf 3490079))) (node (node (node (lf 900812294652559497) (lf 3309929) (lf 900812294652559497) (lf 900812294652559497)) (lf 1368103) (lf 1035941177416278150) (lf 62129454243881)) (node (node (lf 44533509529617) (lf 113259898847256) (lf 44533509529617) (lf 44533509529617)) (lf 1417261) (lf 14027448519) (lf 62129722695761)) (node (node (lf 100615985488019) (lf 126457662455886) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 48934106587207) (lf 14020102025498287898684)) (node (lf 85835946946058649289785356) (lf 33539064487979) (lf 53332555702301) (lf 3408175))) (node (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (lf 127005875364007) (lf 14564270217) (lf 1080992019110232232)) (node (node (lf 5570224147) (lf 126454307012636) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 53331750395921) (lf 7852417075)) (node (node (lf 48932092846103) (lf 136354877866086) (lf 48932092846103) (lf 48932092846103)) (lf 12416622771) (lf 118211594469526) (lf 8658067553)) (node (lf 18144022421519) (lf 846779546229620890) (lf 139103322218701) (lf 3391803)))) (node (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (lf 53328528793629) (lf 4228341815) (lf 123709890896033)) (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (lf 12416589993) (lf 7315497035) (lf 68726792478765)) (node (node (lf 99516339658901) (lf 138550143057966) (lf 99516339658901) (lf 99516339658901)) (lf 11745419407) (lf 1728595) (lf 136355885252788)) (node (lf 1269787) (lf 101717107957911) (lf 136904298930391) (lf 3375377))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (lf 88521223381137) (lf 56630151012359) (lf 57731273252903)) (node (node (lf 113810124955787) (lf 117657408552976) (lf 113810124955787) (lf 113810124955787)) (lf 10994736881380184383498) (lf 1695823) (lf 1974507)) (node (node (lf 47830836371463) (lf 128655343566906) (lf 47830836371463) (lf 47830836371463)) (lf 797232803100295312) (lf 6241820693) (lf 136905573990584)) (node (lf 102815008776339) (lf 11511308765289616048152) (lf 14832787611) (lf 3178789))) (node (node (node (lf 5033287691) (lf 3441003) (lf 5033287691) (lf 5033287691)) (lf 30239724199943) (lf 7047028807) (lf 66528037642281)) (node (node (lf 114910844559501) (lf 128653061865496) (lf 114910844559501) (lf 114910844559501)) (lf 7315234859) (lf 13893197967) (lf 13577380161132188991536)) (node (node (lf 118208171532423) (lf 138552290541646) (lf 118208171532423) (lf 118208171532423)) (lf 102816485367955) (lf 12617996333166656897094) (lf 139104597410012)) (node (lf 121506572230805) (lf 11584834534455804051498) (lf 12839492372788570325020) (lf 3522863))) (node (node (node (lf 9887797121271134789642) (lf 3391859) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1035927981531660455) (lf 58829174317131) (lf 59930565173291)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 26941189349391) (lf 114912858316945) (lf 203416228479026)) (node (node (lf 119307280507029) (lf 138554169589866) (lf 119307280507029) (lf 119307280507029)) (lf 12685090997) (lf 66526963769431) (lf 3162371)) (node (lf 86441664369572614550798350) (lf 68723570860085) (lf 139103053652125) (lf 3244349)))) (node (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (lf 18143888220177) (lf 4228309023) (lf 123709823844512)) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 7315496973) (lf 13429788193594314162220)) (node (node (lf 954862087519273109) (lf 117659958689846) (lf 954862087519273109) (lf 954862087519273109)) (lf 26941189333009) (lf 1522263958689046546) (lf 66528305946681)) (node (lf 32437673615379) (lf 101167352135846) (lf 136903762043033) (lf 3375385))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (lf 725166411895472272) (lf 113812943986823) (lf 1612345298024710182)) (node (node (lf 113811198697607) (lf 131951059927056) (lf 113811198697607) (lf 113811198697607)) (lf 129205167038635) (lf 43435743043599) (lf 1925351)) (node (node (lf 100615582834835) (lf 1753174) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 14295916693) (lf 2072701)) (node (lf 12550660251) (lf 136901614297257) (lf 120960373571738) (lf 3326245))) (node (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (lf 10846928735012546469894) (lf 14027399367) (lf 136904835915977)) (node (node (lf 7674566190327676371080) (lf 86871887822876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686315) (lf 53331750412365) (lf 16175177937)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 102266662445202) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 121508719730829) (lf 103916399648939) (lf 15101304989) (lf 3359031))) (node (node (node (lf 112710479093899) (lf 3539315) (lf 112710479093899) (lf 112710479093899)) (lf 1384489) (lf 13893214411) (lf 1630362445917470762)) (node (node (lf 10403111059) (lf 113260301500446) (lf 10403111059) (lf 10403111059)) (lf 25841409253391) (lf 123709085573265) (lf 8121131061)) (node (lf 119307280507017) (lf 16443220149) (lf 66526963769429) (lf 3260675)) (node (lf 88521357615247) (lf 68723570745373) (lf 6510338079) (lf 3195205))))) (node (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (lf 87971601793174) (lf 139100906021037) (lf 106390194929471084095537232)) (node (node (lf 918828892453707914) (lf 3408249) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 15772278987) (lf 15772246187)) (node (node (lf 14161436819) (lf 131951999451166) (lf 14161436819) (lf 14161436819)) (lf 11142112669538808283150) (lf 123709085524113) (lf 13724936103172250435636)) (node (lf 119309428007049) (lf 31339772698647) (lf 66526963769369) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3211609) (lf 13355835527) (lf 13355835527)) (lf 10625756950164884619280) (lf 1745101) (lf 7181492323)) (node (node (lf 113809185431691) (lf 85771570872336) (lf 113809185431691) (lf 113809185431691)) (lf 58827026571307) (lf 14832771277) (lf 139104396091565)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914660876304) (lf 117661972979858) (lf 13872528070709319761976)) (node (lf 102815008792731) (lf 1515577) (lf 123709622395033) (lf 3408159))) (node (node (node (lf 900803498022609030) (lf 3457383) (lf 900803498022609030) (lf 900803498022609030)) (lf 1482921) (lf 127007486173319) (lf 1908841)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 114912858300615) (lf 1695919)) (node (node (lf 100615582834823) (lf 2031736) (lf 100615582834823) (lf 100615582834823)) (lf 32439284424723) (lf 14832803989) (lf 14020102025498824900700)) (node (lf 33537319477275) (lf 1116994424628740264) (lf 68725987057749) (lf 3309867))) (node (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (lf 100616656707719) (lf 15638077641) (lf 136904835670185)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 53331750412305) (lf 132507057856689)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 972895731106496662) (lf 210015311609918)) (node (lf 8117414155484147122316) (lf 103366643826858) (lf 16980353181) (lf 3522871)))) (node (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (lf 1318945) (lf 851282596235411612) (lf 106390194929469984315408416)) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (lf 12416524455) (lf 1679437) (lf 62129722712141)) (node (node (lf 10182981059645284720658) (lf 1425454) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 96218744414351) (lf 8265082710607389065360) (lf 139104664330421)) (node (lf 7969822186296669536392) (lf 11437260579666835849238) (lf 136903762043093) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521357598865) (lf 56630151028807) (lf 1892455)) (node (node (lf 96217938927759) (lf 102264245534736) (lf 96217938927759) (lf 96217938927759)) (lf 58827026554891) (lf 14832738445) (lf 1080994218401956012)) (node (node (lf 47830836371475) (lf 117660227125306) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849681) (lf 6241853525) (lf 136904835801273)) (node (lf 102814874558603) (lf 66524279119897) (lf 8265118743802991411352) (lf 3522847))) (node (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 1035945575462789254) (lf 66527500755017)) (node (node (lf 82209907429036952849072140) (lf 117657945423896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 14027448463) (lf 62129722695729)) (node (node (lf 118208171532435) (lf 128656685744206) (lf 118208171532435) (lf 118208171532435)) (lf 11289668611578937106450) (lf 48934106587159) (lf 139104664527069)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 68725987057693) (lf 3440943))) (node (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338427527) (lf 15638012041) (lf 1117024664621220008)) (node (node (lf 3422773267) (lf 128653330300956) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 62128917192777) (lf 203417436569682)) (node (node (lf 48932092846089) (lf 138553901154406) (lf 48932092846089) (lf 48932092846089)) (lf 12685058227) (lf 1777753) (lf 8658034801)) (node (lf 17044242358287) (lf 102816283967642) (lf 123709890863261) (lf 3473723)))) (node (node (node (node (lf 4764852231) (lf 3277139) (lf 4764852231) (lf 4764852231)) (lf 18144022437905) (lf 4228341807) (lf 123709622460577)) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (lf 11879653513) (lf 6241787981) (lf 68727060930637)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 792729753094504590) (lf 5839167571) (lf 138554908508340)) (node (lf 17044376608787) (lf 101717107859607) (lf 123709622509721) (lf 3490065))) (node (node (node (lf 9740205152083657170950) (lf 3440993) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863938201) (lf 56630687883271) (lf 1612345848116297798)) (node (node (lf 113811198697611) (lf 123154966773776) (lf 113811198697611) (lf 113811198697611)) (lf 102816082665643) (lf 44535523139599) (lf 1974503)) (node (node (lf 47832447049751) (lf 131953878499386) (lf 47832447049751) (lf 47832447049751)) (lf 1080961229026328744) (lf 14564368595) (lf 1121530463204868280)) (node (lf 10671579283) (lf 101717107974297) (lf 14832722075) (lf 3195173))) (node (node (node (lf 2885902347) (lf 3457387) (lf 2885902347) (lf 2885902347)) (lf 56628540203047) (lf 5973352521) (lf 13282196222757367775272)) (node (node (lf 114909770817673) (lf 131951596797976) (lf 114909770817673) (lf 114909770817673)) (lf 4094042157) (lf 13893165199) (lf 13577380161132188794928)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 102816619585683) (lf 12617996333166656897046) (lf 139104597409980)) (node (lf 103914654638221) (lf 11584834534455804051482) (lf 15101305045) (lf 3244337))) (node (node (node (lf 86321394720907) (lf 3424627) (lf 86321394720907) (lf 86321394720907)) (lf 1035923583082487942) (lf 58829174300683) (lf 59930564976683)) (node (node (lf 10403094675) (lf 100066161770526) (lf 10403094675) (lf 10403094675)) (lf 26941189316623) (lf 123709085573321) (lf 2007157)) (node (node (lf 88520954929289) (lf 136355548954736) (lf 88520954929289) (lf 88520954929289)) (lf 12416622741) (lf 53332287348761) (lf 3187075)) (node (lf 86441664369572614550765582) (lf 68723570860077) (lf 9298167940976408625308) (lf 3350935)))) (node (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (lf 53328528777241) (lf 4228243487) (lf 123709823778976)) (node (node (lf 43433863536647) (lf 3473791) (lf 43433863536647) (lf 43433863536647)) (lf 15637749897) (lf 14027432139) (lf 139104396091627)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 14430150867) (lf 66527500640313)) (node (lf 32437673615371) (lf 101167352135830) (lf 136904298930389) (lf 3244315))) (node (node (node (lf 110511187370119) (lf 3342691) (lf 110511187370119) (lf 110511187370119)) (lf 1008894837821505688) (lf 127008023060679) (lf 15638257863)) (node (node (lf 113811198828687) (lf 136349106503696) (lf 113811198828687) (lf 113811198828687)) (lf 102816082649227) (lf 12322848423588720623686) (lf 1925327)) (node (node (lf 118207768879251) (lf 1835104) (lf 118207768879251) (lf 118207768879251)) (lf 32439284441139) (lf 14832836821) (lf 70926889492573)) (node (lf 12550627475) (lf 136901614297241) (lf 14765670554) (lf 3162407))) (node (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (lf 10847144907794660253702) (lf 14564270279) (lf 136904835915945)) (node (node (lf 7674638247921714299016) (lf 95667980976156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992683) (lf 62127843434573) (lf 16175177905)) (node (node (lf 7896026205551489900690) (lf 126458870415456) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1482805) (lf 119311441748119) (lf 1139544861982818492)) (node (lf 6936696433977169445004) (lf 103916399648923) (lf 16980353237) (lf 3408183))) (node (node (node (lf 112711552835723) (lf 3178869) (lf 112711552835723) (lf 112711552835723)) (lf 3288670247) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (lf 34637770711055) (lf 132506252353741) (lf 8389566549)) (node (lf 101715631349909) (lf 16443154581) (lf 53332287332377) (lf 3293443)) (node (lf 88521357582479) (lf 11658900734476825231388) (lf 6376054863) (lf 3227973))))) (node (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 87971601793166) (lf 139100906021021) (lf 106390194929471084095537184)) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (lf 7046832169) (lf 13893197963) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 136350046027806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 132505178546321) (lf 139104933028053)) (node (lf 6789122479188201341064) (lf 30239992635415) (lf 66526426767385) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3178845) (lf 11208417415) (lf 11208417415)) (lf 88521357631641) (lf 14228750536) (lf 194620672491619)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 58827831877675) (lf 15906513101) (lf 132507057627309)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 97318524526737) (lf 1744981) (lf 136905641238745)) (node (lf 10671595675) (lf 66524279136309) (lf 136904298930329) (lf 3440927))) (node (node (node (lf 900812294115631238) (lf 3539303) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482925) (lf 127008023044231) (lf 66528037642343)) (node (node (lf 26939175854089) (lf 102264782405656) (lf 26939175854089) (lf 26939175854089)) (lf 1053937981860438154) (lf 14027448523) (lf 1080992568866095278)) (node (node (lf 118207768879239) (lf 2064508) (lf 118207768879239) (lf 118207768879239)) (lf 3959873587) (lf 16443416725) (lf 14020102025498824900668)) (node (lf 51129237069837) (lf 1116994424494424216) (lf 53332555767837) (lf 3326251))) (node (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (lf 127005875314855) (lf 14027399305) (lf 1117024664621465800)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 62127843434513) (lf 1085497268139327664)) (node (node (lf 31338296188951) (lf 128658296356966) (lf 31338296188951) (lf 31338296188951)) (lf 7852204085) (lf 118761685926038) (lf 8658067577)) (node (lf 8117414157133615890572) (lf 103366643826842) (lf 139103322218709) (lf 3211577)))) (node (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (lf 18144022470681) (lf 1135011022429913260) (lf 123709890961617)) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 5436448843) (lf 62129722712109)) (node (node (lf 86321931657363) (lf 123156980039726) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 8855378520966094717072) (lf 138555110105300)) (node (lf 7969822190145161576584) (lf 11437260579116744491030) (lf 119311441764505) (lf 3211529))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 123705863954585) (lf 56630687948871) (lf 57731273482311)) (node (node (lf 113810124972175) (lf 1179664) (lf 113810124972175) (lf 113810124972175)) (lf 58827831861259) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 47832446984211) (lf 123157785346106) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833297) (lf 7852466261) (lf 136905574121688)) (node (lf 10537361547) (lf 66524279021593) (lf 9150593986187708924056) (lf 3211553))) (node (node (node (lf 2885787659) (lf 3359083) (lf 2885787659) (lf 2885787659)) (lf 56628003282983) (lf 1646665) (lf 66527500754985)) (node (node (lf 82209907429036952849072136) (lf 123155503644696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009387) (lf 13893198023) (lf 70926084153393)) (node (node (lf 118209782145171) (lf 131955220676686) (lf 118209782145171) (lf 118209782145171)) (lf 102816619602099) (lf 48934106488855) (lf 139104664395965)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 68725718556701) (lf 3457327))) (node (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (lf 127005875298439) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 62128917192721) (lf 203417436569650)) (node (node (lf 84628054252200188107210760) (lf 131957099724906) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170901) (lf 53332287348821) (lf 8658034785)) (node (lf 86441664234464075638292494) (lf 1548349) (lf 139103322218653) (lf 3506491)))) (node (node (node (node (lf 2617434119) (lf 3342675) (lf 2617434119) (lf 2617434119)) (lf 53328528793625) (lf 4228341791) (lf 123709823844560)) (node (node (lf 43433863536651) (lf 3383707) (lf 43433863536651) (lf 43433863536651)) (lf 15637815465) (lf 7315529805) (lf 68727060930605)) (node (node (lf 954862087250813074) (lf 1490998) (lf 954862087250813074) (lf 954862087250813074)) (lf 1450033) (lf 5704933395) (lf 2039929)) (node (lf 17044376608779) (lf 100617327796375) (lf 136903762043081) (lf 3522833))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (lf 123705863938193) (lf 12027664488512367419398) (lf 1612345848116297766)) (node (node (lf 96217938911367) (lf 126453501706256) (lf 96217938911367) (lf 96217938911367)) (lf 96218878664843) (lf 44535523106831) (lf 1974479)) (node (node (lf 47832446984199) (lf 136351925076026) (lf 47832446984199) (lf 47832446984199)) (lf 1080961229026328720) (lf 14832804051) (lf 136904768684216)) (node (lf 102815008776331) (lf 136901614297269) (lf 14161633435) (lf 3227941))) (node (node (node (lf 5033385995) (lf 3539307) (lf 5033385995) (lf 5033385995)) (lf 56628003266567) (lf 7047159881) (lf 13282196226605859799080)) (node (node (lf 114910844690577) (lf 136349643374616) (lf 114910844690577) (lf 114910844690577)) (lf 7315267629) (lf 936862535504150670) (lf 13577380161131920359472)) (node (node (lf 118209782145159) (lf 131955757547606) (lf 118209782145159) (lf 118209782145159)) (lf 102266796671155) (lf 12617996333166656798742) (lf 139104597278908)) (node (lf 121508719763613) (lf 11584834534455803985946) (lf 15101305037) (lf 3162419))) (node (node (node (lf 95117487743115) (lf 3473779) (lf 95117487743115) (lf 95117487743115)) (lf 1035927981128999046) (lf 1486230763086635018) (lf 58830516477995)) (node (node (lf 12013707411) (lf 102265185058846) (lf 12013707411) (lf 12013707411)) (lf 34637904994319) (lf 114912858284177) (lf 8389599349)) (node (node (lf 101715631349911) (lf 138554572243056) (lf 101715631349911) (lf 101715631349911)) (lf 16443187381) (lf 66526426882121) (lf 3195139)) (node (lf 86441664369572064459407374) (lf 68723570860061) (lf 6510338135) (lf 3547567)))) (node (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (lf 53328528777233) (lf 178126521466952) (lf 123709555343520)) (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123400) (lf 14832738507) (lf 139104127639757)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688721) (lf 118211795902611) (lf 13872528070710125199448)) (node (lf 10404224881745549475850) (lf 828762948696850582) (lf 123709622493337) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3359079) (lf 92919001391241) (lf 92919001391241)) (lf 1008894837687255184) (lf 118210990497927) (lf 15638257831)) (node (node (lf 6420178585566483398790) (lf 138548129792016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167055019) (lf 12322848423588720623630) (lf 1925295)) (node (node (lf 87421443301511) (lf 1884262) (lf 87421443301511) (lf 87421443301511)) (lf 3691421747) (lf 16443449557) (lf 68727329366109)) (node (lf 12550627467) (lf 136901614280857) (lf 14765605018) (lf 3211559))) (node (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (lf 10847144912192706764806) (lf 15638012103) (lf 136905372803273)) (node (node (lf 7674638256168252850316) (lf 100066027552796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611234445) (lf 53331750412361) (lf 16175145169)) (node (node (lf 7896026202252887867526) (lf 128657893703776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825639475) (lf 119311441649815) (lf 1056863)) (node (lf 8117288054694580748428) (lf 103916399583387) (lf 14832803997) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 3342709) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 15772262603) (lf 1630361895557480490)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 11142112670088899674150) (lf 123709085556881) (lf 8389566517)) (node (lf 101715631349897) (lf 1499191) (lf 66526426865689) (lf 3326211)) (node (lf 87421577519247) (lf 103916399665309) (lf 6376054815) (lf 3293509))))) (node (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (lf 87971601760398) (lf 139100905971869) (lf 106390194929471084095471648)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (lf 7046897705) (lf 15772246155) (lf 1941613)) (node (node (lf 15944596496403) (lf 138549069316126) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 132506252353681) (lf 139104933028021)) (node (lf 7969714099905612644488) (lf 11437260579666835947558) (lf 103972048106303450790821912) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3244381) (lf 13355901063) (lf 13355901063)) (lf 88521357631633) (lf 1630279) (lf 1884387)) (node (node (lf 96216999387271) (lf 95667175669776) (lf 96216999387271) (lf 96216999387271)) (lf 32438747488267) (lf 14027432077) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 1523770) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 6241820755) (lf 136905641238713)) (node (lf 102814874558611) (lf 66524279136297) (lf 136903761928345) (lf 3473695))) (node (node (node (lf 900812294652502150) (lf 3178857) (lf 900812294652502150) (lf 900812294652502150)) (lf 12081004712) (lf 963883583378350214) (lf 62129454243913)) (node (node (lf 44532435656719) (lf 1245208) (lf 44532435656719) (lf 44532435656719)) (lf 1053944578930204810) (lf 114912858300559) (lf 1974385)) (node (node (lf 118209782161559) (lf 123159127523406) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 1761367) (lf 14020102025498824769596)) (node (lf 51131384569883) (lf 1531963) (lf 68725987057741) (lf 3359023))) (node (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (lf 100617059360903) (lf 15638143177) (lf 1117024664621465768)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 12684992653) (lf 62128917192781) (lf 7852548147)) (node (node (lf 48929945346057) (lf 131956831289446) (lf 48929945346057) (lf 48929945346057)) (lf 7852236853) (lf 118761685827734) (lf 8658067569)) (node (lf 1302559) (lf 103366643761306) (lf 123709890928797) (lf 3359035)))) (node (node (node (node (lf 1543626759) (lf 3490127) (lf 1543626759) (lf 1543626759)) (lf 18144022470673) (lf 1135011022027194524) (lf 123709890961569)) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (lf 15637749927) (lf 6241755211) (lf 68726792478797)) (node (node (lf 117108257235091) (lf 131953073193006) (lf 117108257235091) (lf 117108257235091)) (lf 11745452175) (lf 8855446076609772716176) (lf 138555110105268)) (node (lf 7969822190145161560200) (lf 101717107957927) (lf 123709622509769) (lf 3326221))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 13745036271623) (lf 13745036271623)) (lf 123705863954577) (lf 47834057990151) (lf 57731273482279)) (node (node (lf 96217938911371) (lf 113259361976336) (lf 96217938911371) (lf 96217938911371)) (lf 10994520702001000833034) (lf 8707854109071898132620) (lf 1135039063399170220)) (node (node (lf 30238650327047) (lf 126456320278586) (lf 30238650327047) (lf 30238650327047)) (lf 132503030800529) (lf 7852499029) (lf 136905574121656)) (node (lf 12550643867) (lf 11511025036863824265240) (lf 14832787659) (lf 3293473))) (node (node (node (lf 2885804043) (lf 3391851) (lf 2885804043) (lf 2885804043)) (lf 56628540153895) (lf 5973286983) (lf 66528037642313)) (node (node (lf 114908697059469) (lf 126454038577176) (lf 114908697059469) (lf 114908697059469)) (lf 3020251149) (lf 113813078204559) (lf 13577380161132188991568)) (node (node (lf 100615985488007) (lf 136353267253326) (lf 100615985488007) (lf 100615985488007)) (lf 100617462112403) (lf 47834326425623) (lf 139104127525053)) (node (lf 103914654638235) (lf 32439015923739) (lf 12839366271999003951132) (lf 3506479))) (node (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 819750800968704134) (lf 1663051) (lf 59930565173323)) (node (node (lf 5570453523) (lf 136349911810076) (lf 5570453523) (lf 5570453523)) (lf 26941189349415) (lf 123709085573325) (lf 203417436438578)) (node (node (lf 84122774184073) (lf 136355146301546) (lf 84122774184073) (lf 84122774184073)) (lf 16443154611) (lf 53332287348809) (lf 8657969249)) (node (lf 86441664369572614550798358) (lf 33539064504349) (lf 139103053717661) (lf 3522875)))) (node (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (lf 53328528793617) (lf 4228309039) (lf 1013430876934635680)) (node (node (lf 25840603750407) (lf 3408255) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 7315628109) (lf 13429788191944845393964)) (node (node (lf 954862087519248530) (lf 113261912113206) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688749) (lf 5839151123) (lf 66528306077785)) (node (lf 32437673631771) (lf 828762948696850582) (lf 119311441666201) (lf 3178773))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (lf 123705863905425) (lf 118211393167559) (lf 1612345848116068390)) (node (node (lf 113810124955783) (lf 128652524994576) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 52232104534087) (lf 1974447)) (node (node (lf 87421443301523) (lf 1687630) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026295952) (lf 16443416787) (lf 1121530463204868280)) (node (lf 10671579275) (lf 101717107875993) (lf 14765670602) (lf 3309861))) (node (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (lf 56628540137479) (lf 5973286921) (lf 136905372803303)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 1712209) (lf 16175177961)) (node (node (lf 6715326495144419672198) (lf 136353804124246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100067639189650) (lf 12617996332616565440534) (lf 139104060407996)) (node (lf 121508719730837) (lf 11584834533905444192282) (lf 16980386013) (lf 3277107))) (node (node (node (lf 95118293049483) (lf 3506547) (lf 95118293049483) (lf 95118293049483)) (lf 1035927981531652230) (lf 1486246156249423882) (lf 1630362445917470794)) (node (node (lf 14161191059) (lf 1294366) (lf 14161191059) (lf 14161191059)) (lf 34637770743847) (lf 132506252353743) (lf 8121131093)) (node (node (lf 119307817394327) (lf 138555109113976) (lf 119307817394327) (lf 119307817394327)) (lf 12685058197) (lf 66526426882073) (lf 3227907)) (node (lf 88521357615255) (lf 68723570810909) (lf 6510338127) (lf 3178821)))) (node (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (lf 53328528744465) (lf 1679561) (lf 1013430876934635680)) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 15906480331) (lf 139104127639725)) (node (node (lf 17044108140551) (lf 128655075131446) (lf 17044108140551) (lf 17044108140551)) (lf 62125695639569) (lf 14295916691) (lf 13872528070710125199416)) (node (lf 87421711769747) (lf 101167352037526) (lf 136903762026649) (lf 3490077))) (node (node (node (lf 110511187435657) (lf 3408231) (lf 110511187435657) (lf 110511187435657)) (lf 160532187676712) (lf 127008023109831) (lf 15503777959)) (node (node (lf 7600842263877932630150) (lf 85772107743256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167022219) (lf 12322848423588720590862) (lf 1892559)) (node (node (lf 100615985504407) (lf 1917034) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 14564368533) (lf 68727329366077)) (node (lf 6862900449933387776138) (lf 136901614182553) (lf 14094516378) (lf 3309863))) (node (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (lf 100617059377319) (lf 13490512009) (lf 136905372803241)) (node (node (lf 7674638256168252850312) (lf 102265050841116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218155) (lf 62127843434569) (lf 16175145137)) (node (node (lf 7896026205551489900678) (lf 131956428636256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094074931) (lf 118211661586583) (lf 1056831)) (node (lf 8117414157133615939732) (lf 102816351084699) (lf 16980353229) (lf 3473719))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 2751782921) (lf 13758980235) (lf 15906726091)) (node (node (lf 12013756563) (lf 126454441230366) (lf 12013756563) (lf 12013756563)) (lf 11142112670088899674126) (lf 132505178579089) (lf 68727597867093)) (node (lf 119307817394313) (lf 34638441930803) (lf 66526963769417) (lf 3350935)) (node (lf 720663361889681550) (lf 139100906021045) (lf 6375989279) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2436459831d1219 0x25e6456831d1215 0x25ee27085f70975 0x1b524bec4610849) (w 0x22c17f497f92f2 0x260e44a883c9303 0x1f2a3d0c8950f41 0x19144b04985910e)) (q (w 0x160c467498792b6 0x257c2c188d29313 0x26244ad498b92e6 0x221c442498992d2) (w 0x22144438864931b 0x264623085ac931f 0x1f1a4c9c5970849 0x221c4194995912a))) (q (q (w 0x26663048997910a 0x191438e499b8e42 0x267e3d0882e933b 0x224c3b149a183e6) (w 0x225441749a38f16 0x269e44a8892934b 0x18244d4c763105e 0x240c27688a49357)) (q (w 0x26be3c28842935b 0xa2c1cd49b18c72 0x269e4d388809367 0x120c2db49b58ec6) (w 0x26e60318008936f 0x224ddc49b12f9 0x10dc220842508f6 0x26fe44a8860937b)))) (q (q (q (w 0x1d8c36a89c19126 0x13c427a84249387 0x271e3c487aa938b 0x1a5c3fd887f10b1) (w 0x20e43c94697883a 0xbf24e4c86b0f27 0x265443049cb84a6 0x27360c883e6932b)) (q (w 0x227a4e7c89d0ec5 0x1eae3d587630f12 0x27463e688690f4d 0x274e276821f0c11) (w 0x23da4eac4131215 0x276648a89d78832 0x25fa4edc1450acd 0xaa417f497f8c8a))) (q (q (w 0x1f5644487d493bb 0x1d124efc1530411 0x27863b2870107e2 0x278e22c84610acd) (w 0x2796014843b04e5 0x1b3c4f3c9bf1079 0x1d9434486450c6e 0x27ae31f856693d3)) (q (w 0x1d4a4f6c9d103e1 0xc024f7c2db05be 0x24ea4f8c41b0f96 0x175c4a249f38466) (w 0x14cc4dd49f59276 0x16ec30c861b13ef 0x21fc3fd49f98b7a 0x27ee2e7841d104e))))) (q (q (q (q (w 0x18724fec5990e69 0x101449349ff8b46 0x22444184a01928a 0x5041014a03911e) (w 0x164c0a08186940b 0x28260578008940f 0x612505c78b1119 0x20e441b4a0d876e)) (q (w 0x2036434880c941f 0x203a508c5010c39 0x1f3e3e7880f9072 0x22509c7830fb9) (w 0x285e0d48a15835a 0x258a50cc8910fd1 0x1ffa50dc92d080a 0x28763dc841d0efe))) (q (q (w 0x179450fc4f30849 0x288630c861d0bd2 0x2250fc5d5143d 0x22643b14a238a42) (w 0x17a4277861a9133 0x28842d1859d084a 0x17a42f28424944b 0x289e24289368bcb)) (q (w 0x28a62ef84790b79 0x1f324c9c58d1325 0x8b45034a2b8f0a 0x28b60588008940f) (w 0x24e2517c3a30715 0x242a518c93b0bea 0x28d649b8a338d86 0x24dc51bc4ef0849)))) (q (q (q (w 0x23dc2fe89389473 0x28f60db80089477 0x22543ec4a3f8366 0xe2c3c387e09483) (w 0x221c40d47e18f52 0x1554521c7a51037 0x205e44a8816948b 0x284c3d24a479102)) (q (w 0x292e3c4886c9493 0x105447b4a4d8daa 0x1f34434889a949f 0x294618087cd8ec6) (w 0x202a529c7890fa1 0x12fc2aa8a559036 0x296613483a094af 0xe3252dc5df0849))) (q (q (w 0x15c44914a5d868a 0x20ba52fc91b1232 0x22444474a61902e 0x1ea63c387a894c7) (w 0x2972532c5990e61 0x222c3d94a678822 0x822534c23f0fca 0x20dc3034a6b8176)) (q (w 0x174c21247878f0e 0x29be0da800894db 0x1072538ca4503d9 0x1dfc3dc4a738fee) (w 0x21c4377477f847e 0x12142de47b98f02 0x29de057820494eb 0x2420b81b51216)))))) (q (q (q (q (q (w 0x80a53cc927122a 0x29f60d88a7b826e 0xf9a53cc92714f2 0x2a0615b8a7f837a) (w 0x822541c06107d5 0x14842b24a858372 0x24dc2908a2c950f 0x2a2e05782089513)) (q (w 0x28b449b4a8d836a 0x2a3e20b890a945b 0x2a4649b89150176 0x2a4e0da81b10011) (w 0xf4c54aca190fb5 0x12140044a97871a 0x2a6e1a283d29533 0x80c102814b1411))) (q (q (w 0x2a7e0d98202953b 0x6cc0044aa18292 0x2a962eb85ba9547 0x20bc553c895100d) (w 0x250a555c4bf1553 0x13ec30a4aad8eca 0x1c1432e85e5084a 0x250a557c7310e6a)) (q (w 0x20343d34ab18ed6 0x250a55ac4bf1567 0x207255bc93b0eda 0x26143ee4ab9935e) (w 0x2aee1c58301130b 0xddc2a181d7022d 0x2af652281f283af 0x16da55fc8871015)))) (q (q (q (w 0x106c4854ac1890a 0x191431b4ac391ee 0x150c0e88116958b 0x295c49b41d181e6) (w 0x188c4804a579272 0x2b26311895c958f 0x772565c36d022d 0x27440f94acd8bc2)) (q (w 0xd624e8c41b0602 0x20e444e4acf86de 0x2b463d581f2913b 0x4e4569c3530735) (w 0x219e3c2886695ab 0x143e21084230a1d 0x2b5e44088951099 0x1b3c4c7c98f0e45))) (q (q (w 0xfd415483d495b3 0x2b7628885be95b7 0xf8c1f380ff06ad 0x2b86443887295bf) (w 0x2b8e02d806101ad 0x80a44ac89510dd 0x2b9e0a08ae5844a 0x1222574c371081d)) (q (w 0x2bae2dd85bf093a 0xd4c1f24aed8176 0x2bc637a874695df 0xaa198c2910661) (w 0x2dc0044af38882 0x2bde44a886095eb 0x1f6a57cc51b0849 0x21ba57dc8711122))))) (q (q (q (q (w 0x1bb4505c7471416 0x2bf63ae834507ea 0x11b2305c9970c15 0x22043914aff8532) (w 0x5440a580089603 0x2b62582c4851607 0x2b663ae86890c8a 0x81407c81511479)) (q (w 0xdc41f24b07840e 0x298c4414b0986d2 0xc0c4c283869107 0x2c2e3b083450552) (w 0xf941f582db0589 0x2c3e4448770961b 0x2c4611f80010f62 0x2c589c2a30556))) (q (q (w 0x2c5e2c18720962b 0x2baa58cc89110e1 0x22544404b1b8a42 0xe2258fc6ed163b) (w 0x2c863b086ed15f6 0x18e2591c2a90605 0x2bec1c64b258492 0x20fa593c7610dda)) (q (w 0x23da41fc8711122 0x1bd44a24b298bf2 0x2cb623786769657 0x1dc63b987710001) (w 0x1dce0a781490011 0x1bba431ca6310c5 0x3141814b2f8dea 0x1e0c3cc87cb02da)))) (q (q (q (w 0xe2c3ec87dd0f16 0x49c3b083a90aee 0x5b6311867c818b 0x1e663f5878510a6) (w 0x1fa4598c8910f91 0x2cd629a85f29667 0x249a59bc3450711 0x6e42dd4b398552)) (q (w 0x2cf607c80089677 0x1e243f74b3f803e 0x1fbe1d48b168f13 0x1fba58bc0fd0a45) (w 0x18e2305c5830c16 0x2dc10347ef84a6 0x26564ca83009683 0x2d0e276831d0da9))) (q (q (w 0x201a5a2c6450e45 0x1bcc3a84807937e 0x2d1e27686d4937f 0x1d424c7c98f0da9) (w 0x2ca449d4b498d36 0x2d2e05a80089653 0x16dc5a6c5db14b5 0x2d4651f85be969f)) (q (w 0x2d4e0dd85210b7d 0x11b25aac53d0e21 0xb141f34b578c86 0x2c341ab824506d6) (w 0x21c6598887096b3 0x26fa598c403048d 0x16ea4dfc6eb0d0e 0x12142df4b5b8376))))))) (q (q (q (q (q (q (w 0x21a6434885296bb 0xde43a84b5f8fd6 0xdbc3884b618eae 0x2d961bc871096c7) (w 0x127c5b3c7570ea2 0x2dae448884e96d3 0x2d7c33c4b6d8fb6 0x14dc2914b5f87aa)) (q (w 0x2dc61b7835696df 0x4f45b9c1370011 0x21cc443885096eb 0x2dde375867710e7) (w 0x2de637588730cf9 0x2bd25bdc78907a1 0x6e41f54af58162 0x2dfe2a0875696fb))) (q (q (w 0x16fa50fc5d3143d 0x2ec4854b818906 0x1d745a24b839476 0x1d263448748968b) (w 0x16dc2de81011479 0x2e1635d8936947b 0x26ca5c3c9390bf6 0x9dc139810301fa)) (q (w 0x28fc51686bf0b7e 0x109427984d50176 0x28c451e85d30baa 0x24e42fd89371476) (w 0x250c321872c9367 0x21845c4c97f0daa 0xaa417e87c70f16 0x25e42db89270a6e)))) (q (q (q (w 0x109430986110372 0x81c1048941127a 0x135c27984ef09f2 0x1ad436186bf146a) (w 0x26cc05b802509aa 0x28c412487610eba 0x24e42fd89371476 0x134c4d9cb87127e)) (q (w 0x2e2e49c85fb126e 0x16fc5c58b170411 0xa451f85bd0ba6 0x26ce4d98a311476) (w 0x25125c5c3a91285 0xfb41fa86870eae 0x213c5c6c3d50cf6 0xbf43e487810fd2))) (q (q (w 0x28d44a089790552 0x238449386b50d86 0x6942d981b9045e 0x1d8410482070322) (w 0x24dc51d8a310492 0x2e1c49f89390bf6 0x2e1e01289b308de 0x2e3e36186bf04ed)) (q (w 0x28fc00482090292 0x26cc2428a3b170e 0x134449c85fb126e 0x26cc49c85fb126e) (w 0x2dc01282089367 0xdcc29f8118970f 0x11e42124119820a 0x10925c9c58f1723))))) (q (q (q (q (w 0x15a42b284370b12 0x11e40048521172b 0x53454c4b97890a 0x2e5e4d98b971733) (w 0x15945cdc45b0891 0x14841348b9d8ad2 0x18c1178009017e 0x54c51f82090406)) (q (w 0x26cc49b85ff11ee 0x2e862678568973f 0x2e825cbcb97173d 0x28fc00482090a42) (w 0x24dc47b84851732 0x159a5ccc5f70bf2 0x159a5cfc58f086e 0x14cc29a86150986))) (q (q (w 0x2e865cf8b95084a 0x26cc5cc8b971275 0x15a42998b92972f 0x944d980290ace) (w 0x16d41044b93972e 0x17fc5d1c8f71733 0x23dc2da8b86974b 0x24dc5c9893b0bf2)) (q (w 0x940148569174a 0x2e4e4d98b970042 0x250c3e88a4b12fd 0x8f4154859905fa) (w 0x81c0dc81a5124e 0x25e42fc88f70b7a 0x28e425184f11276 0x278c4a0893f084a)))) (q (q (q (w 0x135435a86bb09ae 0x9243b0875d0962 0x9b449e80211726 0x15a429982671216) (w 0x944d980290ace 0x19f425b86389497 0x1e043c1884f1082 0xaa418187c90f96)) (q (w 0x25fa25bc7610c46 0x25042728979132a 0x23c25b893f0d62 0x6e44568943124e) (w 0x81c104822f0b22 0x17fc2fb88f71276 0x24f44858a4b126e 0xa413682670ace))) (q (q (w 0x1d843ae8021004a 0x1a12525c9b30492 0x279403082410d5e 0x2431383110d62) (w 0x1484212856713d6 0x175c29a85d50c1e 0x80c1048a3d0b7e 0x183c4f549e5947e)) (q (w 0x2e5e51f8203147a 0x24f25d2c6890da5 0x92448584b7172e 0x279449f8209010e) (w 0x28fc2fb893b02a6 0x2e4c52585ff11ee 0x183c2b244b79366 0x103a5d3c5b913cb)))))) (q (q (q (q (q (w 0x175c1398ba98482 0xf9c51e8b97069a 0x2bc25b892707d6 0x2e9c290800900c2) (w 0x28fc10482030452 0x17dc47b893b02a6 0x292c5c989b30bfe 0x221e4438840896f)) (q (w 0x28fc1048a890b7d 0x54c25b8a4b1726 0x13cc51c4a899366 0x175430a4b97926e) (w 0x146c21b8559084a 0x10942c7846c974f 0x9cc2ea828f051a 0x135405986bf0b7a))) (q (q (w 0x18525d3c51b174e 0x16c402f84d50ab2 0x146c0048b97174e 0x10925d3c9370a42) (w 0x17c2ea84d5086e 0x10925d5c5bf1582 0x174c30a4bad8baa 0x17542db4baf8b12)) (q (w 0x240a68b951763 0x18625d5cbaf1756 0x51c2dc8a170472 0x2e5c5ca85890ba6) (w 0x2e9c5d584ef09f2 0x2a2447b85f91276 0x2e4c52584b7126e 0xfd447044b79366)))) (q (q (q (w 0x2e5c2e985b69497 0xa42b44a898962 0x14ec2124b93804a 0x23dc5c98b509757) (w 0x26cc544893b0bf2 0x12dc36182769513 0xa426a4baf8d7e 0x2a245d78bb38042)) (q (w 0x2c1c30785b69513 0x8401280290ac6 0x17dc47b893b16a2 0x26cc54489370bfe) (w 0x2c1e5cf89369513 0x28b649b80b71459 0x2d46544851b1365 0x24dc5cb8bb3174d))) (q (q (w 0x2e9e5a88a891366 0x1ac13a82410109 0x2bc117830d0d82 0x17642ea8a3f153a) (w 0x25e40478aba953b 0x250c4a088ad0752 0x1ccc2808503118e 0x45c2368a070236)) (q (w 0xa3c14685670e26 0x9bc21d82430516 0x163c54e890b04ee 0x17542ec85d7084a) (w 0x9243b08a3d0012 0x23dc5a884b7122a 0x2a245d385210bfe 0x1d544a24a079366))))) (q (q (q (q (w 0xf4c37986f507da 0x1e0444087e90e42 0xe1c3ec87db0f16 0x6440dc8927068a) (w 0x10941d485d50b7a 0x16442c788c71286 0x1d843ae856b0b26 0x2d4425b89150492)) (q (w 0x26cc5d385ff11ee 0x281c01280290ace 0x21c43784a079366 0x25e431182a905fa) (w 0x250449e893f09e2 0x1afc35d8a35084a 0x2ecc4f186b50d86 0x14441248761004a))) (q (q (w 0xd142fb851b126e 0x281c49d84b7122a 0x2e1a544c9b31512 0x24dc54489270372) (w 0x24ec2fc88f70bee 0x17dc49b8b8f140e 0x281e25b8a071276 0x2c0c544c1b30411)) (q (w 0x27964f285ba953b 0x250a55dca3f0411 0x2d4637986f50e5a 0x27d445684e513d1) (w 0x1744a1861501b6 0x12244a087351276 0x1adc14585f7127e 0x117c22e83070d7a)))) (q (q (q (w 0x24dc20f845b08b2 0x24f4224827704ea 0x12dc124863f099a 0xc1e0148427140e) (w 0x9de014831104ed 0x10944f4c49d0b75 0x9dc21d85650b12 0x24ec58181b30a42)) (q (w 0x242ff85f711ee 0xc1c2678063126e 0x281c25b89b30052 0x24dc2c48b9084ef) (w 0x23dc2fc85ff1276 0x14842b485610296 0x2413b8a071366 0x2ca2183ca0700c6))) (q (q (w 0x15a42b0814b0b1e 0x9dc4d983070a42 0xc1e50380630012 0x241838a9d1365) (w 0x17fc5c78936953b 0x12dc54e88f71653 0x2ca625b8b28953b 0x250c49383a91615)) (q (w 0xa2c1ab873507d6 0x242c137808f0486 0x1c25b89150492 0x121c49f806700d2) (w 0x2c9a585ca07153a 0x1d6c1a289450dea 0x250c38889270816 0x1aac1ab873507d6)))))))) (q (q (q (q (q (q (q (w 0x188c12082430516 0x2c2c360893d04ea 0x14042818229115a 0x16bc30a89f908c6) (w 0x46c0a088c70ac2 0x163c243893f0412 0x245412485f71276 0x107c033800704ee)) (q (w 0x1a42108b2911ee 0x12dc1838a07153a 0x2a745038a271366 0x2c2e2fb8a26860f) (w 0x109428d85890ac1 0xc1c13b89b308fe 0x281c54e8b0b1276 0x2e4c4fb8566860f))) (q (q (w 0x9413b8a071366 0x17e45d149f7860e 0x2e4c0128021140e 0x1b4254ec9b3060e) (w 0x2c9e17e86350ce2 0x1e0c3e3883d10ca 0x2d1444088850f16 0x36c1d4864512f2)) (q (w 0x164425088c71286 0x2a7449d8ba10b26 0x250449f856b0512 0x1aec2b3893d04e2) (w 0x1afc51a86c30d6a 0x1d843ae84b113ee 0x12dc48a89b30492 0x940108277140e)))) (q (q (q (w 0x2e4a138c307003a 0x23dc01280211732 0xc1c13889370bfe 0x2e32138c9b3140e) (w 0x9de3b087e7109a 0xc1e29e84690849 0xac18384c50c29 0x15a45188a3b147e)) (q (w 0xf541f68755099a 0x16d42d987850fd6 0x127c33d848910a6 0x11bc13887610d0e) (w 0x12de49f80670322 0x19c24d84c50911 0xac51f8a3a910b 0x9c424483071742))) (q (q (w 0x221430a875100ce 0x24dc23c85b31462 0x16d42b489390bf6 0x19c2668488910b) (w 0xb843728940899b 0x102c49e899d0c86 0x15ac4a188810e3a 0x1e2c3798379088a)) (q (w 0x1d5c51f86150b22 0x24ec49c82770ea2 0x17fc2fb85fb11ee 0x127424d8479126e) (w 0x24fc25b8885099a 0x249c0c8846f0eba 0x163c21244b791c2 0x24e42b284cd8b12))))) (q (q (q (q (w 0x17dc2fd85b51276 0x221623e8483126e 0x221403386c30911 0xc4c170840a9367) (w 0x127c3a8875706f2 0xaa448589b3093a 0x24fc13884b7053e 0x245225bc927110a)) (q (w 0x27de1d183a9073e 0x19f2503c4e515b1 0x214c39183030c5e 0x1e043c288810f92) (w 0x9dc3f487eb0f16 0x242c04782a907aa 0x27dc50389410d6e 0x231c4a1893d115a))) (q (q (w 0x1644222856b045e 0x185430d85690b26 0x23dc49d8939147e 0x17fc2fb85fb0b6a) (w 0x9c43b0875d126e 0x221449f819108de 0x11e424d849d07ea 0x12dc4a288e1124e)) (q (w 0x1a2435a894084ef 0x1fac3c288530cf6 0x26cc48582a907aa 0x25141fa82770912) (w 0x11bc3b088e1096e 0x221449f80670322 0x11042b44277924e 0x69450b8a3b096f)))) (q (q (q (w 0x8a430d48858b6a 0x23dc2ff89369367 0x23da442c1a5110a 0x281e49b85ff0372) (w 0x6ec51d84b70011 0x281c03385b50372 0x109213bc88504ee 0x18542b3849b08b2)) (q (w 0x281e10488f6910b 0x2bca54ec2770bfe 0x1094004856708d2 0x121428d8521137a) (w 0x17e450349bd88f2 0x9c44de8b951276 0x2a7449b847904ee 0xe2c4c282fc937b))) (q (q (w 0x49c3b083a9018a 0x26162d08424818b 0x82451d4a078a66 0x134413bc277137a) (w 0x31612980c4937b 0x28b254ec3390741 0x2b662fc88f70a42 0x190c2728979131d)) (q (w 0x1d7435986411282 0xf124c7c8ad04e2 0xe7c2078b298482 0xdac5aa83570ea2) (w 0xaa449383eb07ce 0x1d444a24b8d853e 0x2de45c7c6f30dea 0x263c49e8623171a)))))) (q (q (q (q (q (w 0x242c30d822913ee 0x29405a893f0c52 0x127c23e88c71286 0x13342c985910012) (w 0x14842d7856b1376 0x159c28885330b6a 0x18c23782710ad2 0x24ec2ff88f704ee)) (q (w 0x24dc2fd89390bee 0x27a4266498f937a 0x28fc00485210aca 0x9dc031898f0046) (w 0x17dc49d85ff11ee 0x26f449b85fb1272 0x263e266856684ef 0x2e5c2ff820711ed))) (q (q (w 0x2c7437749bd8c26 0x25141a286f50e42 0x2d541cf8755122a 0x90412182970816) (w 0xac4fb89270092 0x1d742de8a3d0372 0x231c2b5827704e2 0x23dc114822f1286)) (q (w 0x135430d89370bfe 0x107c2888277137a 0x9dc0fc85bc937b 0x6bc59c82fe963b) (w 0x1e2c11c89790f8e 0x2d1400488810152 0x27dc4a0893f00be 0x1b0c35a86bb0b7a)))) (q (q (q (w 0x24dc35f893d146a 0x186c58e88f70bfe 0x15ac29082710ec2 0x26f40438943118e) (w 0x9dc2b385930b22 0x189a58ec51b131e 0x24fc5a2c6850d72 0x2e3614f82a916f3)) (q (w 0x1e2c4408b8f0e41 0x25e45c682ff0f8e 0x2d44fb89271216 0x1d742de8a3d0372) (w 0x21c13b82710ec2 0x13f42ff894111ee 0x2c745cb84fb094a 0x164c463856b137a))) (q (q (w 0x263c2b385911286 0x26f613b85b70a36 0xe7c4a180c51229 0x14dc14b829b0e66) (w 0x2e5c45688c70092 0x82c309822d09e6 0x81c26a80d30552 0x6e405b802b124e)) (q (w 0x16f451e893d127e 0x16dc35f8a350d76 0x24e451d85fb126e 0x31613b8271137a) (w 0x2bcc278817f0479 0x28f41038425034a 0x28b426a89e30b7a 0x146c290893711ee))))) (q (q (q (q (w 0x15a42b385f70bf2 0x9c40628a311276 0x14d421240c584ee 0x314251856913c6) (w 0x5fe2ea84cc81a7 0x15a42b38ad91276 0x9dc49b80d309aa 0x17544c740d3818a)) (q (w 0x31406985f71276 0x1bf42198b1281a7 0x1d0c33c86390c92 0x223442788410da2) (w 0x1e2c3c0878310c2 0xc043e387c90f96 0xe8448a862304a6 0x16fc34489790206))) (q (q (w 0x6cc49e8941127e 0x1afc35a86bb01c6 0x21c5c18a2d015a 0x174c5cb84d50d86) (w 0x17ec2fa893713ea 0x34c49c8a311476 0x1d843ae80c50b82 0x1c4a062c27704e2)) (q (w 0x34e396873506ea 0x23dc51d85ff160d 0x40c03080088c27 0x8241f283e70046) (w 0xfd449381b90b7e 0x17ec49b484f87da 0x159451f89390872 0x31422d82770b7e)))) (q (q (q (w 0x249c5418008937b 0x245449c83450a42 0x21bc37783390742 0x1d1c2fd888d0f16) (w 0x8c2698b51126e 0x26f428885b10412 0x116c22e8613109e 0x174c2ea88e1084a)) (q (w 0x1d742e089f50bb2 0x1804062827704e2 0xbf431786788c27 0x21843e488530da2) (w 0x1fac3c587810f0a 0x1a241ea87e70fd2 0xaa43b0875d07ea 0x14cc2ac85228f03))) (q (q (w 0x16f430a85b70202 0x184e06282770c26 0x2eb23f3c2770b6d 0x25e43c047e98ba6) (w 0x213e1f289268f03 0x242a429c5770e41 0x90419a47818f02 0x1d745c44335866e)) (q (w 0x190c14e433792f2 0x184c26480c4937b 0x1d845af44c9926e 0x1bac3218b509507) (w 0x1e2c41e886f0c66 0xc4c18a86d310c2 0xfd43448a83053e 0x20f631182710eba))))))) (q (q (q (q (q (q (w 0x102c17082db0625 0x25143a8875706f2 0x9c449f86c5107a 0x250449e88e1124e) (w 0x1e2c4308336907b 0x1d5c3e387131507 0x23c12282db05fe 0x242c4bc829f0582)) (q (w 0x250441e86bd0d0a 0x129427e84fb115a 0x156428d8627084a 0x111449e87e70a22) (w 0x28fc0dc81a50046 0x9dc3b08191036e 0x184c22c84d7084e 0x17ec49c84b1018a))) (q (q (w 0xb0613b85bd0992 0x2e5c277851b1729 0x23dc51d85ff126e 0x29b2160c6130582) (w 0x184c22c82c10946 0x2b642df42c1818a 0x23dc2208a3f0412 0x17dc49b82770bf2)) (q (w 0xb0451880c51276 0x9de0a88a3c818b 0x34c5a8860b1285 0x82c11e85e3128a) (w 0x1094102846309ea 0x14d426a84d70946 0x24543ae855f0ab6 0x50446380b102a6)))) (q (q (q (w 0x2c2c13b85c1036e 0x24dc2fc88f71606 0x16fc062893b0bee 0x23dc5818b0b036e) (w 0x9de062893b0bf2 0x94c31a888713e1 0x51c23689150c86 0x28c11c897902e6)) (q (w 0x24fc311800911ee 0x7c516861d1282 0x1ad435d893d010e 0x1afc26a8a350d86) (w 0x10dc2b080fd0b5e 0x176406284b109e6 0x175426685d3084a 0xce41f5417384ee))) (q (q (w 0x2bf459082c1924e 0xcda264c0c50236 0x190449e8253132a 0x25e41d484c90c42) (w 0x2d444a089430e1a 0x135c231850101a6 0x242c13887610c3a 0x17e6311893e866f)) (q (w 0x18419b460b927a 0x21c0fd809f015e 0x282c3774337818a 0x184e3ae834507ea) (w 0x24f4386c6b31281 0xafc49f86230d12 0x1d1c3a183ed07ce 0xc7438647e78eba))))) (q (q (q (q (w 0x188c04782ff127a 0xafc15d893f1216 0x1bbc19c83eb053e 0x22343c587c710de) (w 0x1d8430989270fce 0x1f6435e8a828e1b 0x188c2728389127e 0x1cc449e89410746)) (q (w 0x1b9c4a186590cba 0x1c3437986f516a2 0x22b4062811b0ec2 0xf4454a83888e1b) (w 0x249c14f834507ea 0xda404283e500d6 0xe8c1e0824506e2 0x2d444a187310cc6))) (q (q (w 0x46c3b086f30dea 0x1f9e48a88e1018a 0xea441ec7311285 0xd5c590836f06d2) (w 0x1d1c1f683e50672 0x249c437878b111a 0x1c343f386130dd6 0x46c3ae8205045e)) (q (w 0x17fc47b88e1018a 0x16bc19b88c7122a 0x27d42e085110abe 0x176447085d70c02) (w 0x175426685d3084a 0x54c48a814b04ee 0x5044638b03036e 0x5cc49b85ff11ee)))) (q (q (q (w 0x17e42644337818a 0xea42df8069090e 0x17045a880d31286 0x175c2e9860113ea) (w 0x24f40db85d911c2 0xcdc2b0845d0876 0x2c0c0a08915118e 0x24dc2ff88f702a6)) (q (w 0x175421284cd02e6 0x5ce13b80c50ba6 0x133451c847909a9 0x9c2b0858f0b12) (w 0x24dc59f80f90012 0x18542618560866f 0xcdc2dc8479099a 0x2c0c47b85ff126e))) (q (q (w 0xcde0b98277018a 0x16da261c1730b75 0x5cc19b84c300ce 0x24dc5cb84d4866f) (w 0x6dc02f88f70bfe 0x2bdc36944c380ce 0x1d745a886890dd6 0x1c1c14883c08993)) (q (w 0x1a1c4a187510e6a 0x1d7436a86d30c8a 0x26fc33b4613862a 0x1e2c426886f0e1b) (w 0x13244a2861310c2 0x9c43628313062a 0x24f4311894109ae 0x118c2808641127e)))))) (q (q (q (q (q (w 0x54c0a0861504e2 0x109431485ff11ee 0x1a40318487126e 0x16f4237848508fe) (w 0x14440b982770986 0x146c062855b0abe 0x2e5c30a4271866e 0x9c458188f70bfe)) (q (w 0x5cc19b855b0a36 0x1cb20b9c0c504ee 0x1d0c138c6430de6 0x1d74430888d0da2) (w 0xcde321873484ef 0x21843e58843164d 0x1f7c3c587830f0a 0x19141c587d90fba))) (q (q (w 0x94c3b0875d0752 0x1cc414c86688987 0x131430d44c98e5a 0x28c406285b303ee) (w 0x24e42fd89371476 0xaa4160461382e6 0x1f6417e838d053e 0x250c13b878b0f8e)) (q (w 0x94c34489790986 0x24f44a0860f045e 0x1afc36186b5040a 0x46c3b084d1146a) (w 0x231c241893f1462 0x12143b9891516ea 0x28ec06285fb126e 0x17d44fa85c10c26)))) (q (q (q (w 0x184c2dd81731272 0x25e4261894284ef 0x24f44a0822f140e 0x1b0c35a89f90c2a) (w 0x46c2628a350d7e 0x120c49f84791462 0x1dcc48a8b75118e 0x3142fd8937090a)) (q (w 0x9dc2d786131476 0x1aaa13bc1731272 0x1d443aa82c185d2 0x18642998b968987) (w 0x9c00f81f709aa 0x27d451e85b70b7a 0x1e0449f4613926e 0x238427c893d1282))) (q (q (w 0x1b0c35a86bb124e 0x6e40d284d50d7e 0x16f4013801f0322 0x9dc3098937147a) (w 0x28ec49c85fb0bea 0x184e06281731462 0x184c2e98b170189 0x13523aec1731462)) (q (w 0x7f651f81fd004e 0x2e5c0fe875d0b7d 0x28c406286130ba6 0x24e42fd89371476) (w 0x28da062c27702e6 0x29343e8417389e6 0x9de145827283fb 0x1d761d086138736))))) (q (q (q (q (w 0x1e060a4820301fe 0x10740008b0f0fed 0xcec1a18b108f07 0x159429a86188f0b) (w 0x1f1e28084248f17 0x18623e8c09f0409 0x8fa3ecc61d0946 0x118430c47dd943a)) (q (w 0x14f43a847e78c36 0x13ec36c84250fef 0x213629985b69087 0x1cb2437c5330a45) (w 0x8bc10249958cc6 0xde420749bf813e 0x10421249f18e9a 0x281e3b489448083))) (q (q (w 0x1822223c45b088d 0x20e44354a0b89da 0x177c23e85bc943b 0x276e4c989da9463) (w 0x1d5251bc22d14f9 0x16543964a398bae 0xa643984a3b8cc6 0x22c4544a3d8e5a)) (q (w 0x12ac06d49099212 0x27a42df4a4d8946 0x17f409181ee93d3 0x2a0e1a7839a94db) (w 0x269e3b189a70e41 0x26a43024a958dea 0x2bce2c8856495b3 0x122257bc2e90ea1)))) (q (q (q (w 0x2bf62dd85b700ce 0x29261c48a4903e5 0x185430c82350a19 0x1bc2583c4230842) (w 0x180a585c67d079e 0x2c3e27084bd1552 0x182258bc6890ced 0x109258ec55514c2)) (q (w 0x2612590c5a30b3a 0x13ec3e349858b36 0x267e4cf86088f8f 0x105620a819703dd) (w 0x19142c189990e45 0x37400c80469333 0x10fc2b44b2781c2 0x20de50e8836967f))) (q (q (w 0x287632384eb0d9d 0x7fa5afc1a50409 0x12ea0ffc09f0456 0x1b3a5bac6091552) (w 0x29140f74b8389c2 0x2e26039806a948b 0x9ca5c6c4dd0c11 0x227440f4b8f8512)) (q (w 0x1d8a44ec5550ec6 0x172c56c4b91912e 0x98c1db839e972b 0x223c4488896972f) (w 0x22463a1888f8ec6 0x1d123ffc7ff0839 0x1b843964897911a 0x224c4d286028dc3))))))))) (q (q (q (q (q (q (q (q (w 0x26964f386329127 0x20e440f49e78d9e 0x4cc20c889c903f 0x2e663c4889e913b) (w 0x1f8a5d0c76307ae 0xe2444f87e38fea 0x49c1d48ba38ec6 0x15840138564974f)) (q (w 0x2ece105861a975f 0x15825dac7e30719 0x18525dbcbaf0892 0x26d44ce4bb98b22) (w 0xe6c0128272936b 0x4cc0f74bbb8732 0x12a42528614977b 0x2f0629b84c8977f))) (q (q (w 0x18ca4e0c9c10ec5 0xa441cf4bc38c8a 0x1fee3fd841c978b 0x2ec25e3c5370e59) (w 0xa3c3344bb188fa 0x10725e5c39f1793 0xb5434b47fd8ffa 0x265e4cb871c8d2f)) (q (w 0x18cc31c82810ca9 0x224e4498762979b 0x16fa555caab0c11 0x2e643b14bcf837a) (w 0x2f4609983889733 0x21025cccb9907a5 0x10b44bd4841957e 0x2f4e21f8560957f)))) (q (q (q (w 0x2f56101805f040d 0x12fa5ebc08d03e1 0x2ad40f84bd9884e 0x3d45654ab5811a) (w 0x26763b5899c9597 0x274a5cbc143172d 0x1dbc50549d38ede 0x2ef620c8bbc9417)) (q (w 0x2c1a587c76f161d 0x29e44ec4b078bce 0x2a5e2088a9694f3 0x2c72524c4191491) (w 0x18344214b1d8bea 0x2dd62fb8b749087 0x266255ac5ff1569 0x31452b49998eda))) (q (q (w 0x1dee3bd800094af 0x23bec77d0001 0x1ddc00047758eea 0x63bc80008eef) (w 0x8fa3bcc7b1047d 0x1ed411f47b18f66 0x8fe3db823e8f67 0x1d8a20ec7f90839)) (q (w 0x226c3b147b5913e 0x1e7e41c879e8ec7 0x1eea3cac7f50f29 0x222c3ba47b79112) (w 0x1ec644587b08eeb 0x1dda20ec88b0839 0x21fc3d9477790fe 0x1eee43f87fa8f67))))) (q (q (q (q (w 0x1eba000c85f0001 0x20b441447af905a 0x1dee416877a8feb 0x1e3a3fcc82d0ff9) (w 0x1fcc3e0478f8fe6 0x1f163f987c48f83 0x2d8a3bec7f30ef9 0x17f45de47f38a6e)) (q (w 0x1ff62098ada8ff7 0x25fa414c5f7161d 0x1404421482d8ed6 0x210e2fe889c9073) (w 0x9ca42fcab90c65 0x8c224487f803a 0x222e01083a09113 0x1f7244dc4530fb9))) (q (q (w 0xb1244ec64b0c9a 0x3f43ae406580ca 0x404586489f800a 0x109c26a497f800e) (w 0x2b6e4e086d29573 0x452587c1a307c9 0x7740f080f106ee 0x8d430d43778406)) (q (w 0x2ef62f584fd16c7 0x2b6a5edc0610589 0xa241cc4adb8d12 0x2f7e28885ba97bb) (w 0x11142b44be18322 0x273c3d481ee97c7 0x22421884be97cb 0x2f9e29b87548113)))) (q (q (q (w 0x1baa5f4c11b0acd 0x1fe44244beb8de6 0x2fb63be884a9093 0x216a5f7cb190dd5) (w 0x2941034bf18ff2 0x267456b8b1697e7 0x16f256bc6f50c46 0x2345384bf58372)) (q (w 0x2ebc59e4a71885a 0x1eac5eb4b3d8aca 0x2fde0a782068f57 0x1f725fcc11b040d) (w 0x1b3a5fdc6950d26 0x1b745e34bfd9382 0xdc41234bc795fa 0x300638284c297ff))) (q (q (w 0x11bc601c1910b79 0x301e3828750980b 0x3026288846f0b6d 0x227a605c5110ac9) (w 0xde43ab489f8206 0x303e0118568981b 0x1e0a608c2291585 0x13844494c138132)) (q (w 0x30563be88009127 0x109260bc1410ac9 0x21722f7c5ef0be2 0x14ec3fb45f18efe) (w 0xcbc19682468fef 0x30663fb8b6690bb 0x194436a82830e3d 0x307634487429837)))))) (q (q (q (q (q (w 0x159a60fc1410acd 0x1a8457e4c21828e 0x123c25d4c238d36 0x3c3be4c258926) (w 0x309e25f84bb00a2 0x18c614c49f0911 0x1d4429b8b669857 0x30be07e8008985b)) (q (w 0x1a7c618c407048d 0x1eec41385d09867 0x16f42908a14904f 0x14423b4c358b6e) (w 0x36261bc4bf0976 0x5545f144a18942 0x1b5424b869697c7 0x159a34bc6450d9e))) (q (q (w 0x123c33b4c39884e 0x1dfc4254c3b892e 0x1d1c5018604987b 0x307637a8c1c9407) (w 0x16f261fc1b90405 0x2d9a620c1bd090e 0x2b2c0c545258a4a 0x311600f80089887)) (q (w 0x311e1f584030589 0x159a624c1af07c9 0xdac1ab4c4b888a 0xfac627c3e7189b) (w 0x314e0d583e698a3 0x4042914c55857e 0x11f45d88c578b7a 0xe6a5d8c4230baa)))) (q (q (q (w 0x1f1c30d4c5981fe 0x317634386e498b7 0x148c4bfc10312fd 0x318634986ce98bf) (w 0x318e62d85890c31 0x302a62ec64318b9 0x14443774c658236 0x16f2634c33918cf)) (q (w 0x12242de4c6b88de 0x148c003810118db 0x3c408b4c6f95fa 0x30ba078c18d031e) (w 0x17742124c71803e 0x5446254c738bc2 0x26a64d4860698eb 0x194a63bc43d0acd))) (q (q (w 0x1a843a846539092 0x1444237870c98f3 0xd62386c5bb0b7a 0x31ee1d0839f06d2) (w 0x159a63ec14f04da 0x2f6263fc43b0b2a 0x2f661048567010e 0x320628b812b0aad)) (q (w 0x320e2ca858b0849 0x180a642c1551895 0x1092643c5c30ada 0x34a2cfc5a70b3e) (w 0x128c4be4c898a82 0x1974069497d8a76 0x315c2db4c8b8842 0x3340b381f298af))))) (q (q (q (q (w 0xa2c1c9826e82cf 0x9be2b38641004a 0xe761d183390739 0x323638383b50e5d) (w 0x1cd23dfc77b0f7d 0x1d5a137c43b04de 0x1d52647c69f0806 0x118c0694c9187fe)) (q (w 0x1df44024c938842 0x12fc61b80930132 0x1baa64ac42d1902 0x188c64bc89915c2) (w 0x326e1a983a09933 0x9c43674c9d829a 0x298c41a88670e86 0xde438942719062))) (q (q (w 0x32861dc8734993f 0xf40c64ca38cb6 0x19a41218712994b 0x9c61388606994f) (w 0x1a94654c32d0dc9 0x32b609081ee9957 0x32be254849f0b6d 0x1cc2658c4a30849)) (q (w 0x1f406b4cb38776 0x32de3518752996b 0x32e605682270409 0x26da65dc53318ad) (w 0x11e462b4cbd8a66 0x109c3118632997f 0x108438284c89983 0x331605180089987)))) (q (q (q (w 0x1bac37883610e05 0x30066008424998f 0x1092664c423197d 0x181a603cb4d180e) (w 0x1cda665c4ed043a 0x20dc3694ccd8de6 0x334663985bc999f 0x334e37e833d0dd9)) (q (w 0x3356212869d16cd 0x1d6265ec53b1979 0x43c08247598fe6 0x19341278634821f) (w 0x1ba63748388849f 0x16a266bc13303e5 0x1f5c1a54cd988ce 0x336e41b86088faf))) (q (q (w 0x147c2dd4cdd8d9e 0x3386156867c99bf 0x10fc2b380fd17a5 0x265e4cb8608887f) (w 0x2d9a5e9c6f30ddd 0x1cd2671c4230d42 0xb02672c65b077e 0xb063aa8751094a)) (q (w 0x1aaa12cc64904b1 0x20dc36a4ce78846 0x307a41bc4ed1416 0x191436a4c1f9326) (w 0x33ae0a4820299d3 0x315a65fc5d5197d 0x33b64c285910baa 0x28e266ac5e519a9))))))) (q (q (q (q (q (q (w 0x1c1c3984cef8de6 0x33ce2a0842499e3 0x187430d85a10bc9 0x217e311885e99eb) (w 0xf5267bcbef1031 0x14cc57e4cf98f12 0x33f6081852299f7 0x1d4a67fc4ef1309)) (q (w 0x6dc1024d0185ca 0x1c4a682c09f1a07 0x34263978d078a7a 0x333e2768ccf1415) (w 0xe641cf814906b1 0x34362e58a029a17 0x343e2e5821d1405 0xd2a688c13f040d))) (q (q (w 0x1bac376851506fe 0x1de441d87d50c4a 0x19aa1a5cbfb0efe 0xd2a1bfc467052a) (w 0xfdc1fa86510c9e 0x1c8438e899d07f2 0x1bd43a38c1d0e86 0x298c41788950ebe)) (q (w 0xd2e419898d1062 0x159a1fbc5cb15e1 0xaec1f343f98882 0x15a426785be8c4b) (w 0x50446147d58a42 0x344e15e83ea9077 0x248c52f85831075 0x19445fd483b8c02)))) (q (q (q (w 0xafc1f5464f8c9e 0x297e37a89228ca3 0x34560cc819b0ef9 0x345e2f585e70849) (w 0x16fa68cc4950d31 0xdac1f54d1b8372 0x6bc1f34d1d87ce 0x348620283e69a3f)) (q (w 0x822691c2bd07cd 0x1d52692c1b3026e 0x14ec5d64d2786d6 0x16f408085b6975b) (w 0x2af60918abc9a53 0x2c02695c2290409 0x2aa425e4d2d902e 0x34c627c861a9a5f))) (q (q (w 0x38414d846b164d 0x1c5e38b8742964f 0xf8a699c4710cf5 0x20269ac3e701fe) (w 0x34de0ee81df05ce 0x122426784c708d9 0x16ec5a685df0b7e 0x133e02f8008898f)) (q (w 0x12269cc8950de1 0x23620c1c183052e 0x2a426a4d3b843a 0x2d342dd4d3d8882) (w 0x35060aa80089a7f 0x221c31a4d43829a 0x3226644872c9a8b 0x329e0698ca70991))))) (q (q (q (q (w 0xe2a41fc83f0dd5 0x1bcc1d186eb15f6 0x311257dc72d0e6a 0x14ec2dd4c4581f6) (w 0x35260dd80089a8f 0x294c17f4d4b837a 0x7f60fe83009a9b 0x2a226a7c49b0a15)) (q (w 0xdac2074a898296 0xfaa6a9c2e11aa3 0x3ec0044d55872a 0x16f429a8cb09aaf) (w 0xeec11e4cb18b7e 0x356e34887449ab3 0x2e7254fc14b153d 0x10f45a64d5d8a42))) (q (q (w 0x144437985690eaa 0x357e31186f10dda 0x16e26b0c2bb18a1 0x9a41cf4d638912) (w 0x359e1a283869acb 0x159a599cb3307a9 0x35a622084b70a66 0x1aba5fbc0b717ed)) (q (w 0x13442df4d6b8952 0x35be0a582029adb 0x90c14583590735 0x2c426b8cc7b04e6) (w 0x1baa6b9c255049a 0xc744554d758c46 0x35e654c85bc9aef 0xbf26bdc3450f71)))) (q (q (q (w 0x11742b34d7d94a6 0x1d3464f4d7f88ce 0x15940118b9a993f 0x12a43424b9b8ad2) (w 0x1aba6c0c47d0b7a 0x8463d46af85d2 0x15ac61c4d839ae2 0x361637a871e9873)) (q (w 0x19926c3c339165d 0x3f410446659afe 0x178c2de4d898366 0x363629a85229b17) (w 0x36465e78d8f8b7a 0x311c1f24d93890a 0xc003815c988f 0x363e6c785be9b2b))) (q (q (w 0xe7c1cc814f1aad 0x220e44187449b2f 0x34fa6ccc25312b5 0x2f9e21085db17ce) (w 0x104419d83f107a1 0x367635387569b37 0x367e15486230cf1 0x2a726d0ccff19e9)) (q (w 0xdac1ac4a9d8492 0x369622d844a9b47 0x2c426d3c1a10409 0x2292036c06d00de) (w 0x22ba037c08f013a 0x1be03788f90116 0x22ba6d4c42d097d 0x139436a4dab89c2)))))) (q (q (q (q (q (w 0x2a3e54789149b5b 0x33763b784e119b9 0x246a6d7c09d15a1 0x34bc3044d999b32) (w 0x36c63b784e11a5f 0x22b26d9c1330aa5 0x36d649d88f7042e 0x36de23e85d50b79)) (q (w 0x238a6dcc1a30405 0x24a649488f9032e 0x1cba6ddc5cb0c09 0x138425e4dbd8522) (w 0x370627089369b7f 0x1dbc5c14dc38d9e 0x1abe35783e69707 0x23da5bdcb7b0f69))) (q (q (w 0x268a6e2c937013a 0x260c25f863705f6 0x28d26e3c42d154e 0x1dec3e14dc98836) (w 0x2d41034dcb855e 0x6cc53d4dcd827a 0xc4c36082749b9f 0x374e50788769ba3)) (q (w 0xf826eac35707c9 0x37660dc8dd786ae 0xf9a6edc2bb0011 0x15043884ddd836a) (w 0x37863ab8ddf8ea6 0x1c7a6f1c1bb07d5 0x220c38f4b1f963e 0x51c49c48838ebe)))) (q (q (q (w 0x92421683390742 0x188c31a86330dda 0xbb435e8a35127e 0x379e15982469bcb) (w 0x22044c188951bc9 0x37963af86450e3e 0x37966f286c11279 0x2b0c1dd89430746)) (q (w 0x1b045614de993b2 0x139421689e69bd7 0x8c4ed88ad1272 0x1a1c3538623014e) (w 0x17c3a9893f0012 0x34041898dc90d7a 0x1bcc6f5893d0c8a 0xf9c1c782471bd2))) (q (q (w 0x250c3af83e31a6a 0xecc1db8de70776 0x23dc4938ac313b2 0x1adc4a049e7949e) (w 0x249c20189e71a03 0xedc1238ac3149e 0x25024f3c9d90766 0xe8c37a86b71bca)) (q (w 0x276456183bb1286 0xe824f3c9e7128a 0x220a6e4c2670286 0x3404441c6890c8a) (w 0x1af449f4de58dea 0x22341fb893a9bd3 0x1bb41018895045a 0x1d7c1d0833907b6))))) (q (q (q (q (w 0xfde37a813f07da 0x104c493840111c2 0x220c4a086b71216 0xfb449e86f50c46) (w 0x249a6f5c2471286 0x9cc2098021150a 0x220c4a086b71216 0xedc09f8deb0dea)) (q (w 0xfb449e89e70746 0x2a3a6f5c94306e2 0x24f41d18deb1bca 0x2a126f2c94307da) (w 0x37b605a8deb827a 0x82c0c085cb04e1 0x29f427286891276 0x244568941146e))) (q (q (w 0x2bc0558a910d6e 0x10044708ded1ba2 0x104416d82e1124e 0xefc5478915048e) (w 0x1d7c1b88de50776 0xf9a138c9e70ec2 0x10444938a378372 0x6c41044dd1922a)) (q (w 0x37ac0044de5826e 0x374415d830f1bca 0x249c547827113ce 0x279a6e8c9150822) (w 0x2bc5a54deb8372 0x37b63228d009697 0x1bb444a88810e3e 0x1d7c19c86f50c46)))) (q (q (q (w 0xeec4a1893d0746 0x104c48583a11ba2 0x4fc1388aef124e 0x279c0d98dd113ce) (w 0x37c609f83a09bdf 0x24ec2e584e30c0d 0x8ac11688e1115a 0x28b4101820b044a)) (q (w 0x1bb443b8a0f0412 0x1d843af86f50c46 0x8945254df3827e 0x2d2c4a082071106) (w 0x249c209890b0d6e 0x250c1d18df31bd6 0x1bd44f3813f0776 0x250c6f78df10672))) (q (q (w 0x24f44f38dd10776 0x81c0808b4a9107 0x2ec1394def8406 0x99c4854df18042) (w 0x249c00484131be7 0x349410481b9036e 0x15c449c4df5827e 0x1484687cd0f1bef)) (q (w 0x238449d810507ea 0x894116817b124e 0x6cc6e788ad07c2 0x9cc1858b4b0156) (w 0x4fc1c78df50042 0x1d843af86f51ba2 0x220c145827113ce 0x249c6f38dd882f7)))))))) (q (q (q (q (q (q (q (w 0x245413a8411000a 0x250c1dd83bd151e 0x9c4441828b02f6 0xdc4427417b93ce) (w 0x24541e1841106d2 0xfac16d83e484e3 0x91c4858413124e 0x9c41d9838f04d2)) (q (w 0x104453c42718516 0x9d6547891504d6 0x242c5498413124d 0x249a1dec26904da) (w 0x245413584111526 0x16fa135c3bd151e 0x11bc1f583bd8206 0x181c4178aa7097a))) (q (q (w 0x2a441858b4b09c6 0x24ec10485cb010e 0x5d449388e1115a 0x82c112822b045a) (w 0x2a3c48a82750822 0x5ec13587610ebe 0xeec138427593ce 0x5ec4f3826b04ea)) (q (w 0x104c1a9892684d7 0x2ec516890b0742 0x249a138c9371522 0x110c015427593aa) (w 0x8240d981b70012 0x242a138c93704e2 0x110e20983c38d82 0x213e10481b9124e)))) (q (q (q (w 0xfac1f282b315d1 0x148a441cb4b0206 0x2a3c05f897f190a 0x16fc2de85351106) (w 0x2f64291488393ce 0x16fc2de80070a6a 0x11bc22189271106 0x213c04381f9097a)) (q (w 0x138c303882f154e 0x24ec2e582710962 0x6040be88e1115a 0x894115822d02ea) (w 0x279c3b0875f0416 0x9ac0bd866d0e72 0x249c4f38c3f04e3 0xe8407f8cea8887))) (q (q (w 0x24544858b4b109f 0x9c422184110826 0x2a3a135c9e704d6 0x4fc09b84439696) (w 0x2a3a09bc9e704d6 0x4dc103813f0d82 0x4de4f3817b04e2 0x104c4938deb0411)) (q (w 0xfaa0bdc9e71216 0x9ae1c780211526 0x60449d85671a1d 0x2944568203045a) (w 0xfb43b0875f0046 0x6e41f3840111c2 0x5ec1dd89430dea 0x4dc49f82b913ce))))) (q (q (q (q (w 0x2a3c1db83b3048e 0x9c64858413124e 0x18c342862107ed 0xba447082710012) (w 0xd4c0dc83e70802 0xae40bd826b0742 0xedc49382471286 0x2a3c20983b30776)) (q (w 0x4dc49f89e71216 0x9ae1168dce82f7 0x9c649e842d1271 0x4dc49f86bd02f5) (w 0xfde0d98b4a82f7 0x5ec09f86bd151d 0x4de4f38137127e 0x323a0bdc37107c5))) (q (q (w 0x91c201869f1bbe 0xecc1dd83b7124e 0x1af44858a8f0826 0x2fca310c137128a) (w 0x100c56f46858456 0x37941878a8e8d3f 0x2dfc388488386a6 0x91c4f782df13ab)) (q (w 0x220c1ab83bb076e 0x25144f383e707ca 0x1adc3554883826e 0x1d543a982c50952) (w 0x6e444149ef93de 0x6d44f7488393ce 0xda41ba83e507c6 0x4dc4a289e71106)))) (q (q (q (w 0x2d418948838c42 0x131a53cca9307ba 0x2bc53e81030302 0x18841f5831306ae) (w 0x2a3c53c82970532 0x91c148828b076e 0xdc409b89450806 0x22574c9e71106)) (q (w 0xaec6f28209027a 0x2a3c53c8ae9061e 0x91c14883b70516 0x279c44183710806) (w 0x31ea441c137128a 0x4fc0fc81b31bea 0x249c208891513ce 0x3fc1d04a799106))) (q (q (w 0x373410380090622 0x104c4858a7917aa 0x249c2088915027e 0x131a53cc9e71106) (w 0x2d2c18883a10206 0x8240c0817d015e 0x1adc3338a790406 0xeec1db813f0d82)) (q (w 0x104420989151216 0x25143108883124e 0x82209bc9e7026e 0x1ae4314417d816a) (w 0xda40bd44c78c82 0xa44145831282f7 0x199e4ea870e8c43 0x1c3e27184ed1299)))))) (q (q (q (q (q (w 0x81a441ca931259 0x2f8c5cd49d5845a 0x8f42c883c493cf 0x282c6d5860894f3) (w 0x2fa574c7610ebe 0x37c25bfcb9b04d2 0x160c45f4b3f967e 0x14845cd4be391de)) (q (w 0x1d7c2718aaa9a1f 0x1b046874aab8ec2 0x240a989df0176 0x343e51f89df015e) (w 0x26626d5c10306b1 0x343c13a4dd189da 0x99c1b483a09a1f 0x376609b8275078a))) (q (q (w 0x2d418986bd058d 0x904148828b04ea 0x87c6e842c78006 0xac2ca81829ba3) (w 0x99c63d41838ace 0x343c00282751bbf 0x104448a4d0f82a6 0x35ba6f5c9270823)) (q (w 0x343c6f54df1833e 0x8140a88a929beb 0x35ba6fccdf5040e 0x2d2c6fc4d6f8362) (w 0xf826fccdf51ade 0x18841e0836906e2 0x54c0fb80090576 0x37e46fa813702a2)))) (q (q (q (w 0x37d45a58a851696 0x46608c856487c3 0x52c10480ab1159 0x37ee6fa83e10362) (w 0x2a220bec15102f9 0x242908dfd95da 0xaf415d81b902fa 0x380613383a09bff)) (q (w 0x5f2701cdff1be9 0x279411e4e058372 0x14841f385bb03aa 0x37e41f081b10296) (w 0x4dc6fd80c31c06 0xe3c5be43e19bea 0x37e61f08a8f1bea 0x1ae42de8c2b16cd))) (q (q (w 0x90420785d70d7e 0x18ec0694c2b878a 0x164412385670806 0xf6c1b48c2b0772) (w 0x18ee54781370742 0x34c269845d1111 0x164412385670806 0x2a3c1d083690772)) (q (w 0x30ae24f84cc9113 0x175c2de8b67110a 0x22241e28241081e 0xf6c1b48c110c76) (w 0x18ee54781370742 0x222604f80a50011 0x24ec51684e31a5d 0x21c3b0875f115a))))) (q (q (q (q (w 0x34be6e986ee9823 0x8c2b3856b1821 0x16f423780630012 0x146c31d823d03aa) (w 0x82444482030416 0x54c64d83a107b6 0xf845478df5026e 0x240318bce8c77)) (q (w 0x82431d85690046 0xe846fa8c9b07b6 0x18ee1f08a8f02a6 0x37e431d81f907cd) (w 0x2a3c0a98c3f1bea 0x277a608cdf507c2 0x37d46088dd38372 0x22608c3e1151e))) (q (q (w 0xe826fcc0610046 0x6d41ef80091726 0x54c2b48df913be 0x2cfc1138b7e9727) (w 0x326c08c82090516 0x1c0d88d6f06a6 0x4660a98b93000a 0xf845478c110a42)) (q (w 0x78a59fc1371bea 0x29e42ca82dd18e6 0x2dfe09b83c5048e 0x250c30286f51a5d) (w 0x1d843af893b128a 0x2040f185c10bc6 0x82c11485ad083e 0x36dc26640818ad6)))) (q (q (q (w 0xb14040823d1727 0x4545bf82410772 0xe8431d833906d2 0x242b380210a66) (w 0x82403088891bf2 0x46428881530406 0x37d41f08a8f1822 0x37d40dc8b3f026e)) (q (w 0x46601182088103 0x355c1b4c0bf0411 0x4660a8811887c3 0x22f231dcb091ba9) (w 0x1841f34b3f8dea 0xfaa5bfc1b5040a 0x31141f24c1186ae 0x10b448b4c45840a))) (q (q (w 0x3756311891c9a5f 0x1b525bfcb7f1889 0x2a9c43584bf08a2 0xc406687910f26) (w 0xc627287610ebe 0xf8a3c8c4a90d55 0x3f4575486b87fe 0xaf46fac203188b)) (q (w 0x6c41024df987d6 0x2a3c5a582049bf7 0x37ee6fd8e038372 0x380c0d880071bf1) (w 0x37e65478dfb0176 0x80a6fac0071be9 0x380c0d88df901f6 0x37ee34489009bf3))))))) (q (q (q (q (q (q (w 0x1e463a987910ea9 0x333e2c1821f199d 0x2ebe2b28baf02ad 0x380e05380a10011) (w 0xc4a6fccdf913b1 0xc9c1308e07814e 0x13f4281842484c3 0x382e5a687569c13)) (q (w 0x1cbc39884671791 0x383e5e487349c1b 0x3834389853d0842 0xd8c249889a9c23) (w 0x1d0c36782d30506 0xb4e3b386d10e8a 0x124e24381ad0b79 0xce22b800d0065))) (q (q (w 0x1b423a1c4e10c0d 0xcbc123489b8c8a 0x385601f81869c27 0x385e2a88a550975) (w 0x2d2268fc4051a3d 0x1d4a5a4c69b181a 0x1852606c70707fe 0x2b1c47f4e198f8e)) (q (w 0x387628284249c37 0x18ca70fc1af0b75 0x20fc31948419082 0x1d9c3448bfc907f) (w 0xa64233866a97fb 0xaa433c466b8e56 0x38863e783008e57 0x24ea711c5c10ead)))) (q (q (q (w 0x26c43b14a07940e 0x4dc0c449b18c46 0x53c133802a9c4b 0x15dc4664e27816a) (w 0x15cc4b04e298ae2 0x232a46ace2911aa 0x340a714c9530b06 0x213a715c0091696)) (q (w 0x53c715484f8292 0x213e4278b4b040e 0xe4c10383f70405 0x118c67943f7909e) (w 0x213e30e87d90c32 0x33ce0a98def0ac9 0x213e398884f0e69 0x15dc2b989431276))) (q (q (w 0x231c1fb8cf31272 0xfde208856b149e 0xd62679c36f1b55 0x37be1b78dab878e) (w 0x37bc07f83110411 0x37be527839b073e 0x36ae52781491b55 0x185470c84631791)) (q (w 0x15042eb87129c57 0x1adc3344e2d8e62 0x38b430a4e2f88c6 0x36ac1cc82691c5e) (w 0x36ae39887351bde 0x260c31b842d1469 0x38ac2e08747111a 0xfd41248269127a))))) (q (q (q (q (w 0xdbc38489450732 0x104c3af8dab0e0e 0x293c11488e11272 0x1cd432187310de6) (w 0x90c12f8d0a8e13 0x1c2652783c70e12 0x139436a86231349 0x24fc51a8315085a)) (q (w 0xad435e89410626 0x5240a780090d6e 0xee41da8247115a 0x3fc63d42b58c86) (w 0x24e415a83a10412 0x1af457542b5927a 0x7e41d087478206 0x2bc5a580bb03f6))) (q (q (w 0x104c3af83c7056a 0x1b043848a4f045e 0x1084211850c8177 0x32240698615056b) (w 0x315c24d8c6e934b 0x27d430a4d0b8c22 0x1ce43828d0b1b57 0x1af436186b7134a)) (q (w 0x293c49d872d045e 0x2aea05dc93b0176 0xe4c55dc2670622 0x250c49d87090176) (w 0x15ac49c85770ae6 0x231c52783f70822 0x10441e38a4f1a1e 0x235471489568177)))) (q (q (q (w 0x1c261b7839887ef 0x23561cd80ff159d 0x22685c8610d9d 0x11fc2dc4d0f829a) (w 0x11745db4def8baa 0xc441cf4e298ac2 0xe6407d83589c57 0x135c30a4e2d873e)) (q (w 0xf1c05d82749c5f 0x81c07a8a088177 0x307c49c4a099c4a 0x117c39a89430ae2) (w 0x99c022841f08d6 0x4fc2b5839f04be 0x1cc46fb89429c63 0x2b2c29c8545182e))) (q (q (w 0x8ac1128e310316 0x282409f839b0ad6 0x4fc1cf839b04ce 0x4dc2b58deb1276) (w 0x282605d83c704ea 0x2d2a6fbc4650089 0x2754712820301e6 0x9d41168deb027e)) (q (w 0x2ec1e3856b1412 0x2c8450840bb949e 0x2a4c4ef49d5883e 0x37ae0a582089413) (w 0xfaa656c20d1959 0x5241a982090616 0x38c62168b1c9c4b 0xf941f382bb1aad)))))) (q (q (q (w 0x38d62e085ba9c67 0x27e2329c4290ca5 0x133430e49f98bb2 0x38e604e89169c6f) (w 0x340a385c70b0849 0x150464f4e3b8162 0x2a4654889d8993f 0x32aa019c27f0065)) (q (w 0x1d9c5d2427f89fe 0x2bc63b28af0974b 0x36ca3a4c7670e91 0x4f43424cab8bfa) (w 0x36ce0aa8e008d0b 0x321a5ebc5ff17ad 0x17f464045f58bea 0x321e2fe8cd69903))) (q (w 0x1d0a66bc5f719b9 0x1463e47438ede 0x279e00f89e698fb 0x194a66ec1b31be9) (w 0x653885a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(24,2292107901804066561900119276527630),(25,1188999232510689289),(32,954875282531164297),(50,1053937981860438171),(54,15717511525130361974661126),(55,927828394320977935),(64,118209916428351),(68,100949106390483070995275783),(93,5973205051),(98,95),(105,1135044010866049236),(120,534854176828936409132123234440),(135,64383048328715367900954771),(140,968383331963191431),(155,12416393279),(179,3189376806225323373304488776745499767196491790),(182,1630361895893024810),(185,123709286916303),(189,102816753819818),(190,968370137823658119),(191,123709890961623),(193,5050852365374812762992500056113287),(232,121508115734677),(235,121508719665298),(254,2596428235151315378489095767769102),(255,5866758253904959512715),(287,222104838832168),(295,13208413748962376736809),(300,727942899128487870845396770822),(304,788223404620783751),(309,123705729687699),(311,616564265785070719723181252782),(312,126458199138375),(314,12483674175),(315,1035929630799093894),(319,1085495067303846033),(346,1080981022584717456),(352,9335151511563212128465),(355,6863022054270420705343),(361,63145794036037720617211347521329856569),(387,134704738697353),(408,833263249520951440),(410,131953275027600),(411,136903694680169),(421,874023451131962454419536601117),(436,510083890325488161882828259462),(443,544757696257681158551681302668),(447,1117024664621359281),(462,824250001340702771),(478,111062688153747),(481,1892398),(496,510085402036187522577743298694),(507,1117015867252736089),(508,972895730904776839),(520,12214329403),(522,86441664356061815668711446),(526,216059672625224),(543,1040450275608486035),(545,819742553154904127),(547,977398780709625990),(585,129207381500043),(592,62871706699349633019265160),(603,968389382498336903),(609,9335151511563212128460),(611,127558852591782),(612,9187577558973267247304),(614,123709622509772),(615,85221950218374),(647,1080987070167130256),(658,1139547061006073941),(719,136903761952921),(754,139103322218696),(759,139103053611165),(760,200664362090536),(762,106390195055573522593783888),(764,15704318051),(773,15705358435),(777,69519986937908557633470598),(784,833262149740863630),(786,846779546028163211),(797,6936818046562150334610),(807,37783396483989687744757812),(808,1058448728715903115),(809,297137346941367964621597106216),(818,9150666052579047956630),(819,1117027413601517748),(821,131957033476281),(834,87421443252359),(843,500916914270872383370433655427307198349384),(847,9334894774494990540970),(855,76171182140342293014855834),(880,9187577559523492823249),(884,93696067932079866765565974),(900,1103483076057931942),(901,1139545409590984885),(902,111838994896594226715123810),(903,1080977166776803345),(907,940873120095347690419899826265),(917,13355929156955920621615),(929,106389641527148872808914976),(931,7600864798919237984394),(932,14020088508102268911676),(940,76473708738656327737770163),(942,8486326530506415587462),(945,233105055793214),(952,213856219643910),(953,100615985488010),(954,216055242899462),(955,218254266155014),(956,213308745809960),(957,222652312666118),(958,224851335921670),(959,224853617901608),(960,69519986919886462005698694),(961,3099395317538511470598),(962,17833685210871661313736710),(963,129662016957052695708565536),(964,3547451),(965,8302007728900605739158),(967,3350797),(968,9335151511563211866284),(969,3514641),(970,3547409),(972,1418692713406611498),(975,3514653),(976,3383583),(980,3514655),(981,316941062728683098577054154769),(983,3318049),(984,216057524879400),(985,218256548134952),(986,237503102304318),(987,3186983),(988,229255959691314),(989,218258695880776),(991,162179173138438),(992,3350823),(994,3350827),(995,132506252378321),(998,166584602312766),(999,2744623),(1000,720663361889640587),(1002,7933032281490435760271),(1003,14757656497436332810258),(1004,123709555318944),(1006,3099395317540793450536),(1008,10588710352276196474902),(1009,3547447),(1011,123709823721632),(1012,15101305032),(1015,13208332681418425950255),(1017,136355885244595),(1018,3318109),(1019,139104060383445),(1020,222656742391880),(1021,10551929453568162258970),(1022,94905289007684416478355482),(1023,224306009833544),(1027,3023183),(1030,3481935),(1031,3514703),(1035,3383639),(1037,3449175),(1039,3514711),(1043,4575211411229903487004),(1044,34155733486843123370377230),(1046,111227595520068409375907920),(1051,2596428235151942711924780267995153),(1052,1139543211977154769),(1053,74960116147105199498666038),(1054,134154915610744),(1055,4280113056093288677446),(1056,1508763056686776390),(1057,4722762847470307696671),(1060,198467486580808),(1062,120960843423946),(1063,1121520016770400416),(1065,113643749955257344492765209),(1070,132503232192657),(1071,1544793503040331846),(1073,3121521),(1075,3481969),(1076,3481963),(1077,1139513522210095274),(1079,119311374639250),(1080,3039535),(1081,3039595),(1087,1035923583082487945),(1089,8264857502583775559738),(1090,68010194893611054520688790),(1091,3449191),(1092,87420973490319),(1093,824256598411174023),(1095,209465555796030),(1096,38690238436163497690366014),(1097,316946805790553202896428195902),(1098,3383667),(1099,15200693646216236204092),(1100,230906032537662),(1101,111225898316026438285582384),(1102,36573880323514957748928556),(1103,1035943925054292115),(1130,9039742366815723151510),(1156,6715398548333900587023),(1158,8264925050529462878257),(1172,7600896314770914394139),(1212,95667176218673),(1213,12322934001327489499206),(1214,14832836817),(1215,1053958323832209555),(1216,91276186993368266130579473),(1217,3383655),(1218,136904298930380),(1219,9150621011627119288416),(1220,9150621011629736509529),(1221,9150666047626010296409),(1222,3449209),(1223,1013428127350177942),(1224,9150593986187708997784),(1225,119311441690777),(1226,1121530462131003561),(1227,2596448045819607004784198213566496),(1228,2454451367624149564049094705676313),(1229,2596448045819348736853068325781536),(1230,13872496542763753201752),(1231,86745150360733359738060832),(1232,106691171848117653227094030),(1233,227057741840446),(1234,623997044287584783418974126224),(1235,38690090862203211029659704),(1236,38689205319407381120532512),(1237,38689205319405182097276960),(1238,8855148803293056737310),(1239,3481959),(1240,38689574294822350798438438),(1241,1013430876397363357),(1242,316949224343254281396377288766),(1243,129207381934287),(1244,111610229284998),(1245,119311240405195),(1246,6789194545579405934697),(1247,1013397337668722827),(1248,202868486029374),(1249,38689795660254835611516976),(1250,116562259992721),(1251,3547423),(1252,3023121),(1253,91277699689437103546294314),(1254,103366643761179),(1255,235304079048766),(1256,232747236229651964539936358414),(1257,106389641527148872540037137),(1258,1085491218744606873),(1259,10603716663),(1260,12215107647),(1261,968386083359498375),(1262,91277847263391892245962766),(1263,968374535870169230),(1264,14020088512500382261301),(1265,118211527385238),(1266,8302003222548709589142),(1267,7933045820878834753671),(1268,14094540954),(1269,1040450275608158358),(1270,91579599102934788543299598),(1271,9335151508261589835914),(1272,1103503417425625244),(1273,88521223381088),(1274,14832074848),(1275,747680009636225049),(1276,123705796829338),(1277,3542193743102168596508),(1278,1121523864993988761),(1279,1013424278857842841),(1280,103914385932346),(1281,2596457949339663019897467078934560),(1282,968361891486449817),(1283,16913268865),(1284,7932942225441410891910),(1285,106389641527148872540094481),(1286,55314591967526261657600136),(1287,3514721),(1288,1085491219751575712),(1289,3449143),(1290,86322065850502),(1291,10537361542),(1292,3416379),(1293,8264992611671437213754),(1294,111225898279994892151955529),(1295,123709890896079),(1296,1139534415280070816),(1297,118211661086854),(1298,1139534414675706009),(1299,13624238158),(1300,139102114128026),(1301,3481903),(1302,87420973473870),(1303,11437814525719537303574),(1304,139103993176218),(1305,1695790),(1306,639022),(1307,103366643761311),(1308,139104597319868),(1309,1121530462063894697),(1310,136905573990569),(1311,10671579270),(1312,3383607),(1313,2810143),(1314,1906764406486890646808698917437462),(1315,3088727),(1316,232749654376493142173167042574),(1317,85770296074299),(1318,8154384215269987958920),(1319,10603716667),(1320,38689094494803559316766734),(1321,3547439),(1322,2810191),(1323,64685131804301781553561614),(1324,1040432131183337622),(1325,139103053709512),(1326,11437260581316103290902),(1327,1116992771535577142),(1328,2892119),(1329,3416445),(1330,1121530462063755417),(1331,1396148323769171990),(1332,172077059768360),(1333,932341340804694166),(1334,86441406115155582617075737),(1335,842260551895761030),(1336,17115717210137279086189609387886297105),(1337,213310893555784),(1338,120960171851915),(1339,788217906391629963),(1340,4401815254128765937251153475731600),(1341,720663361889706131),(1342,842261101920067731),(1343,103366643761291),(1344,103366643785867),(1345,828762948898046099),(1346,102815008735374),(1347,118761685434515),(1348,118208171499662),(1349,788217356300238987),(1350,842269348257251467),(1351,12215238719),(1352,100065155334207),(1353,102815008776326),(1354,38690238458673798842925112),(1355,18136064257745605194104854),(1356,113813077770374),(1357,11584834534455804092442),(1358,100615380688935),(1359,118208238706835),(1360,100616052662419),(1361,87421577412742),(1362,139103322128538),(1363,3383631),(1364,2892111),(1365,240186966904296145429062623246),(1366,16644055165),(1367,9335174030110500782264),(1368,16644055153),(1369,2744607),(1370,198094285153421644000561152017),(1371,16644833409),(1372,936862535503691847),(1373,824254950284714134),(1374,1906764406486890646808698917429262),(1375,100949475365906288218857546),(1376,120960373612683),(1377,11678236735),(1378,13208413754460270542886),(1379,1053929181136314398),(1380,1053965465020031072),(1381,116560246309013),(1382,7563885732483294199948),(1383,134702658117778),(1384,38689094494794762149871630),(1385,842274297670189203),(1386,842274297670213779),(1387,37783396483988588098945098),(1388,38689205319407381657403424),(1389,316950433158366405036788400176),(1390,13557252179),(1391,846779546498138282),(1392,3449203),(1393,6494024117452704669832),(1394,716158662750707862),(1395,968361341596418201),(1396,871572052649789120249944596512),(1397,1053957775351300234),(1398,70729908868184121032171658),(1399,846779546565034131),(1400,1711436585998450748),(1401,1121520016703504534),(1402,113810124980367),(1403,1139544860908822701),(1404,118211661627592),(1405,5050894460773104542368099266248726),(1406,1053963273178300620),(1407,65289669010057027776749704),(1408,15200693644016407478328),(1409,118208171532426),(1410,968387732962533527),(1411,8855450584058294812829),(1412,102816753819802),(1413,916185040805901156987932467227),(1414,8633918497494601515146),(1415,846779546229530781),(1416,1918659564040838266886),(1417,32340684347767820887670790),(1418,40805194249438530522906642),(1419,13356005721448725102666),(1420,3416435),(1421,8634044613675988443274),(1422,316941969755201819257287737366),(1423,38690090862208709258838066),(1424,123709622419609),(1425,91277847263391892178780174),(1426,1612380482732572742),(1427,70427603630808318149271692),(1428,1116994424494465176),(1429,16912425077),(1430,1630414672786972770),(1431,1666400589724663858),(1432,1139514622124392616),(1433,11179006164834193850394),(1434,9298167940976341516444),(1435,11437260581316170539030),(1436,102261762416683),(1437,120960373448863),(1438,972895731106144394),(1439,1134986279055695888),(1440,932333094467453063),(1441,111225898279992692725637137),(1442,129758144315562),(1443,111225898279992692725645329),(1444,1139543212648267957),(1445,96217938935951),(1446,16980353224),(1447,139102315430088),(1448,127557845360757),(1449,118211057508499),(1450,136355885293748),(1451,7969930299079226622057),(1452,70729060349490174121623690),(1453,120960373448851),(1454,115462613713035),(1455,87971601817742),(1456,139104060407989),(1457,1013430876397346961),(1458,136355885252797),(1459,1139547061006074068),(1460,9335169514965128814795),(1461,3416427),(1462,2974007),(1463,134704537428114),(1464,134702389682322),(1465,716156463526002822),(1466,316941969755170293510409076768),(1467,4280131072690821414986),(1468,129755929460842),(1469,38689094494810157191938090),(1470,102816283967647),(1471,6936818032816711483543),(1472,129206710821018),(1473,13577312604388730871887),(1474,1925198),(1475,932336942758183047),(1476,61057026490673648194666635),(1477,136343267500057),(1478,871548476862227118711013711904),(1479,1035925232752582790),(1480,228707009282110),(1481,1058469622054576282),(1482,316950432568012044583183843357),(1483,100616656593031),(1484,38689094494810157191938074),(1485,8486470663288824971407),(1486,8486470663288824971398),(1487,1013428127551529110),(1488,38689094494809606832078874),(1489,38689094494807957900247062),(1490,13577366650333239574576),(1491,316949223531480426020239458329),(1492,1135011022027169948),(1493,121510599164104),(1494,123709890961608),(1495,65289927304997658451706002),(1496,129207717511373),(1497,123709823778849),(1498,15975159621249294188566),(1499,8486475169637500305608),(1500,1121520017039089872),(1501,8486331036855090659496),(1502,123708816728209),(1503,130307229155533),(1504,75264487744112722557165768),(1505,13208413754460270772294),(1506,824256049930616982),(1507,5050916749138479476598237398941900),(1508,1080992019110232231),(1509,72544146395553976940945558),(1510,891425031574052344718489616454),(1511,115462278439051),(1512,93694961032856553415655455),(1513,203426093482034),(1514,87971601760395),(1515,86441110967250403264249873),(1516,6774859662702258768415708425093199),(1517,1053937981860438159),(1518,828762948696940713),(1519,14765211731),(1520,14764630043),(1521,9150287705671201398812),(1522,38689094494794762149904406),(1523,139102516641946),(1524,118761685827607),(1525,203426093613138),(1526,198463056855046),(1527,229255959822418),(1528,200666509836360),(1529,720663361621205127),(1530,120959836577951),(1531,932345738918355079),(1532,87971601694743),(1533,37783101318056363772248104),(1534,37783101309060161110409278),(1535,103916265373864),(1536,76473745650166570851860680),(1537,14765604891),(1538,14764564507),(1539,1139547610761756872),(1540,14764630091),(1541,118761685434451),(1542,1139547610761617589),(1543,968389378673074311),(1544,6899902037667010003090),(1545,207997805689110650529914150922),(1546,179771359182854),(1547,972895731106177177),(1548,1139547061006074073),(1549,931042135440921994812029796393),(1550,114852675792889122701271132),(1551,968386083359547545),(1552,972895730301067417),(1553,9335137999114122969294),(1554,12322848430735546228806),(1555,1012735900909727103666564030482),(1556,1067481768373346442),(1557,1067476821309317323),(1558,1139547061006074067),(1559,116008611299462),(1560,1139514621117661341),(1561,9335119983614021140637),(1562,990910129078771846),(1563,827043686533885356516693344326),(1564,118207567044679),(1565,1630361895557636173),(1566,198465338834984),(1567,102815075917974),(1568,129207381745803),(1569,534854176828931903333271257224),(1570,8634004052691838460042),(1571,76473192009122789901680778),(1572,103366643826845),(1573,1040450275608019079),(1574,103916064104594),(1575,6899902037117254189202),(1576,842273197286178962),(1577,846779545692643467),(1578,1058449279075721355),(1579,120960642089162),(1580,828762947153215635),(1581,1085491220020101280),(1582,1085481871217631337),(1583,8634040113378721489070),(1584,111225898334040836526440525),(1585,1085491220020125856),(1586,118761684885527),(1587,203423812059186),(1588,203423812575348),(1589,14765211723),(1590,8634067131677480796298),(1591,8634067136076064604364),(1592,116008611340426),(1593,14832697501),(1594,1040450275608092807),(1595,972895730502123655),(1596,1139544862318362829),(1597,837770147146154130),(1598,1040433780786192519),(1599,1121523315238314134),(1600,1540278906014392339),(1601,136903762043084),(1602,1040450275608289415),(1603,86441406115168227067944974),(1604,1135044010866090200),(1605,1135044011470029001),(1606,1139547610493149365),(1607,1139539913106481325),(1608,1139544860908806325),(1609,1135044009792250057),(1610,56831271407087194861294788199521550367),(1611,4722888954308798857278),(1612,38689906354235025492951102),(1613,842273746773524627),(1614,968376736504135827),(1615,16443482301),(1616,1121523865061089449),(1617,1121523315305275561),(1618,65288783422205408773849233),(1619,76171514195260714266558664),(1620,8892393620597372199057),(1621,12617969311018801094687),(1622,708130114515642441191771029529),(1623,15906521293),(1624,114912522731674),(1625,1121530462130856089),(1626,53199119357155448965939336),(1627,1139544862318100653),(1628,932332544577454225),(1629,990911229396148426),(1630,129207180632271),(1631,1013427578131308749),(1632,1612398075187101799),(1633,9335174029561080512725),(1634,932325396946477190),(1635,112443752373287389384835154),(1636,120960642048205),(1637,871548477452536443168008413201),(1638,1121523865061097589),(1639,2596448044913060214025813324144657),(1640,111064097464474),(1641,1666400588180938805),(1642,9335169523212338495688),(1643,34156139369260888915304480),(1644,9150634522432981614804),(1645,111528129662833257819537440),(1646,1053955573241077907),(1647,120960574505107),(1648,13355924648406880313355),(1649,1139547061341618381),(1650,1121523315305160857),(1651,1080994218402029740),(1652,111225898316026437949849648),(1653,824246703410593939),(1654,1121520016837738698),(1655,139103321948277),(1656,1139547609419415733),(1657,134704335896755),(1658,1139547610023592096),(1659,188574029594706),(1660,15975159623998677270554),(1661,8634067137725399154892),(1662,117661972979891),(1663,1121520016837714127),(1664,1433712),(1665,87971601694859),(1666,87971601719435),(1667,138554908549300),(1668,9298280537014742220980),(1669,15200693639618629533776),(1670,2596457949339663019895266176401437),(1671,968374535333167238),(1672,824246703410585742),(1673,1058448728716075162),(1674,1842004685268148230),(1675,123709890822301),(1676,13429788193594314203180),(1677,115462278439071),(1678,102816485294234),(1679,139100771664029),(1680,1139513521471725722),(1681,1058449279075868826),(1682,87421443268750),(1683,1139544860908757171),(1684,14765605011),(1685,1013397337870123150),(1686,12655042961844489355320),(1687,7600878270131204579382),(1688,1013430876330262673),(1689,13355929156954645700650),(1690,103366643761299),(1691,544755278406032920444406988938),(1692,227055728476210),(1693,5829873742162616893457),(1694,7933036814230610911367),(1695,139102315413658),(1696,968374535333232778),(1697,118209782145162),(1698,1896072624640639014),(1699,119311307522202),(1700,102814740201606),(1701,12550627462),(1702,15975159617400802197518),(1703,8265082710607321956496),(1704,1135011021960085660),(1705,1135011021960126620),(1706,6899906535768877908119),(1707,98416425255046),(1708,75263897245622235187871888),(1709,114852675792886373519163437),(1710,8486470661086043594886),(1711,7505118015997695914951783186489394),(1712,6899902034917157126283),(1713,70730277960717424059957386),(1714,1040432681274695830),(1715,11437260581316170539046),(1716,968391031765778567),(1717,1135039063399309484),(1718,115462613713039),(1719,968376734960574611),(1720,69520097640890996886749318),(1721,31131758528153741401669642),(1722,1666395640982986834),(1723,6862837375892594237487),(1724,990905727810945158),(1725,1878064821791318071),(1726,15975159617400802197542),(1727,128107534688406),(1728,1058470171004715162),(1729,69520097640890996886749327),(1730,13872528072909483999288),(1731,1666430276807368786),(1732,116009148244110),(1733,139101778190490),(1734,121510397894802),(1735,117661301424274),(1736,7896116293487090090123),(1737,7896138811485226942603),(1738,963870386017198219),(1739,828762947891486858),(1740,8486511180284925698087),(1741,11585118260682304167978),(1742,1139531665762648237),(1743,13355929156956256165935),(1744,9335174021313870815392),(1745,103916332540050),(1746,1035947225669755014),(1747,720663362090942603),(1748,100949106390486919353589774),(1749,1013428677373821024),(1750,111225898279992691517685777),(1751,316941062728683106823458512918),(1752,279803768798005842944968622094),(1753,968374537145409671),(1754,123155906691105),(1755,129207717437594),(1756,842261101920100502),(1757,871548477895258300936769241117),(1758,1121530463204548777),(1759,100949475338883040650280974),(1760,113257281757265),(1761,111228776039627134367236193),(1762,113260301246479),(1763,8376952110394068705086330764910639),(1764,824256600088977543),(1765,17531121683048928624328710),(1766,788217906391621767),(1767,87971601784979),(1768,299615645461932319828600889361),(1769,968376736504078478),(1770,1035927977034801206),(1771,56826413423925238221193362),(1772,614074481362280254979976519743),(1773,842269349062525062),(1774,846779545692659851),(1775,6863013050369096958087),(1776,1139547061005811892),(1777,102816283967635),(1778,842260551761551502),(1779,842272098110234792),(1780,1433706),(1781,968361341395034254),(1782,96215388463207),(1783,1013425378637856907),(1784,968361891486474387),(1785,100616522227758),(1787,941344690761965702),(1788,102816552321087),(1789,8633787863964255625246),(1790,579420925896782983285242486922),(1791,968376735967305887),(1793,96217066512527),(1794,968376735967207559),(1795,6494042137350181625991),(1796,123709286916241),(1797,139104060244156),(1798,9187577558973266985127),(1799,75264487744112721684529319),(1800,76171514195260712118812839),(1801,1085466478122467473),(1802,65289410570967669760229521),(1803,232759326963785821503552569414),(1804,1085491220020134100),(1805,1053968767245901854),(1806,1085484072456257681),(1807,120960373448861),(1808,12359597778953730048014),(1809,139104060145757),(1810,56524034363536646295732371),(1811,7305734908138730094727),(1812,8597218685024632193230),(1813,828762948495392911),(1814,837770698043064486),(1815,123709823844433),(1816,2596403474235204747070761100115990),(1817,6936818041062713122950),(1818,14094123101),(1819,1013428127618662560),(1820,7600878243190485016591),(1821,113810192195723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a524dac76b1369 0x1dbc4494a958eca 0x306e3b58c1a9127 0x2af26e1c76f1b85) (w 0x17ec70b45fd8bfa 0x265e3b68996957b 0x29e2667c76d199d 0x17ec5384a798302)) (q (w 0x33b62cd8cec94e3 0x57a64ac5ff1929 0x27620adc15b000a 0x1dbc50e415f8886) (w 0x17d63b485f48887 0x36fa50ec419190d 0x17dc3a14c878bee 0x30763b58c1c8e87))) (q (q (w 0x35826d8c5f71b61 0x17dc4494d61800e 0x36fe2fd8dc69127 0x1aaa34bc76b0d2d) (w 0x7c6074dc785be 0xc00281be981f 0x37d63118634837f 0x9d2700c5110b71)) (q (w 0x2bb41044e178d6e 0x38f61e38e1695db 0x9ca71fc0ff06b1 0xe6a720c359000a) (w 0x1d7c6864e4386d6 0x67c6754d0d8ec2 0x391e1348e0c9c8b 0x368a46ac8d50411)))) (q (q (q (w 0x368e1cf839901f6 0x2bc08180ff15d9 0x38fc1044aed9696 0xe7c1d083b515da) (w 0x9d435e8a4f0822 0x293c2088abb078e 0x22b255dc3c704ea 0x12ec49d84e5045e)) (q (w 0x38fe2168761157e 0x38fc724c46f1b1d 0x207440681b7040a 0x2d2c004842d0aaa) (w 0x53c0a981491272 0x1b0449e8abb0236 0x293c4a08275146a 0x2ec20983c70ec2))) (q (q (w 0x154255dce3d0822 0x1d842df851110be 0x24f421686450176 0x1af449f846f0d82) (w 0x104c51a83c704ea 0x365c1638dd890bf 0x6cc0048267029e 0x104442f82c7836e)) (q (w 0xf1c13a8943149e 0x293c163841090bf 0x38fa163c3c704ea 0x2d2c40e8205101a) (w 0x1d8408d81490aaa 0x10b452784110176 0xf1c13a86c1127a 0xe8205dc413146a))))) (q (q (q (q (w 0x2ec104831115da 0x293c208885f058e 0x2ee1e382750d7a 0xe7c18882c70411) (w 0x2ec49c808102a6 0xf1c13a8a4f0822 0x2ee55d8e3d1282 0x12fa163c21b11c1)) (q (w 0x11bc2df441189c2 0x191469685548827 0x217e3b0875f085a 0x1384527c75f1c61) (w 0x1ec43f283ae9577 0x34b600f815895db 0x25da6ecc62312e1 0x33aa718c96b0c8a))) (q (q (w 0x256a62cc14918b2 0x143430a4e3d89c2 0x392e21084230a6a 0x80a6aec14d1ab9) (w 0x9947164e4d827e 0x39461248df49c9f 0x394e6cb82670011 0x251a72ac7351285)) (q (w 0xe5a72bc8b309ca 0xdbc1cd4e5986b2 0x53c63d4e5b8e5e 0x397e5d289449cbb) (w 0xe6a042c4ab0109 0x14dc2b244ab8102 0x11e23580469cc3 0xf92731cb4d0ea9)))) (q (q (q (w 0xeb43ee4e65834e 0x399e0a3839a875b 0x32da734c6a30ead 0xfaa333c6a30cce) (w 0x39b619c8e6b837a 0x39be21386430c81 0x332738c4731b95 0xd3412349c99392)) (q (w 0x39d629b87129ce7 0x185273bc6f512e9 0x2f0a73cc479130a 0x15046534e7b8c46) (w 0x39fe322871e9cfb 0xef60dd83bd07c9 0x72c083810900d9 0x64c3be406d839a))) (q (q (w 0x47c3be4107832a 0x64e0d785bc8213 0x6563b0875f1995 0x72e739840107cd) (w 0x1d863a488631749 0x18120e5c1cb07d5 0x3e41f548638696 0x98c739839a9997)) (q (w 0x3e42674e81804a 0x14445754e83803e 0x2c7e3af8b1e9d0b 0x3a1e3f985b10ea9) (w 0x15942b4845b1755 0x3a262728ba488b7 0x1c42687cdb31a1d 0x339e3c88de119ce)))))) (q (q (q (q (q (w 0x1cc2745c79106ea 0x1bb2746c7050a76 0x7c1cf4e1b9c36 0x118439a4e8f8042) (w 0x16940ac4e9188c6 0xd343894e938b22 0x3a5e1a98de29d2b 0x1d8274cce8f0011)) (q (w 0xb946f0476189ca 0xc744524de199ce 0xb601689bc9d37 0x38d24dec14d0735) (w 0x9947394e9d8a22 0x2bc274fc39b073e 0xe7a447c765111e 0x10b447c4ea182aa))) (q (q (w 0x193c2ba871c9d47 0x91a2bac76517f6 0x2fee1da864f8772 0x38da752c3ff07c9) (w 0x2bdc3aa4ea78baa 0x2524129891695ef 0x3aae1a783989d53 0x188c39588730dd9)) (q (w 0xbf2756c34510e7 0x1e92438c6ed10e2 0x1862757c6ed15c2 0x2db41c34eb18bca) (w 0x105c31182530e56 0x14a44244b6d868a 0x114414286550922 0x18e433e86f10dda)))) (q (q (q (w 0xaa45b682fd0c6a 0x21a44d78a2b0c46 0xe1c3ed8b190fbe 0x1f6e20b8253068a) (w 0x1f7e09981211195 0x212648982a9123d 0x2282465c76d1351 0x26aa5b6c21d0436)) (q (w 0x2ec6b34eb38eda 0x230c09189189acf 0x85445947df8fbe 0x1f3c25e48c38426) (w 0x35f43da47cf85fe 0x248c12989689233 0x2ec3b387629afb 0x10b404e84c09d6b))) (q (q (w 0x3ae6099838a9d6f 0x2e6275dc1971959 0xd0c1c64b998176 0x281c3838ab69d7b) (w 0x3b0620d88f69d7f 0x2502427c5a5109d 0x94c4b24ec392f2 0x3b1618089dd123e)) (q (w 0xcca763c2910665 0xa4e06e80d90526 0x2ca24ffc22d13fd 0x139456d4b29848a) (w 0x170c3fc4ec98ece 0x3b2e37a87448ff3 0x347a766c6f51369 0x2dfc1014ecf857a))))) (q (q (q (q (w 0x31862738c6096ff 0x3b462e385c30ffd 0x1fe25c6c57f1719 0x50c1cf47f98b8e) (w 0x1a247654ed384da 0x3b5608985229d97 0x1dfa76bc01504b5 0x1c5c3014ed98542)) (q (w 0xe9c1d2877e8e2f 0x3b760d380089db7 0x29ea76fc07303b5 0x2ac1024a7b833e) (w 0x3b8e7558e2c9dc3 0x34a2772c8690cf1 0x6843e84ee78906 0x3bae0cd87709dd3))) (q (q (w 0x1cc2776c6570e5d 0x33e43da4eef8b4a 0x3bc627c861c99f3 0x187430c85e71c11) (w 0x32fe2118cbe9de7 0x1dc277ace090c39 0x13bc5904ef7825e 0x3bee08681609df3)) (q (w 0x261277ec0bb1345 0x1edc3bc4eff8d42 0x42e298810a9e03 0x2a6a298c6f318cd) (w 0x16747044a9b8176 0x2e62633c6190c36 0x1d2c3964f03868a 0x3c1e27089989e0b)))) (q (q (q (w 0x187273fc76b1cfd 0x114432a4f09846e 0x1f1a785c6350c72 0x7ac1c64f0d8ba6) (w 0x6647754f0f8606 0x94412587791dd7 0xf446cd8f0f07e6 0x1e243f18a531742)) (q (w 0x3bda128c0bb0f6a 0xaa45bd4d9b8252 0x261430e4b7b8176 0x18742f589849def) (w 0x2443bd45eb8c36 0x141c30d4f0f812e 0x1f7c47d4f11845e 0x3c564dd8c569e27))) (q (q (w 0x107620e88230b0d 0xf422c3c4ff1c39 0xdbc70848238552 0xdc43a94e119c1a) (w 0x178c3ab4e1d86ea 0x3c6631186f09e2f 0x1cc278dc5c115b1 0x3234383866908ce)) (q (w 0x17c62f886989e3b 0x270a78fc46f09a9 0x2dac33e49c38c8a 0x38b2790c6231722) (w 0x212c7854f2384be 0xdac1b883989e4b 0x10ae21586329e4f 0x18525b1c5d916c5))))))) (q (q (q (q (q (q (w 0x2dbc3984f299642 0x3cb64c286189e57 0x315a633c23718cd 0x2772797c7050cfe) (w 0xf9a599c2a91666 0x23450e4f319aa6 0x26864d086089e67 0x314a79ac2b31ce5)) (q (w 0x6ac0e54c538576 0x3ce60d781ca9e6f 0x67279dc2dd03c5 0x1fba0cec7770f36) (w 0x198c39a479b885a 0x242c6e28ad09e7b 0x138445c4f3f91ee 0x652387c70f115e))) (q (q (w 0x3a520cac5cb0696 0x1d9c4af434b8a82 0x14ec23385aa915f 0x23ca7a0c7310e5e) (w 0x2e2c4634e399c72 0x1f7c09388c09717 0x2740f94f438a8e 0x10927a3c1231e8b)) (q (w 0x94c5284f498cc6 0x3d2e27089aa94a3 0x30a27a6c4031cd1 0x22b2614c0690d02) (w 0xc047a7c937011e 0x3cc2a281169ea3 0x2b2e2a28aca9ea7 0x1ffa7aac77110ad)))) (q (q (q (w 0x36a22e2c5c90b8a 0x2f92710c2531c42 0x39a2494cdaf1252 0x195c39a4e698812) (w 0x3d6615b81ca9eaf 0x78276ec1ab1db9 0x39cc7524f5b80fa 0x2b2c0c74f5d848e)) (q (w 0x3d7e38287309597 0x7727adc4091eb5 0x3d8e2ee8f618226 0xe7a7b2c1110309) (w 0xedc6524f67851a 0x1f363e68302994b 0x1cc2732c3531cc9 0xff41234f699d2a))) (q (q (w 0x1a244a64f6b8802 0x25f40ee4f6d9296 0x21fe146887e9edf 0x3dc620682e703b9) (w 0xec27b3cf670319 0x144c3c143b194d2 0x3dce10888e094d3 0x37d27bac2d9048d)) (q (w 0x85c4514f7784a6 0x3a6c4814f798422 0x24140cb87fc9d37 0x3dee49a897711de) (w 0x3df63b7876912e9 0x3dfe49982a912d9 0x310e0a38c431ccd 0x34ee7bc8d3b1149))))) (q (q (q (q (w 0x10526bbcd771265 0xfc2844f798422 0x3e0606e80d70936 0x310a7c1c20f11cd) (w 0x13b44d54f858842 0x3e2610a88c69f0f 0x3e2e10a8211117d 0x3e2c460821b11b1)) (q (w 0x3d1c270899e9f17 0x17f42168966933f 0x253a4cfc09d133e 0x24d2464c8c90b06) (w 0x1e540b3494f8b06 0xed46784167938e 0x22fc10f88a299e3 0x160c4bb4b6d96da))) (q (q (w 0x253c4624f8d91ae 0x238c2e58950929f 0x25d42e588ec9f1f 0x235c2b989589f23) (w 0x2324270898a91af 0x232630086050c0e 0x3e4e10b821f1181 0x3e4c45282151141)) (q (w 0x3e567b689509f27 0x4527cbc1a307cd 0x3e660ed81e10a86 0x267a494cec11251) (w 0x33f210ac573042a 0x178c70f83e517ce 0xa45ce499f835e 0x15a267ec39f0ad2)))) (q (q (q (w 0x3de45f145698c7e 0x108c2d6463f929e 0x3de67bd896e97c7 0x3e3a7bdca9512e9) (w 0x3e3e302860909c2 0x227c63d80291ae1 0x3e762b285671f37 0x2682727c2431c9d)) (q (w 0x268c58049a189c2 0x1c427cfc6451603 0x342a730cb551cc2 0x26d444989a30e7a) (w 0x8fa39ec4e10c8a 0x36fc4174d0b862e 0x111a6dfc4e10c12 0x2a0a7d0c0270aba))) (q (q (w 0x27046d64a838272 0x19145a14fa3863a 0x3e9601482729687 0x39065dd8e411c59) (w 0x22dc45c86891135 0x3b2c4b24fa7917a 0x20da7d4c96712d6 0x188c3864837863a)) (q (w 0x5b6154816c9f57 0x3e4456c4fad88de 0x3e3e4d1882f1f1e 0x30727c8c6891121) (w 0x3e142244faf8b96 0x27b64f682fe9f0b 0x2cd62de8b350b7d 0x23b24e0c9c11685)))))) (q (q (q (q (q (w 0x25d2451c8a309da 0x23927c3c8bd1f0e 0x22c245fc8bf0ae6 0x228a458c8a10ae6) (w 0x3e1c56c89ab0b96 0x241368d969147 0x3e1e0a78bf291cb 0x8227d8c063017d)) (q (w 0xa6c0234fb38162 0x3d4e1bd8f52808f 0x3b0a255c1530955 0xdf47a14ec385da) (w 0xf4e05d83d29e87 0xf5a1eac0bb07a9 0x2ec1e843d78176 0x277605d89dc87a3))) (q (q (w 0x3ba26d4c5fb1b51 0xed472d4ee9844e 0x32b620c8cac9cb7 0x3aea75bc5fb1d6d) (w 0x1d9c6304ebb8832 0x17de2fb8b8c98c3 0x2cca44dc76b1135 0x1dac5a14b338176)) (q (w 0x2e361b88e429687 0x392a333c2450ccd 0x6c47124e438a66 0x17ee2fd8f469c4b) (w 0x2e82528c41714a1 0x1db44cd4ba18176 0x392e05d8ec49337 0x33e26d7c5ff1b5d)))) (q (q (q (w 0x10144cf4cf98176 0x3b162d983e6933f 0x59a2ffc5ff0f55 0x1db438b41678426) (w 0x1b610c806c8e2f 0x2cda3d5c4191d71 0x1db42fb4b378176 0x2f4620c8bd08bef)) (q (w 0x324a411c0bb1045 0x106c2fd4c9388c2 0x2b6e3b38ada8bf7 0x38826d7c41b1b5d) (w 0x1a46c84e21882e 0x3d1e27184bc9d73 0x227dac0631b21 0x31b27dbca991b22))) (q (q (w 0x2bac29185350846 0x3ee67da800898db 0x8141018ceb003e 0x191441b4fbb8372) (w 0x3efe16c82c49f7b 0x3a627e0c78907a5 0x80c103805f18b2 0x1a244ae4e9982a6)) (q (w 0x33de67b85509f87 0x3f1636a88071b51 0x1852751cea311fd 0x48c20a4fc78bae) (w 0x3dfc18e88b69f93 0x31644724f7f8552 0x3f3677480089f97 0x3f3e5808a951c61))))) (q (q (q (q (w 0x3f46481820d11d9 0x186a7e9c5111c3d 0x167462d4f159e2a 0x13946d4459d8c32) (w 0x3f5e2eb861a9fab 0x3dea7ecc3530011 0x1bd47184f7b9f9e 0x20cc4cd898d0e46)) (q (w 0x24b2419ca0b09da 0x1f5a495c92b0ae2 0xb4c38f47d78002 0x22cc7c188fc9c63) (w 0x37dc0c74d3b9a76 0x15c44ac4df78c3a 0x3f44469495992c6 0x3f3e2ec86189f07))) (q (q (w 0x2dfa7e8c20d11cd 0x5ac38e4fdb8372 0x1e544c680cd0e3e 0x13946d6886d10ca) (w 0x99c0578a0882d7 0x2041a9839f1ca6 0x2f3a432c1530956 0x225437a86ef0a22)) (q (w 0x16f2765cecb111a 0x109c5f44fdd87b6 0x38b41448e4097d3 0x200640084349fbf) (w 0x3c8a7f0c5c1111d 0x11bc0354f238486 0xfd40cb83d29fc7 0x3824266878a9fcb)))) (q (q (q (w 0x294c4ee478b89fa 0x302e2b58c0a9fcf 0x10d25ddcbdd1775 0x15c44af4435982a) (w 0x24d24aac97312aa 0x924562492b9256 0x2a7431c4935884e 0x159c28884270de2)) (q (w 0xd4c4de4a9d8aca 0x218e2e58862937b 0x3e9a5eec0811d31 0x36125a3c645168e) (w 0x3e344c588810c8a 0x30567bd89a31312 0x36a26c2c14d150d 0x6d475c4e9989c2))) (q (q (w 0x6d41f38eb99586 0xcd47748d531586 0x3ae41f54f7b9586 0x2456181b51ef6) (w 0x3dee1ef8fb69d73 0x3cc60da8ee91e61 0x3ba47988f7b1f1d 0x82c004860107ee)) (q (w 0x2eec1cf81591f76 0x3ae675c8b8f066a 0x82c7c48fbb11ed 0x3e9e02f8fb49ef7) (w 0x2eea7dbcf8911ed 0x22b275cceb906a6 0x3ef649e89411f7a 0x218c4704fe99216)))))))) (q (q (q (q (q (q (q (w 0x3fa47748941128a 0x27c45648639586 0x218c105821f040a 0x244638ac3036a) (w 0x1c3c76e8d9290c7 0xfdc75988a30012 0x364c7c748a38c02 0x8ea6c9c1b51dd2)) (q (w 0x3ba606f80db00e6 0x25127f5c28d04e5 0x3fac1cf4ecd9d9a 0x135c7d38ee91fdb) (w 0x246c98eb302b2 0xfdc4318eb91146 0x87c45648a38c02 0x228e7bd88a29b27))) (q (q (w 0x90c1208227081d 0x82c1398fe907ca 0x5240d88ceb072e 0x3aca7bdc3531586) (w 0xb6c16286bb0e1e 0x1c0dd83eb07ca 0xf941218ba89f4f 0x33ac1cb822704e6)) (q (w 0x2ea61a981490362 0x3fac06f81d301b5 0x120c1cb80c11f1e 0x16f41f2897f01fa) (w 0x135c2e081bb16b6 0x1c75c8eb315b2 0xd4c7bd8fa71752 0x74e451860107ee)))) (q (q (q (w 0x33aa75ccdc50605 0x82c7db8f7b8362 0x16f20e9c8a303a6 0x2502451c485036e) (w 0x9d4766c93d1d9a 0x103c1138fe89f1f 0x2bbc67583710416 0x2ca456188630362)) (q (w 0x3e3c0e983a3182a 0x3ea20e9c60107ee 0xc544338a63168e 0x2ba418988351062) (w 0x121424383ed072a 0x364451b83eb0412 0x240dc82bb015e 0x25040e9860107ee))) (q (q (w 0xe5479883129063 0x2ac10482bb07d6 0x2ac0dc82090ee6 0x28d2418c1d31062) (w 0x250409188359576 0x2ba649c88c7127a 0x18041fb883111ee 0xe5a418c1d305da)) (q (w 0x2bbe1a981491c4a 0x39da574c2ed15d1 0x1c3c4cd8b3f1066 0xe8c1048a6b0156) (w 0x20c457781490362 0x18041fb8ae911ee 0x2a4c102483183a6 0x3dec7db820b1696))))) (q (q (q (q (w 0x3b32419c20b1f6e 0x20cc418860107ee 0x2ec49341d383a6 0xfdc76681d31063) (w 0x2ec76641d38c02 0x12143624ae9924e 0x89c6754aef890e 0x2ae626b8ab8967f)) (q (w 0x160c255835310c5 0x74e0e988c71586 0x20cc431ccd71469 0x24fc2c186450d12) (w 0x231c49e8941128a 0x74e0e982ed0d7a 0x1abe5a28d810d5d 0x2d1e1a9814d0eb9))) (q (q (w 0x3b34712c583118d 0x1a2416941d383a6 0x15e47c6898b11a2 0x223438d87190b06) (w 0x268c60a8ecd10c2 0x2f5400442d38c02 0x1af47128f8e9317 0x74e0e9883105a6)) (q (w 0x236c4888195121d 0x6561128fbd114e 0x2b0c0da820303fe 0x29f45d4819483ff) (w 0x4fc09b81ff0012 0x29f44c541959586 0x2b0c09f81950416 0x19143448862832b)))) (q (q (q (w 0xbb449e8945127e 0x74c0ca89410d7a 0x4fc5a5820683ff 0x1cc7f142d38416) (w 0xaec0d580a115ae 0x2514004893f11c2 0x23dc6da8211127a 0x180456a86bd05a6)) (q (w 0x6544a081ff026e 0x354451b419583a6 0x3d9c104822500c2 0x2413981b50482) (w 0x4dc56a839b073e 0x7fe561813f0ad6 0x188c2138511107d 0x159c2b286450dea))) (q (q (w 0x24f44a2893f028e 0x7fc4a086bd1272 0x74c0ca856b0ae2 0x2b5413b8c9a832b) (w 0x8ac53e41ff8272 0xb4e53e82d284ef 0x1d7241fc1951d99 0x1bd40a3856518d2)) (q (w 0x15c42b589451272 0x74c5c88b1910c7 0x38c2453c83f032a 0x24fc32286f50d12) (w 0x15e435e893d128a 0x268c446888110c2 0xb4e10582d291b7 0x15944b685111931)))))) (q (q (q (q (q (w 0x39dc4aa86bd028e 0x15ac45388db12ce 0x74c3008195107e 0xe7241fcf8f032b) (w 0x1bd4377871f0492 0x24f44a28645158a 0x24e40a38f9c873b 0x74c41f856b0ae2)) (q (w 0x654574483f832a 0xe840818c7a914f 0x2c64443839c91b7 0x268c5c888991102) (w 0x15942b384270a22 0x15c449c81470ad6 0x65445381d31062 0x26c435e896c873b))) (q (q (w 0x236c124839d12ce 0x51c2b28567084e 0x229c2b585711272 0x6540e9883f1062) (w 0xd4c3098c9a832b 0x2b0c104809f0012 0x2aec5138d9083a7 0x54c0a489390012)) (q (w 0x24f47f481d30236 0x220e9cac31526 0x814456839d813e 0x74c105821f0f02) (w 0x74e4638ac31526 0x3934105822b1f79 0x2b0c549890b03a6 0x2c47f58f8483a7)))) (q (q (q (w 0x2f74004839f044a 0x51c50485670102 0x160c49c88c703fe 0x2b0c0e9856b0ae2) (w 0x260c21587fe83a7 0x20bc1b286f70efe 0x26644cb868b0d1a 0x188c2708cd70c12)) (q (w 0x9e4361893f126e 0xfac2018e730d7a 0x6f415d86451c66 0xd9641a8938843f) (w 0x46c10f8009029a 0x3c1c49b421f85da 0x10ae12f86c313ee 0x184e1f384031eb9))) (q (q (w 0xaec2158781837a 0xf14186817a8857 0xd4c64d839b04be 0x231c10f842b0012) (w 0x3a946f3421f9066 0x20c60dd842b87d6 0xd9210fc21f1279 0x24f4176811b028e)) (q (w 0xaec12f878086cb 0x97c4184781873e 0x1e040048353072e 0x221b2c13706ca) (w 0x1e062028c531cca 0x3a1a1b2c365043d 0x379c12386130806 0xe6c1cf834d04be))))) (q (q (q (q (w 0x231c0a38565026e 0x15ac2b885831272 0xb4c10888f69063 0x2384418821f06ca) (w 0x249c0ca81d30f02 0x24da0e9c9410176 0x3644242821f9e96 0x5240a9800906cb)) (q (w 0x3c6c2de48319526 0x13d426a483580d2 0x16fc2de855f169a 0x3cfc41fc0a3090a) (w 0x191441b88ad0236 0x240ac81bd1216 0x24da453c8c70b06 0x311c49c82151702))) (q (q (w 0xd4c0a680f901fa 0x20c447b88a7000e 0x242c4638583127a 0x2a4c04f8208842b) (w 0x3fac0518ee89063 0x27dc49b84d7171e 0x18047cf8f4b1d66 0x24f43228837115a)) (q (w 0x20c448588c70b06 0x20dc45682150012 0x231c2c1893d0c8a 0x1aec62342159216) (w 0x24e46df89370376 0x8540038353168e 0x160c49e86451216 0x10145bf4215918e)))) (q (q (q (w 0x86c7db88e11526 0x85646382150416 0x4e400481bd06c9 0x75c0c548a7828e) (w 0x28a42de890f9326 0xedc01e821f090a 0xd9441a83e70c26 0x20dc45688a70012)) (q (w 0x242c0ff893d0c8a 0x270445643659a96 0xadc7ae48359216 0x8c462146138c26) (w 0x184c1db803d194a 0x240de88350a36 0x24e40ff81470aca 0x24f41b2856b0ae2))) (q (q (w 0x315415b8ce683ff 0xf941a9834d0012 0x844470840507ce 0xd961058e4d11ee) (w 0x23dc1088edd11c1 0x7fc1b288359526 0x7fe0e98195042a 0x27c0308d210479)) (q (w 0x109210ac2090406 0xf921b2c4371452 0x7fc4a048a79fb2 0x24dc2e08a7483ff) (w 0x19146df8ad91223 0x24e44858955927a 0x18040a983f702a6 0x37144d0498383a6))))))) (q (q (q (q (q (q (w 0x20dc456883f126e 0x231c47b86450b06 0x260c0ac811b127a 0x1c0e9890b032a) (w 0x24e42b88954906f 0x74c4858837028e 0x22b43228fa2906f 0x27c485893d145a)) (q (w 0x1b5241fc0070412 0x17bc7ad495599b6 0x364149803f1307 0x2b647a589108527) (w 0x24dc40784109223 0x109c1b289cf1b8a 0x24e42b285670a36 0x20fc488856b0ae2))) (q (q (w 0x74c4858195106e 0x17bc7b084248823 0x28c14984f509e2 0x364c463429380e6) (w 0x82c72687d109e3 0x138418a89c2906f 0x16f449b80631f02 0x23842f180730526)) (q (w 0x3edc6da88f70422 0x82c300893d106e 0xa4e0e981950822 0x11bc241816d127d) (w 0x20bc30285c10b7a 0x5b65c88b6b1346 0x24e44638147150d 0x10462b585710b06)))) (q (q (q (w 0x242c208816d043d 0x77a0b6c009124e 0xfc2f78f5b1862 0x10240ed421f807a) (w 0xecc1db824700fa 0x2384086821f030a 0x36d447b81390422 0x5b41058ceb1f6e)) (q (w 0x654300893d0012 0x5b614981ff03a6 0xa4e08682310309 0x1aec26a8cc1127d) (w 0x3acc7a584d7126e 0x102644c88870c8a 0x24e446381471ae1 0x24f420485710b06))) (q (q (w 0x20fe033805f000e 0x26dc6948fad127d 0x2b647a585c1126e 0x262e5c88b6b0202) (w 0x15c44cbc5651271 0x4044c589998ad6 0x242c41f800901f2 0x231a41fc93d124e)) (q (w 0x81c470813f0436 0x86e02f820b0342 0x23dc10881ad11c1 0x268641f898b8436) (w 0x6a44dbcf7311ed 0x20fc4d080090366 0x25040e981ff02da 0x2c645ef86f082db))))) (q (q (q (q (w 0x188c4658b910b82 0x1af449b893f09c2 0xfac19c893d0d86 0x24d463d41ff8576) (w 0x231c0a3883f8ace 0x15ac2b885831272 0x24f444c88871222 0x18fc4604911800e)) (q (w 0x2c2a31fc11b028e 0x121c28888d10c46 0x2f942de85bb08de 0x18fc460894f0bc6) (w 0x273c3d4811b028e 0x18fe5c88b1916d6 0x5b40e981ff1221 0x15c441f893883ff))) (q (q (w 0x221c08d84090ad6 0x24f447b889917ca 0x74c0db81bd000e 0x7fc02f80670322) (w 0x15c464e893883ff 0x20fe7a58a348813 0xd4c215825f0812 0x20fa204c2ed0012)) (q (w 0x24d446d442b85da 0x24e40a689990ace 0x24215856b0ae2 0x76a215c899110e) (w 0x10ac49e483f8462 0x74c0ca84090857 0xfaa204c1ff02da 0x244615e88d186a6)))) (q (q (q (w 0x102620481ff1a91 0x74c0b681ff0855 0x1e044db41ff8812 0x26da169c83305a6) (w 0xdb410587d11dbe 0x16ea1b6c35906d6 0x154c28884098bc6 0x36d41b6839b0236)) (q (w 0x24e42b889b70c02 0x273c40f820b14ee 0x24e42b88f9f0746 0x18dc61c8f9e8857) (w 0x31ec1cd82490746 0x2264443864506da 0x165c4c182468f03 0x97c31b84270ace))) (q (q (w 0x18046da820b0492 0x20ce7db8147136e 0xb4c21581470f01 0x82c53b8db51f6e) (w 0xb4e004893d0c02 0xa4a215c405114d 0x15c47cf83a3043e 0xe7a10fc10d1272)) (q (w 0x3edc09c8a831066 0x26623c0c20b19d6 0xecc7cf883311b6 0x221c10f87810746) (w 0x18046da86451132 0x33ac7db8139136e 0x26dc215893d0416 0x654169800719d6)))))) (q (q (q (q (q (w 0x7fc105816d03a6 0x5b44c58aa282db 0x30cc2fc421f83fe 0x17bc31a87f70eaa) (w 0xf401f82490b52 0x399c14983970312 0x3e7c4da83a30de6 0x82c3228899110e)) (q (w 0x26dc3008db51f6e 0x3cc0808999127a 0x87c00480ff01f2 0x74c0ca816d1316) (w 0x277a079c94103fe 0x3cc4a14101815e 0x5b62a281e281e7 0x231a0cac2251c99))) (q (q (w 0x220e9c58310c6 0x26c449f41ff968e 0x28b44ef421f927a 0x1ac449f422591ee) (w 0x1a40038d9085a7 0x17e651b88a70857 0x33dc004842d144d 0x387c2de851112fe)) (q (w 0x343450188e10b82 0x188c56185f907da 0x229a3c0c939127e 0x1adc3c046258c4a) (w 0x23842e08fd28f03 0x20ce5ca8ad9192e 0x138c43b85c10f0d 0x18c45686ed0b7a)))) (q (q (q (w 0x54c11288310672 0x7fc0f384ab13be 0x1e0435b8ac3168e 0x3cc49f86231066) (w 0x121c6c841ff927a 0x3cc35881fe8f03 0x2c941cf41ff8dea 0x325c43a8137135e)) (q (w 0x24f449f86230dd6 0x159421385110d62 0x24e446381470ace 0x7fc2b585710b06) (w 0x7fe07989450dea 0x10ae453842b07cd 0x2a723c0c0070f01 0x1e1e311888715c2))) (q (q (w 0x21a458c85db0e19 0x36c40e88190082 0x8f42aa84d7065e 0x46c09f8271149e) (w 0x11fc02e8209126e 0x1c6c88fb5090a 0x24e449e86230c02 0x311a386cfbb133e)) (q (w 0x177c48748319fb2 0x8541f385bd1fd6 0x54c0308063073e 0x184c386808113be) (w 0x180449f8831000e 0x24fa386c6b11586 0x2b845b588319f56 0x22645c886b10b82))))) (q (q (q (q (w 0x1c34419c93d15b2 0x11220ffc0f303fe 0x159c35a8c4308be 0x4dc0ca8c170a36) (w 0x2b0c4638939028e 0x1e1c44c445f8ad6 0x24e446382d3028e 0x160c22f856b127a)) (q (w 0x1adc07981ff0ae2 0x288c49c41ff81e6 0x18b449f8551090e 0x16f42888c970c46) (w 0x2b6438e85c10b76 0x249c77e88810dea 0x25140e989cf103e 0x9d449e889915c2))) (q (q (w 0x74e07986b703fe 0x74a1b7c36f1a4d 0x7fc13a80f31066 0x54c31f898888bf) (w 0x18040048d71028e 0x24e42b58d8504ea 0x7fc22f85710b06 0x29ac24441d383a6)) (q (w 0x20c449e41ff9516 0x3cc35b81d284eb 0x117e138893683a7 0x106330804108d9) (w 0x18b64a285cb11c1 0x3cfa31fcd4b03a5 0x367c493470d8236 0x35c23c3c93f127a)))) (q (q (q (w 0x28fc70b86b50e1a 0x3e43ae470d8d6e 0x18fc0e9870d01fe 0x41207fc0f30d6e) (w 0x220e9c35312fe 0x18fe1058ceb106e 0x2a8431f821b0011 0x3f84500421b8416)) (q (w 0x148c2158e1f07da 0x11fc668463f878e 0x91a386c5971326 0xd343868ca51eb2) (w 0x3d8c31f81470eba 0x36d40048ac300e6 0x26dc1058fb70c02 0x1ad422f463f8436))) (q (q (w 0x3b441f8888e9063 0x1c74143864b075e 0x3bf444086f5152a 0xebc2048944875f) (w 0x4c43ba877d0fca 0x15c441885551902 0x206c02589390a46 0x1d721d7c9271132)) (q (w 0xdf447b83af028e 0x2b0c49e816301e6 0x82c7db80731ec6 0x2431f836d136e) (w 0x3fc300821b1b6a 0x178c358827486db 0xe8c7f68292875f 0x2dac1d78945152a))))))))) (q (q (q (q (q (q (q (q (w 0x104444c8b9115c2 0x4e456186011b6a 0xdb410d89b71f6e 0x26dc50b80f301fe) (w 0x22b207fc0ff0436 0x3fa10dc8e1043a 0x277a07fc0f30d6e 0xdb62fc8a3700c2)) (q (w 0x35ca1d7c51714d1 0x1463d4411867e 0x1f9623c89848c7f 0x16ec418ce430a45) (w 0x374c63d48338bae 0x5540028267016a 0x218e0db8fb2906f 0x311a43bc47f0b79))) (q (q (w 0x243e0dd88a786a6 0x364249acb6f0985 0x148a4a7c007037a 0x11fc2db49838ba6) (w 0x268615483d49317 0x315a4e0c1b319bd 0x26e24e1c423093e 0x8244fbc5bd0a42)) (q (w 0x280e0a98a3f173a 0x236a504cc930a19 0x8242dd83111936 0x21da188c1b30292) (w 0x6f42de4877836e 0x14845ad4a2788fe 0x262e4c58afc949f 0x29a63608fb10b79)))) (q (q (q (w 0x306253ec43b0849 0x2a0e2c884cd094a 0x358a543c51b02e5 0x242a54ec00701f2) (w 0x12144a74aa3857a 0x2b5e7a18f129577 0x1322574c5af09a9 0x5445f94b259cfa)) (q (w 0x2e3e2c48cd496ff 0x80a5d4cdff07d5 0x36541044bd58b62 0x3056171808297e7) (w 0x244a60bc5b309a9 0x237648f88dd0ffa 0x1862618c7e90c35 0x11642b04c33845a))) (q (q (w 0x31a624d848898a7 0x2cba64cc0f70229 0x2dc1044bdf97be 0x268a66bc1511983) (w 0x2e2c48a49a3818a 0x8c00f85669717 0x337e0a3823899b7 0x23f267bc08d1179)) (q (w 0x230e7c988cd1186 0x2384463820d11ed 0x34860a88d569a1b 0x1f3606282530f99) (w 0x399a693c65f1941 0x1d9c4a04d498776 0x358e6fd89029a97 0x3c226c8cfc312bd))))) (q (q (q (q (w 0x2ac44a04d938a06 0x367e21e89da9563 0x3145c58ba31229 0x374e4db893a9b7f) (w 0x37ee086813b030d 0x385e47c84e11205 0x250263bc15518ed 0x13c449d4e258ede)) (q (w 0x38c62c785e489e3 0x22a2556caad1289 0x312a719c8b504a6 0x1f41624e65828a) (w 0x68c5734e6780e6 0x39f62c9861c8347 0x25444a58f6d0cf1 0x36466c889629d0f))) (q (q (w 0x2eda6a5cd4b1289 0x258a752c5350a76 0x3d12457cf7d115e 0x18723f0c0c50fc2) (w 0x7f2759c503045e 0x22b476184e5011e 0x343c1d041fd9282 0x7be06281ee9a1f)) (q (w 0x15420f9c0c503e5 0x3143044551818a 0x181606286048c13 0x7b20f8c0c503e1) (w 0x3140fa41ed818a 0x274e06289d283eb 0x180a303c0c50c0d 0x3142aa4603818a)))) (q (q (q (w 0x155e06285568aab 0x12f22a9c0c50aa5 0x31425f44bd818a 0x12ee06284ba897f) (w 0x2b42260c0c50981 0x3144e84ad1818a 0x29260628a4893a3 0x282a56cc0c515b1)) (q (w 0x31454a4a0b818a 0x10560628414952b 0x2e9a5d1c0c51745 0x3144d34ba7818a) (w 0x1ed606287b4934f 0x2e4244cc0c51131 0x3144e74b91818a 0x1d8e0628762939f))) (q (q (w 0x309a61bc0c5186d 0x3145d04c27818a 0x2f960628be49743 0x3092044c0c50111) (w 0x3145ec4c25818a 0x3b360628efc97b3 0x2ff24d5c0c51355 0x3144d84bfd818a)) (q (w 0x325e0628c969363 0x37424cdc0c51335 0x3146674dd1818a 0x26a606289a8999f) (w 0x32b24dac0c51369 0x3143e74cad818a 0x224606288908f9f 0x2e62447c0c5111d)))))) (q (q (q (q (q (w 0x31475d4b99818a 0x3b260628ec89d77 0x3ad2465c0c51195 0x3145bd4eb5818a) (w 0x2b6e0628ada96f7 0x1c5a128c0c504a1 0x3147904717818a 0x246606289189dbb)) (q (w 0x3882528c0c514a1 0x31479f4e21818a 0x33e60628cf89dbf 0x59a464c0c51191) (w 0x3147814167818a 0x27b606289ec9dd3 0x3e4277ec0c51f3d 0x31439e4f03818a))) (q (q (w 0x3c1e0628fa28e7b 0x3f22784c0c51e8d 0x3146dd4f13818a 0x2c060628b009b77) (w 0x2e52494c0c51251 0x3144aa4b95818a 0x3fe06280fe92ab 0x3ca10fc0c5043d)) (q (w 0x3147a540f3818a 0x29160628a449e37 0x2912062c0c51e89 0x1b92790c75f0246) (w 0x1f1c70c8eff9dfe 0x3cfe40f85549e63 0x1f7e3ef8ad711e5 0x210621688410981)))) (q (q (q (w 0x48c48a83bb118d 0x249c1fa882295af 0x3d0e4a2893f11c2 0x1b27a2c42d0aad) (w 0x2ccc3f683190f3e 0x22b449383f50ffa 0x2f1a036c8e1127e 0x1ad470c86150846)) (q (w 0x130447c43198d62 0x20744e3880d03e6 0x1e7e3af85551042 0x7ca3f6c7e90c29) (w 0x2fbc3d147fd811a 0x2f1e04581f29667 0x7725f4cbe9097d 0x16043ff4bef80e6))) (q (q (w 0xdd41e0457b8af6 0x16062eb8bb886eb 0x1c261da87090e61 0x196c65184470c81) (w 0xc4c1dc8f34888f 0x99c6d9839f18f6 0x1b4a79ac00502aa 0x20bc4308607092e)) (q (w 0x5541fc44e789ce 0x3d1e04e84be87f3 0xaec0de8d550625 0x1d262e087489aab) (w 0x19a27a5cab3097d 0x65c0f84f599afe 0x3d8608e877c9ebb 0x3d9e001800702b1))))) (q (q (q (q (w 0x3db629380ed0f05 0x2e76002889f1739 0x235210ac1b50429 0x11745e54f738e52) (w 0x16641dd85670e6a 0x273c50786029797 0x3827bdc76d0ae2 0x3e060c38f7d92fa)) (q (w 0x1ed2068c0d103c9 0x3e360fa8f85938e 0x74630c81d1030d 0x2d12328c1b50ca1) (w 0xaa45d04f8f894a 0x3b0418e89809f23 0x46c522498183ce 0x36e61148db8948b))) (q (q (w 0x1e02717ce2f0975 0x53c0048a9302a6 0x4dc7474f938292 0x22b45558573118e) (w 0x2451680a504e2 0x2aae043854706a6 0x2502445c88b0eb9 0x1b0435b893d1faa)) (q (w 0x250442f8a349f3b 0x231c09183a31d82 0x250c35b88f7026e 0x2b0c49e89d9076a) (w 0x6441098a709f3f 0xb8419283e7115a 0xee41238de70626 0x28d44a0885f1286)))) (q (q (q (w 0x2ec4938f9f0d6e 0xe8c4ec8ac31d82 0x4dc4638123127a 0x2acc7ea4a7191ee) (w 0x644109808d03da 0xb8419283e7115a 0x1adc51a83131282 0xed41dc82471bce)) (q (w 0x48c53885771286 0x3b0447b80bb124e 0x4dc46389d91586 0x188c69c4a71927a) (w 0xd4c6654d39905e 0x3e7e36082709997 0x231a7d1cde71e71 0x13944564fa78426))) (q (q (w 0x3eae3618ac29f53 0x3eb61a983df18d9 0xe62622c1bb1889 0x97c15d8fab1f5a) (w 0x2ec49389d91586 0x15ac2bb8e549f63 0x234272829514ae 0x50c4568313118e)) (q (w 0x97c47b8261003e 0x3e7c35b89411272 0x2b0c4ec8fab126e 0x2f0c72a4fbb8236) (w 0x202c52b88870ad6 0x188c0468f9d09ca 0xa54193893d115a 0x6f47da83130d82))))))) (q (q (q (q (q (q (w 0x46c6658fbb0012 0x249c49c825f11ee 0x1adc4a0893f0176 0x3ec47d589371f3e) (w 0x97c1cf8ac313b2 0x2b0c35e89d91586 0x332e35e8ac294af 0xbc07685290f05)) (q (w 0x1bc437686d30932 0x21840f680cb019a 0x2a9c4e387951632 0x84c3af88111012) (w 0x1ac0ec8084805f 0x11bc0de85bd0c4a 0x84c018802f097a 0xc9c456808d09ca))) (q (q (w 0x90447b83150612 0x250436189370096 0x2ec49382bb0d6e 0x1b0449e862313b2) (w 0x2bc44fa402f9586 0x22544a180ff111a 0x14442ad86f10e62 0x16f45e785c1193e)) (q (w 0x1b0449e86230ebe 0x17c31283ed00c6 0x24fc15d802f0626 0x240a388c71996) (w 0xe6419c811b137a 0xe7c0aa80bb124e 0x276452b8ac304be 0x327c2ad883c805f)))) (q (q (q (w 0x18c2de8bcf1d96 0xfb435b83131282 0x18941ca89451aa6 0x6f479c83eb0c26) (w 0xc01789d90ebe 0x2b0c05d89270576 0x3ed46a98d548063 0x10ac79c83eb0c26)) (q (w 0xaec0038003037a 0x249c01789d90062 0xaec7368ac30176 0x37a456180bb124e) (w 0x39ac49340319586 0x6f449340858176 0x38ac03540ed8176 0xc3128e7305ce))) (q (q (w 0xbc4ec82bb010a 0xc2656180bb124e 0xc242378b171a01 0x188c4a2887510d2) (w 0xbc30986bd127e 0x359449e80bb124e 0xc4a184c9d91586 0x250c7da86b71c8e)) (q (w 0x144437986f519fa 0x188c18486f10dda 0x25146a986bd127e 0x3b430981cb0c4a) (w 0x24f400380030962 0xc404283391aca 0xbc4ec8ac30576 0x3502018c0bb124e))))) (q (q (q (q (w 0x21605d8927137a 0x22076c39f13b1 0xc4076826715a6 0x276456180bb124e) (w 0x6ec4888c4481db 0x7b655981ec8613 0x22b40c8808d1f3a 0x3434170832507ce)) (q (w 0x39cc7d68f390626 0x50c49c811b11ee 0x24133801f0d7a 0x2b0c4ec84b10612) (w 0x99c1cc80bb124e 0x3b404283090012 0x2ec49384b10062 0xbe01789d91586))) (q (q (w 0x250a018c3ed0e91 0xbc51a408581fe 0xc34561402f9d82 0xe8413380091bc6) (w 0x276456180bb124e 0x19e46408e7081db 0x1a245b5881b0cee 0x2504404880b0c46)) (q (w 0x1af435b8f9d127e 0x2ec1dc82470592 0x27645618ec111ee 0x214a186c00b005e) (w 0x15dc37a8555148e 0xe8c3af830d1286 0x249c4ec834d061b 0x4dc46381230176)))) (q (q (q (w 0x340224cc8f7005e 0xe8c561857710be 0x4dc47b88c70246 0x6440f64749805e) (w 0x379c20183e71f3a 0x1d244a183b9048e 0x117c4568499128a 0x21c05c80a7126e)) (q (w 0x2b0c360893d14e2 0xd4c004838f069a 0x2ec49389d901da 0x23dc46381230a8e) (w 0x7b601781371a1a 0x4dc46381230619 0x347a186c8f7005e 0xc344a28ecf1f5a))) (q (q (w 0x29c49b845f115a 0x24f453880870172 0xbc1c7834d1586 0x249c4ec83530012) (w 0x1b040f685470176 0x1c8a05ccac301da 0xe8c561875f1bda 0x27bc59541ed805e)) (q (w 0x19143108b1f07b2 0xe8c4a18e61078a 0x250405c89390672 0x1af449f86230d6e) (w 0x4dc1a686c1127a 0x27640768ac3005e 0x397a186c0bb124e 0x2a9c58c88611abe)))))) (q (q (q (q (q (w 0x139421384bf1012 0xc944568183011a 0x2504123831505c2 0x28d449f83b91e6a) (w 0x23dc35e830d0d6e 0x1b0449e83391d82 0xd341c783530012 0x2b0c4ec802f01da)) (q (w 0x2e449c80bb124e 0x250469c89d28307 0x1af435b893b127e 0x4dc4638ac30b22) (w 0x24fa186c56b005e 0x220435e88951e32 0x1444186894303da 0x29c607856b115a))) (q (q (w 0x2e449c818319b6 0xd4c00486c1127a 0x2ec49380ed0672 0x103a05cc9d91586) (w 0x2c2431285d70bb2 0x1b0407f893b0b7a 0x276405d89270ebe 0x2b0c031805f0006)) (q (w 0x4dc59489430172 0xc3464440ed805e 0x16fc2de8f590a22 0x1adc360893d1f6a) (w 0x18c00383eb0672 0xee430980a1115a 0xbc56182bb01da 0x249c05c805f13b2)))) (q (q (q (w 0x354c18940ed8176 0x184c1f58625071e 0xc4ec81bd1f46 0xaec0bd80ed0c42) (w 0x249c0178ac30172 0x34b453840b98176 0x2e41c981370a8e 0x2b0c360802f13b2)) (q (w 0x60e15d8e6a81db 0x249c64e81550012 0x2e41c883930176 0x7b6561802f13b2) (w 0x24e47b3830901d9 0x4dc05c86c303da 0x249c56189d9005e 0x1b0c622402f8176))) (q (q (w 0x6c400383eb057a 0x249c0a48a8f01f6 0x31b205cc02f0176 0x2e42a38d610d86) (w 0xbc6fc81f7151e 0x344a076c0bb124e 0x7dc0768d23189a 0x2ec4938a8f1bf2)) (q (w 0x253a076c0b9005e 0x53c00481378a8e 0x2ec49380ed0172 0x18c4a741b1805e) (w 0x242a38fb483db 0xbc0a78a930172 0xaf605d892701da 0x2e400485471575))))) (q (q (q (q (w 0x2ec493802f029e 0x327c57e430d81da 0x151c2b58a3d16de 0x126635b890a8727) (w 0x130431c894105f6 0x207440689af1c7e 0x117c23f83930aaa 0x46c2a3830d126e)) (q (w 0x8141f380b90012 0x188c0d8846f057a 0x24fc0a78a93127a 0x2ec49380ed1f26) (w 0x1b6430a42fb805e 0x390c186c5330ea2 0x175c4c58c6f16de 0x8a4207848508fe))) (q (q (w 0x250c07f893b045e 0x242a3875f05f6 0xd341f38f930172 0x2a4c15e820507d6) (w 0x2ec49380ed029e 0xbee0d88241005e 0x103c2eb89351315 0x39bc4aa43938452)) (q (w 0x36c427082f516ea 0xb436a42f58ebe 0x2a9c3ca8861019a 0x3d3c27284bd1022) (w 0x8bc45683351d86 0x250c2bb82f51276 0x242c4a08937088e 0xbec36086b30d7e)))) (q (q (q (w 0x151c3af81b108de 0x3e4c314813f118e 0x82c1f583950722 0x53c54982bd040a) (w 0xbc05d892701da 0x2e9440384bc805b 0x22b47618f4f09ca 0xbd20d8c941126e)) (q (w 0x6c4117893b0ae6 0x4fc46386b31282 0x82c7c98629127e 0xc4c4858945040a) (w 0xe540e586131aa6 0x39cc173806b08de 0xaf41f383eb005a 0x2405d89271526))) (q (q (w 0x2e401780ed029e 0x29842aa41b1926e 0xbd63af85731b76 0x221c33e82f70c71) (w 0x1304404880b16d6 0xbd449d822f1e9e 0x6c449e845f0c46 0x231c08d8547126e)) (q (w 0x82c7c9893f027e 0x242c4708945040a 0x72c3098d530626 0xb9c035846f072a) (w 0xf9c1f5802d1ce6 0x2ec4938a93057a 0xbc076814f0012 0x242a38abb0172)))))))) (q (q (q (q (q (q (q (w 0x249c07680b9029e 0x4da016c02f0176 0x2e4004802d00d2 0x2ec49380ed029e) (w 0x1ae4636402d805e 0x28b47da84b10173 0x2c2412382651936 0x6e410485471d3e)) (q (w 0x2ec493802d005e 0x1405b80b881db 0x3ee205cc1b90006 0x17e416d83eb06a6) (w 0x151c07680b9026f 0x2ec49381b90412 0x4da05cc02f005a 0x190c4d240ed8372))) (q (q (w 0x218459486d5130a 0x24ec553822d073e 0x2aac20184e51faa 0xfac1f389411d86) (w 0x242c15c86b11b02 0x2d45168c6d115a 0x1405b8021014a 0x151c3af80ed0006)) (q (w 0x80c1058209010e 0x2ec49381b9005a 0x2e4313893d005e 0x175c4188b3a826f) (w 0x24ec114840f0d62 0x82c1f5834d1556 0x29409b80b90406 0xb410480b718da)))) (q (q (q (w 0x2ec49381b90006 0x6c62a38005005e 0x840d883d90741 0x249c0dc802d0412) (w 0x2cea0d8c02f0176 0xaf62eb8a3916de 0x2ec493868317e9 0x1bd40b542db805e)) (q (w 0x198c4a08ec31286 0x1fa423686430cc2 0x251416d860f0c22 0x24ec11688c7057a) (w 0x28dc1f28e731556 0x31b4456890b0362 0x2d40118019145a 0xc00280b7014a))) (q (q (w 0x82404385470ebe 0x6e401682030416 0x2e401780bb124e 0xee41cd416b826e) (w 0x127c0ff81d28363 0x270407b8b670d02 0x103c2eb8bf51676 0x6c4042893b0452)) (q (w 0xd4c1f58b8d048e 0x4dc0b585f91f72 0x80c10485470ebe 0x2ec49381b9005a) (w 0xfaa05cc0b9005e 0x82405c8a8f061e 0xb405d89270372 0x2bc0af8747005e))))) (q (q (q (q (w 0x2e45478a6b0412 0x249c01781b9005a 0x2aa4784402d8176 0x2be3af84e30c0e) (w 0x2ec49381b9005d 0x4de5ee8df88173 0x27ac6a882411f49 0x16f430785d70ace)) (q (w 0x3a3c05f806306da 0x8944ef839f0962 0x21940a984ab137a 0x8bc114808103ce) (w 0xb449c81370172 0x5ae05d8927005e 0x8244f2810302bd 0x37fc1f58d611a42))) (q (q (w 0x4dc05c816b151e 0x249c017802d1272 0x7dc6b040b98176 0x2ec4938d21026e) (w 0x24e40178153151e 0x11bc057416b805a 0x22b45ad85bf0b82 0x2be54880ab0206)) (q (w 0x82c043815f03f2 0x2a3c05c893b026e 0x2ec493802d1272 0x249c0178a85005e) (w 0x250a0d8c16b0176 0x22546218b2f0b32 0x107c4178241008a 0x17cc303823d1aa2)))) (q (q (q (w 0x146c28885c103aa 0x1d7c51b85bf0b7a 0x1844a283390416 0x12c474783e100c6) (w 0x222445684e310ca 0x5ac0dc82250412 0x249c04089bd026e 0x79c01689390176)) (q (w 0x2e449d81b1005e 0xa3c4fe8084808b 0xf8410a861304ca 0x89474788890962) (w 0x26f41cf81b90412 0x2040f3875f10ca 0x249c017802d1272 0x5ac05c893b0176))) (q (q (w 0x2bc0af4045808a 0x4dc1058209010e 0x11454780b91276 0x249c016893902d6) (w 0xbc0dc802f0176 0x249a022c0bb124e 0x12ac54780bb1752 0xbc0168939008a)) (q (w 0x2ec493802f0372 0xbe26b84ba805b 0x25ba022c08d0979 0x3d5434c40818c46) (w 0x26142c88bb0815f 0x126205cca07155a 0x117c2fe8137813a 0x82c35a89370d66)))))) (q (q (q (q (q (w 0x13ec2d087e90c36 0x164449c85a5118e 0x352c2b58aad130a 0x148a0afc75f140e) (w 0x3d3c24c416b9b12 0x1fa40af88f71e22 0x281c5568d4b0b42 0x242c0c8806c8363)) (q (w 0x144409285bb1676 0x15442aa86b70e76 0x202c5b5881b0cee 0x24fc23784c11012) (w 0x117c31181b119da 0x164449c856b127a 0x2e449f85a5118e 0x23dc1148f11128a))) (q (q (w 0x16843f4861b02be 0x352c556898509f6 0x352c3598937140e 0x2ab42c88985197e) (w 0xc04485406d940e 0x20444e381f08173 0x1b46448318824b 0x57e5038aad1a96)) (q (w 0x322c0af86dd0fd9 0x1b45038aad1a96 0x2347a587fc80db 0x3afc123415f8ebe) (w 0x389449d41b18e5a 0x74c0b98fc683a7 0x330a0ffc6b500da 0x856558806d0d7e)))) (q (q (q (w 0x24f449f87db1229 0x7fc35a8214844b 0x164435a81d283ff 0x2cc43a9421583fe) (w 0x2ac2147c06d181a 0xa3a10ac2150d6a 0x100c1f342bd8cbe 0x1cc457b8bfe85b7)) (q (w 0x197478242f5947a 0x2ac42d081d285ef 0xcd60ff86b505f7 0xf866da81f111ed) (w 0x1ad4558898503a5 0x2d3a255c1ff08f2 0x7fc10a8b4d1976 0x7fe255806d066a))) (q (q (w 0x89210aca430aa5 0x7fc49b433597f6 0xab415280ae8957 0x4428b8bec815f) (w 0xbf42a88bcd012a 0x294c40d888713ba 0xaa43c3885510a2 0x1b1c55b87150ebe)) (q (w 0x24fc31183c703a6 0x17ce255893d085a 0xb142fec069129d 0x19863a58c6e8c1f) (w 0x1c5439783a30669 0x1ac435986c7156e 0x249c0e986b71216 0x17f62fe89ee866b))))) (q (q (q (q (w 0x17f40bd864f15bd 0x19843518c6f0e9e 0x7fc55b81d30d62 0x1984397833500da) (w 0x2adc0ff806d0d46 0xa3a0bdc1d30d62 0xe7a147cab71b7a 0x23dc6868191148a)) (q (w 0x183c51b83e715be 0x1ac43af82410512 0x24f449c842d0d6e 0x267c25581d30d66) (w 0x3abc0f845fd80da 0x1bc327c3390322 0xf8c1f388f71a1a 0x91c19682d9146e))) (q (q (w 0x267c311874d0bfa 0xa3c379872918de 0x15ac0ff806d181a 0x24fc359893d156e) (w 0x74c35b890b0d62 0xcd22fec17b0ebe 0x17cc493466185c2 0x5ec37283150bfa)) (q (w 0x169c23385951272 0x15ac20f8421089a 0x242c35886b3156e 0xcd20bdc1d30d6e) (w 0x2d343a88af70dae 0x245219ac1d300da 0x21cc37283391776 0x1ca421286a11d5a)))) (q (q (q (w 0xcd437987050e4a 0x24f455b806d124e 0x242c358893f0d66 0xcd60bd81d30d6e) (w 0x2413c8b1513d9 0x91c47b8dd31b8a 0x10140c881b90376 0x289c3ab8b0d05c2)) (q (w 0x1ac449f81ff169a 0x1a843af86b71216 0xcf418a806d03a6 0x12e433b444d868e) (w 0x26bc43483010c72 0x1bb443c887514a6 0x2eec48a8253089a 0x1d7c35b890b0956))) (q (q (w 0x24fc359893d0c46 0x113618a81d30d62 0x11bc5a68fdd0ead 0x1bb443a88690cee) (w 0x188c372844d0672 0x1c9439484250d42 0x1b437987070e0a 0x24fc359893d156e)) (q (w 0xcd40bd81d30d62 0x1b7c36d828e889b 0xaf4372428f83a6 0x33ea15ec1d3156e) (w 0xaf435084250a76 0x5ec19a844d051e 0x74c35881ff00da 0x119c52d875082f7))))))) (q (q (q (q (w 0x74c55b86e50e4a 0x1b40bd86870fee 0xa3c3308752857b 0xa3e0e986df00da) (w 0x1d7c129834510e1 0xcd47ef8914866b 0xc5448589270552 0xbfa19ac93d0c46)) (q (w 0x1bb443c8a531e9e 0x7fc3af833910ba 0x2d3a226c31503a6 0x11bc28889390b2a) (w 0x221c33e86eb0f36 0x1f243e58b6b1632 0x2eec48a825305fa 0x1adc48584ab089a))) (q (q (w 0x1c1c37983150ebe 0xaf414786230e52 0x2adc036817b0d0e 0x1ac449f86b3127a) (w 0x388449c444d83a6 0x122c24a809b1906 0x3bc19e85f11626 0x1b1c39c86eb0dda)) (q (w 0x24f431183150956 0x9e448a890b0546 0x113414f869f048e 0x24fc3798729066a) (w 0x74c35986b70d62 0x1a1c15e828f0e0e 0x169e0368ab702f6 0x169c43c8a531ea1)))) (q (q (q (w 0x1a7c1298247065e 0x242c49e81ff122a 0x1ca419a83150ebe 0x1bcc0368ab70e0e) (w 0xaf40bd8687051e 0x1acc35b86b1127e 0xcd6226829f03a6 0x3122d3c1ff1e9d)) (q (w 0x46c0a988f71b6a 0x924216839f1272 0x20342d383010982 0x21e443a8a53138e) (w 0x2eec19c885d0dda 0x188c2268673066a 0xa3c37987070e52 0x5ec34382bd062a))) (q (q (w 0x1adc49e893f1216 0x1b43af86b30d62 0x31625581d3156e 0x14cc0bdc6b115f9) (w 0x7fc2c384ff051f 0xaf6062897d03a6 0x249a19ac75f07c1 0x1e2419a8bf51342)) (q (w 0x188c3758879138e 0x14440c883ed0de6 0x32c47058751127e 0x12946a786b10b6e) (w 0x1b40e981ff0a16 0xf54154893e866b 0x249c0e983ed0d62 0x7c3))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(22,63),(23,1504317179809054790),(24,14020520895449146466411),(25,1188999232510689289),(32,4888595568657767060404891605606545),(34,12322785372643845726225),(35,128103306305670),(50,1053937981860438171),(54,2064513),(55,927828394320977935),(64,1117021358502240355),(66,9150620989088540393569),(68,12322888955985366491143),(87,2515296122368783587787465577086982),(92,11142617080943813640206),(93,516155),(98,123159866638465),(104,544756790596415182150296567953),(105,1135044010866049236),(118,64684431255920078455169158),(120,534854176828936409132123234440),(121,74962256289190918019350625),(127,74961887142613322904313953),(128,7932924206644854997131),(131,1841989291971141638),(132,15089576277628300705802),(133,10183021592041931055122),(135,64383048328715367900954771),(140,968383331963191431),(146,12359597770156563185678),(155,132496453001231),(173,963870386419859607),(175,319412711566921236721759862801),(179,8782503735888970096005641551355918),(181,963886882651103374),(182,74054823978158554413744268),(185,123709286916303),(189,1085488470569894092),(190,968370137823658119),(191,123709890961623),(193,102816284008587),(201,120959836577949),(202,824246153520562329),(206,2139948428184489377798),(209,968376734893449369),(216,75264192569185942688301185),(223,837756402579759239),(229,6899906535768945041562),(232,557138306314228841378277933192),(233,16107962497),(235,121508719665298),(246,117660294701195),(247,10551816850933027127318),(248,10551816850933027127310),(249,10551816850933027094542),(250,10551816850382935736334),(254,594254744909323559267631226918),(255,1695873),(266,1292581477406097430),(269,85771571437601),(271,8634112124783807676454),(274,579425458335341146192508026927),(287,222104838832168),(295,13208413748962376736809),(296,316950431165883833704062992415),(300,727942899128487870845396770822),(304,788223404620783751),(309,123705729687699),(311,616564265785070719723181252782),(312,126458199138375),(314,111838994896601928397717658),(315,842260551761551505),(319,1085495067303846033),(327,8892321554757332877516),(329,55616380669045303061651592),(346,1080981022584717456),(350,123159866122369),(352,9335151511563212128465),(355,85768416796697),(361,1974378),(365,1139513521673158810),(378,9335174031759432679613),(379,76473745654671819813880009),(381,131955959603329),(387,134704738697353),(388,62266579616691919080546442),(390,76473561187224485581463763),(392,990892535080804499),(396,1121528813467697368),(408,833263249520951440),(410,4543804508009013163368269855711246),(411,136903694680169),(421,9298262516566905512115),(434,9335020891779043483802),(436,510083890325488161882828259462),(438,56826413428417291902607494),(439,139102986346675),(442,1103483625746530456),(443,544757696257681158551681302668),(447,1117024664621359281),(457,21925134053441463112376210803078590531302893699211),(462,716152614832693382),(470,299606879753503323454850826265),(471,3210107309380807507974),(472,4427475311459307946008),(478,111063292403859),(481,1892398),(488,1414163272303001642),(489,1414163272303001626),(490,1414163272302936090),(491,1414162721943142426),(496,94908941832376004905394202),(507,1117015867252736089),(508,972895730905047175),(516,139102315061402),(520,255033481630407241302280388618),(521,14094123083),(522,10551803340134145040406),(526,36271058496239748084465688),(533,7896053243094253125766),(538,25994783138088232987738118),(543,1040450275608486035),(545,13577312604388663763017),(547,5050891987919620723782104919621766),(557,995413729243398294),(559,126458200178759),(585,129207381500043),(588,1974318),(592,62871706699349633019265160),(597,1056846),(603,968389382498336903),(605,1504246261309063238),(606,1504246261309063182),(607,1504246261309030414),(608,1504245711217672206),(609,9335151511563212128460),(611,127558852591782),(612,9187577558973267247304),(614,123709622509772),(615,85221950218374),(627,124524082295749764014538784),(632,123155504037921),(647,1080987070167130256),(658,1139547061006073941),(664,203426094538802),(680,1540279456911474758),(681,1540279456911474710),(682,1540279456911376406),(683,1540278906820018198),(692,1040449725516800150),(698,62476251402708055010567876863376916520),(701,1837521980254421017),(704,1139547610023649488),(707,132505379938449),(718,1085491220019675289),(719,136903761952921),(723,79173494628367),(738,1837521980522823709),(754,139103322218696),(757,1121520016233332893),(759,139103053611165),(760,37480832969660159670714408),(762,12987070831177098764368),(763,12987052816778052313120),(764,64684468167428121941983366),(765,86441406191725022686732313),(767,38688541092472550863355921),(769,12987084341976316444752),(770,12987084341976316444704),(771,12987084341976316379168),(772,12987084341976047943712),(773,15705358435),(775,8634040099632342991019),(777,9334894775043940892811),(784,833262149740863630),(786,6936818045462168944774),(790,138548934877277),(797,6936818046562150334610),(799,837770147146154119),(807,443229384219762217245512818702),(808,1058448728715944075),(809,297137346941367964621597106216),(818,9150666052579047956630),(819,1139547061341356205),(821,131957033476281),(834,87421443252359),(843,61147003124512628533347499552801423432),(847,9334894774494990540970),(855,623994324019996175522141126810),(880,9187577559523492823249),(884,93696067932079866765565974),(900,1121515066753458342),(901,1139545409590984885),(902,8006855288231828856971),(903,1080977169931051089),(907,7708187196958688130282974519984208),(917,13355929156955920621615),(926,2596457950851410630761257678528574),(929,12987016787981905813536),(940,76473708738656327737770163),(942,8486326530506415587462),(944,309519165923766788373264859153),(945,28455206974),(952,213856219643910),(953,100615985488010),(954,216055242899462),(955,218254266155014),(956,213308745809960),(957,222652312666118),(958,224851335921670),(959,224853617901608),(960,1058463572726857867),(961,3099395317538511470598),(962,17833685210871661313736710),(964,3547451),(965,8302003221998886633617),(967,3350797),(968,9335151511563211866284),(969,3514641),(970,3547409),(972,1418692713406611498),(975,34230825831594090404926421916681682958),(976,3383583),(980,3514655),(981,11437373169657520111647),(983,3318049),(984,216057524879400),(985,218256548134952),(986,28992077886),(987,3186983),(988,229255959691314),(989,218258695880776),(991,162179173138438),(992,3350823),(994,3350827),(995,132506252378321),(998,38689426536200734379425806),(999,198094285300995605387404460046),(1000,720663361889640587),(1002,7933032281490435760271),(1003,17531416866987303042629638),(1004,123709555318944),(1006,3099395317540793450536),(1007,963870386419859479),(1008,1602463880180344178788912194641942),(1009,3547447),(1010,1121520016837697739),(1011,123709823721632),(1012,15101305032),(1014,123709555343560),(1015,13208332681418425950255),(1017,136355885244595),(1018,3318109),(1020,1824026575072108616),(1021,10551929453568162258970),(1022,86441110967250403264217105),(1023,224306009833544),(1024,15052930516600733884422),(1030,3481935),(1031,3514703),(1035,3383639),(1037,3449175),(1039,3514711),(1041,11585037196439035723823),(1043,4575211411229903487004),(1044,34155733486843123370377230),(1046,111227595520068409375907920),(1049,626470203729578013599028363408),(1050,842258351462817825),(1051,968374536943952007),(1052,1139543211977154769),(1053,74960116147105199498666038),(1055,56825306493165181198278796),(1056,31435871780660140250316814),(1057,4722762847470307696671),(1060,8633913996085943459883),(1062,120960843423946),(1063,1121520014622720153),(1070,132503232192657),(1073,113810125013131),(1075,3481969),(1076,3481963),(1077,1139513522210095274),(1079,119311374639250),(1083,120960037675147),(1087,126455515504777),(1089,8264857502583775559738),(1090,68010194893611054520688790),(1091,3449191),(1092,87420973490319),(1093,8486326530506415587471),(1095,563016480049315900),(1096,4722929496601989447742),(1097,4169401060405654708286),(1099,15200693646216236204092),(1100,28186771518),(1101,13577348635934797389872),(1102,36573880323514957748928556),(1103,1035943925054292115),(1105,120960171892875),(1107,626468388938756412872705859722),(1111,138554573062273),(1112,7895891089862395895824),(1119,7895909108658951888924),(1121,1008893188151312417),(1124,7140022271288023457899419850735648),(1125,4464548965584470523936),(1128,842273747041992851),(1130,74053569468954404325605518),(1131,9298122867041077305433),(1133,950361788238839958),(1134,6369256027706776000641441565368346),(1138,8523224525001234464906),(1156,6715398548333900587023),(1158,8264925050529462878257),(1159,76473192009125538680692874),(1164,4722645732437975711782),(1172,4178636939805184104210838994542614),(1173,9150593984536695742522),(1191,117661301694603),(1196,9298167937122211668057),(1212,95667176218673),(1213,12322934001327489499206),(1214,14832836817),(1215,1053958323832209555),(1216,11142342353119804121105),(1217,1013431426556256402),(1218,136904298930380),(1219,9150621011627119288416),(1220,9150621011629736509529),(1221,1053963273178300555),(1222,3449209),(1223,1013428127350177942),(1224,9150593986187708997784),(1225,119311441690777),(1226,1121530462131003561),(1227,118761349890134),(1228,945838393240854617),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1231,139102583742621),(1233,27717009470),(1235,4722911482202137542712),(1236,4722803382616404246560),(1237,4722803380417380991008),(1238,8855148803293056737310),(1239,3481959),(1240,4722848424659320815654),(1241,1013430876397363357),(1242,4464634545523806371902),(1243,86871888371745),(1244,111610229284998),(1245,119311240405195),(1246,968376736571383955),(1247,1013397337668722827),(1249,130306893594829),(1250,116562259992721),(1251,3547423),(1252,111526358554691710335696904),(1253,91277699689437103546294314),(1254,103366643761179),(1255,28723642430),(1256,14508844000472858901004302),(1258,1085491218744606873),(1259,10603716663),(1261,968386083359498375),(1262,11142315338119512449038),(1263,968374535870169230),(1264,14020088512500382261301),(1265,118211527385238),(1267,7933045820878834753671),(1268,14094540954),(1269,1040450275608158358),(1270,153519073715405641344901922830),(1272,1103503417425625244),(1273,88521223381088),(1274,14832074848),(1275,8117535782360900034694),(1276,123705796829338),(1277,3542193743102168596508),(1278,1121523864993988761),(1279,1013424278857834649),(1280,103914385932346),(1281,69521352163620791612858502),(1282,968361891486449817),(1284,76171514195249168723312784),(1285,12987016787981636993041),(1286,55314591967526261657600136),(1287,3514721),(1288,1085491219751575712),(1289,3449143),(1290,86322065850502),(1291,10537361542),(1292,3416379),(1293,8264992611671437213754),(1294,10551929453568162258958),(1295,123709890896079),(1296,1139534415280070816),(1297,118211661086854),(1298,1139534414675706009),(1299,120960037904523),(1300,139102114128026),(1301,3481903),(1302,87420973473870),(1303,11437814525719537303574),(1304,139103993176218),(1305,1695790),(1306,639022),(1307,103366643761311),(1308,139104597319868),(1309,1121530462063894697),(1310,136905573990569),(1311,10671579270),(1312,3383607),(1316,16926990841650492131688462),(1317,85770296074299),(1318,8154384215269987958920),(1319,120960708993171),(1320,4722830383871055749134),(1321,3547439),(1322,2810191),(1324,1040432131183337622),(1326,11437260581316103290902),(1327,1116992771535577142),(1329,3416445),(1330,1121530462063755417),(1331,1396148323769171990),(1332,69823583577963462340501638),(1334,86441406115155582617075737),(1335,842260551895761030),(1337,213310893555784),(1338,120960171851915),(1339,788217906391629963),(1340,537330963638765373199603695760),(1341,720663362091032723),(1342,1040449725651321031),(1343,103366643761291),(1344,103366643785867),(1345,9335065932174034919633),(1346,102815008735374),(1347,1013428127820030159),(1348,118208171499662),(1349,788217356300238987),(1350,842269348257251467),(1353,102815008776326),(1354,563016479780880440),(1355,18136064257745605194104854),(1356,113813077770374),(1357,1414163272303042586),(1358,70730277960717424059932819),(1359,118208238706835),(1360,100616052662419),(1361,129205167022126),(1362,139103322128538),(1363,3383631),(1367,9335174030110500782264),(1368,16644964481),(1369,2744607),(1370,198094285153421644000561152017),(1371,16644833409),(1372,932356183070220359),(1373,117661637238923),(1374,26599578134329822517215302),(1375,100949475365906288218857546),(1376,120960373612683),(1378,13208413754460270542886),(1379,1053929181136314398),(1380,1053965465020031072),(1381,606655908033303576105819775112),(1382,7563885732483294199948),(1383,134702658117778),(1384,4722645723640808783886),(1386,842274297670213779),(1387,9187311762470800187415),(1388,4722803382616941117472),(1389,4612194984014522073136),(1390,13557252179),(1391,846779546498138282),(1392,3449203),(1393,6494024117452704669832),(1394,716158662750707862),(1395,968361341596418201),(1396,8154411254464099434638),(1397,1053957775351300234),(1398,2103172047373022330904),(1399,1080990368030638219),(1400,1711436585998450748),(1401,1121520016703504534),(1402,113810124980367),(1403,139104597278893),(1404,118211661627592),(1405,5050894460773104542368099266248726),(1406,1053963273178300620),(1407,65289669010057027776749704),(1408,4722911475605067776056),(1409,118208171532426),(1410,968387732962533527),(1411,8855450584058294812829),(1412,102816753819802),(1413,916185040805901156987932467227),(1414,8633918497494601515146),(1415,846779546229530781),(1416,1918659564040838266886),(1417,32340684347767820887670790),(1419,13356005721448725102666),(1420,3416435),(1421,8634044613675988443274),(1422,316941969755201819257287737366),(1424,123709622419609),(1425,91277847263391892178780174),(1426,76171514195260714602135752),(1427,70427603630808318149271692),(1428,136351858401432),(1429,16912425077),(1430,1630414672786972770),(1431,1666400589724663858),(1433,157787704016978),(1434,9298167931629888307354),(1435,1396148323836420118),(1436,102261762416683),(1437,120960373448863),(1438,972895731106144394),(1439,6752224489640446550161),(1440,932333094467453063),(1441,111225640025575111036100625),(1442,129758144315562),(1443,69521167570066619963170950),(1444,1139543212648267957),(1445,96217938935951),(1446,16980353224),(1448,127557845360757),(1449,118211057508499),(1450,136355885293748),(1451,7969930299079226622057),(1452,70729060349490174121623690),(1453,120960373448851),(1454,115462613713035),(1455,87971601817742),(1456,139104060407989),(1457,123709018054801),(1458,136355885252797),(1459,1139547061006074068),(1460,9335169514965128814795),(1461,3416427),(1462,702645114417979425),(1463,134704537428114),(1464,134702389682322),(1465,716156463526002822),(1467,4280131072690821414986),(1468,129755929460842),(1469,4722848401019082522671),(1470,102816283967647),(1471,968361891486376071),(1472,129206710821018),(1473,13577312604388730871887),(1474,1925198),(1475,932336942758183047),(1476,61057026490673648194666635),(1477,136351656902713),(1479,76473708734155477292343496),(1480,27918336062),(1481,1058469622054576282),(1482,38690238350584107506073629),(1483,100616656593031),(1484,576493741612089370),(1485,8486470663288824971407),(1486,69521167655635012883234963),(1487,1013428127551529110),(1488,576493191252230170),(1489,4722645736836559159318),(1490,13577366650333239574576),(1491,38690090731581227435180057),(1493,121510599164104),(1494,123709890961608),(1495,65289927304997658451706002),(1496,129207717511373),(1497,123709823778849),(1498,15975159621249294188566),(1499,8486475169637500305608),(1500,1121520017039089872),(1501,8486331036855090684078),(1502,123708816728209),(1503,130307229155533),(1504,75264487744112722557165768),(1505,13208413754460270772294),(1506,824256049930616982),(1507,86440483710397902728904721),(1508,1080992019110232231),(1509,75264487744112170787610774),(1510,891425031574052344718489616454),(1511,115462278439051),(1512,11437373169657520209951),(1513,203426093482034),(1514,995411526864330902),(1515,86441110967250403264249873),(1516,827009236169709322316370542671),(1517,1053937981860438159),(1519,13651581491133874642994),(1520,14764630043),(1521,9150593986187239162008),(1522,4722645723640808816662),(1523,139102516641946),(1524,100953275899579284265820174),(1525,203426093613138),(1527,66496823744058005491163275),(1528,200666509836360),(1529,64684246680382504472526987),(1530,120959836577951),(1531,932345738918355079),(1532,87971601694743),(1534,4612194984016132833342),(1536,76473745650166570851860680),(1537,14765604891),(1538,14764564507),(1539,1139547610761756872),(1540,14764630091),(1541,118207567044691),(1542,1139547610761617589),(1543,118211594018951),(1544,6899902037667010003090),(1545,207997805689110650529914150922),(1546,918831641232777354),(1547,8154397743114857177230),(1548,1139547061006074073),(1549,113652604392412726822567977),(1550,14020088512500718198876),(1551,968386083359547545),(1552,972895730301067417),(1553,9335137999114122969294),(1554,1504253408134668358),(1555,123624987840968476690931730),(1556,130305953980587),(1557,1067476821309317323),(1558,1139547061006074067),(1559,116008611299462),(1560,123709018407072),(1561,1013430876934234265),(1562,990910129078771846),(1563,100957481266335730660638790),(1564,118207567044679),(1565,1630361895557636173),(1566,198465338834984),(1567,102815075917974),(1568,129207381745803),(1571,76473192009122789901680778),(1572,103366643826845),(1573,1040450275608019079),(1575,6899902037117254189202),(1576,842273197286178962),(1577,972895731106586825),(1578,1058449279075721355),(1579,120960642089162),(1580,828762947488833683),(1581,1085491220020101280),(1582,1085481871217631337),(1583,8634040113378721489070),(1584,13577366650333038387277),(1585,1085491220020125856),(1586,118761684885527),(1587,123709823328401),(1588,1053957225595887754),(1589,14765211723),(1590,8634040110076361064586),(1591,8634067136076064604364),(1592,116008611340426),(1593,14832697501),(1594,1040450275608092807),(1595,972895730502393991),(1596,1139544862318362829),(1597,837770147146154130),(1598,1040433780786192519),(1599,1121523315238314134),(1600,1540278906014392339),(1601,136903762043084),(1602,1040450275608289415),(1603,12322934001327489499150),(1604,1135044010866090200),(1605,1135044011470029001),(1606,1139547610493149365),(1607,1139539913106481325),(1608,1139544860908806325),(1609,138555176919241),(1610,6937411060435448559937603200712735),(1611,576524530555174974),(1612,954879131560116373),(1613,842273746773524627),(1614,968376736504135827),(1615,16443482301),(1616,1121523865061089449),(1617,1121523315305275561),(1618,65288746528717261354746001),(1619,76171514195260714266558664),(1620,8892393620597372199057),(1621,12617969311018801094687),(1622,10551785325185745502233),(1623,15906521293),(1624,114912522731674),(1625,1121530462130856089),(1626,53199119357155448965939336),(1627,1139544862318100653),(1628,932332544577454225),(1630,129207180632271),(1632,932332544376094855),(1633,9335174029561080512725),(1634,932325396946477190),(1635,112443752373287389384835154),(1636,120960642048205),(1638,1121523865061097589),(1639,36574175493945280184918033),(1640,111064097464474),(1641,1666400588180938805),(1642,9335169523212338495688),(1643,968387730009702535),(1644,9150634522432981614804),(1645,118761685377159),(1646,1053955573241077907),(1647,64986515037783707731812496),(1648,13355924648406880313355),(1649,1139547061341618381),(1650,1121523315305160857),(1651,76473708756678421285077164),(1652,111225898316026437949849648),(1653,824246703410593939),(1655,139103321948277),(1656,1139547609419407541),(1657,134704335896755),(1658,1139547610023592096),(1659,9297807599670978142223),(1660,576493741612023834),(1663,1121520016837714127),(1665,87971601694859),(1666,87971601719435),(1667,138554908549300),(1668,9298280537014742220980),(1669,14905478146905801613352),(1670,86871888822305),(1671,7932924208295196278922),(1672,824246703410585742),(1674,1842004685268148230),(1675,123709890822301),(1676,13429788193594314203180),(1677,115462278439071),(1678,102816485294234),(1679,139100771664029),(1682,87421443268750),(1683,1121528812863414441),(1684,14765605011),(1685,1013397337870123150),(1687,7600878270131204579382),(1688,1013430876330262673),(1689,13355929156954645700650),(1690,103366643761299),(1691,544755278406032920444406988938),(1693,1008893188419747873),(1694,7933036814230610911367),(1695,139102315413658),(1697,118209782145162),(1698,1896072624640639014),(1699,119311307522202),(1700,1121514516997619865),(1702,15975159617400802197518),(1704,1135011021960085660),(1705,1135011021960126620),(1706,56524034368044643432644747),(1707,98416425255046),(1708,75263897245622235187871888),(1709,114852675792886373519163437),(1710,8486470661088258187398),(1712,842273197621723275),(1713,8855491084563197567006),(1715,1396148323836420134),(1716,968391031765778567),(1717,1135039063399309484),(1718,115462613713039),(1719,968376734960574611),(1720,69520097640890996886749318),(1721,31131758528153741401669642),(1722,1666395640982986834),(1723,8855274904080005603375),(1724,990905727810945158),(1725,1878064821791318071),(1726,9150620988537844391975),(1727,128107534688406),(1729,69520097640890996886749327),(1730,118761685704851),(1731,1666430276807368786),(1732,116009148244110),(1733,139101778190490),(1734,121510397894802),(1735,117661301424274),(1736,9298240005718076661856),(1737,1013428676904296593),(1738,963870386017198219),(1739,828762947891486858),(1740,8486511180284925698087),(1741,1751930493697449994),(1742,1139531665762648237),(1743,968386083560824967),(1744,9335174021313870815392),(1745,851282596503937190),(1746,1035947225669755014),(1747,720663362090942603),(1748,12322888959833724805134),(1749,1013428677373821024),(1750,111225898279992691517685777),(1751,4722722293080878473238),(1753,968374537145409671),(1754,123155906691105),(1755,129207717437594),(1756,1013412731167154326),(1757,106390195055573522660458525),(1759,74960116115567355374223382),(1760,113257281757265),(1761,13577731441903123890273),(1762,113260301246479),(1763,1080994218401956011),(1764,824256600088977543),(1765,17531121683048928624328710),(1766,788217906391621767),(1767,87971601784979),(1768,36574175471427282584936465),(1769,123155906789409),(1770,1035927977034801206),(1771,56826413423925238221193362),(1772,1135035757280157795),(1773,842269349062525062),(1774,846779545692659851),(1775,6863013050369096958087),(1776,76473708756678421285077169),(1778,842260551761551502),(1780,1433706),(1781,968361341395034254),(1783,1013425378637856907),(1784,968361891486474387),(1785,100616522227758),(1786,1612347497450889254),(1787,4564077006535383658608659358941318),(1789,65289927079803932852248712),(1790,579420925896782983285242486922),(1791,968376735967305887),(1792,120959836307539),(1793,96217066512527),(1794,968376735967207559),(1795,6494042137350181625991),(1796,123709286916241),(1797,139104060244156),(1798,9187577558973266985127),(1799,75264487744112721684529319),(1800,76171514195260712118804647),(1801,1085466478122467473),(1802,65289410570967669760229521),(1803,8855364983771751915550),(1804,1085491220020134100),(1805,111834272426494478229323806),(1806,139104060121269),(1807,120960373448861),(1808,255041945181199821217651351566),(1809,139104060145757),(1810,16107184225),(1811,7305734908138730094727),(1812,8597218685024632193230),(1814,837770698043064486),(1815,100953607963565375965708358),(1816,1139534415615697111),(1817,8486322008206566809616),(1818,14094123101),(1819,1013428127618662560),(1820,7600878300365559554063),(1821,113810192195723),(1822,8486511142352177471567),(1824,69520097645399546329940136),(1826,824246703410618515),(1828,117658080133195),(1829,747786514375139103323181146126),(1830,824246703410593945),(1831,1040433780853498025),(1832,1612380483001057383),(1833,6789226074074862731402),(1835,8265069165717538734161),(1836,56221839838157080735432850),(1837,1121523862846480534),(1838,6863013045421898612871),(1841,139104597115068),(1842,1040450275608043655),(1843,8633859946850014077069),(1844,1139543211641249949),(1849,842273747646120104),(1850,138554908500148),(1851,1135039055613829232),(1852,9187491979583754461387),(1853,13208413754460539248710),(1854,1013428127618302105),(1855,13872496542763753201720),(1856,6899911046515666509959),(1857,10403111055),(1858,1053955572838252627),(1859,896344759624742151614636867626),(1860,111225787599529898527817745),(1861,76473708756678421285118124),(1862,1139547609755197624),(1863,101167351849095),(1864,136903225057464),(1865,75263934283211826116313222),(1866,9298262511619103187123),(1867,102816619511955),(1868,100949475365906288218857486),(1869,8855148803289835233310),(1870,10335526995),(1871,8523238036351483216022),(1872,968375087236694151),(1873,8486430102296889712670),(1874,8486497687635838484680),(1875,1013431426623340704),(1876,8486430115490425069607),(1877,828762948898177171),(1878,35062833747485956266975279),(1880,1139534415280013472),(1881,1013428676904345745),(1882,233104854622267),(1883,100949106358957323512569887),(1884,91281500151065700165042214),(1885,10551803352778528759833),(1886,93694038682141518159069203),(1887,134705208270977),(1888,10603716655),(1889,131951059410991),(1890,995407130697097386),(1891,1080965627274182828),(1892,37783101309046415067316241),(1894,27717009467),(1896,1837537373954220104),(1897,1040432681274515591),(1898,7896156809390994923666),(1899,10847144907794660253719),(1900,15089702393262884872232),(1901,1842038771873669164),(1902,4722848424659589251114),(1903,62266099888730167451058198),(1904,788217906391629969),(1905,837770698042949779),(1906,1914089222441812010),(1907,129207381909651),(1908,576493741612130330),(1909,1751932692720738310),(1910,1121530463808970936),(1911,1121530462734844057),(1912,1013428677307007121),(1913,1013428674152865937),(1914,1013428677642551441),(1915,1121520016233693344),(1916,1013429227197423769),(1917,529893348768813499840763961478),(1918,38690090848697359949873208),(1919,626472924403049032116258603184),(1920,162181455118376),(1921,38690238436166247341850686),(1922,9335174027911947329752),(1923,38689795660246588066226193),(1925,891425031574052344718489354278),(1926,132506252452049),(1927,1823983689688825871),(1929,86441406101644783734988825),(1930,8302025744398694383776),(1931,139104060145821),(1933,38689795628726339617931296),(1934,626472924366146514227314466984),(1935,936862535235256395),(1936,319415129713708371159462133785),(1937,837770698043023529),(1938,1010267275345448851108805279782),(1939,103916131229862),(1940,1013430876397731993),(1941,9187451443888774381714),(1942,1121520017038999712),(1943,76473745672686219262918870),(1944,626472924403049032116459962544),(1945,86441406191729420733243409),(1947,6899906535768945041547),(1948,842273747042107549),(1949,66497856833793073716871316),(1950,1121515067961442473),(1951,1932092624492609558),(1952,75264635291046463315312792),(1953,94909975052706117683920943),(1954,12618036865013211848726),(1955,12322785372643577421855),(1956,1121524414548639913),(1958,1139543211641364653),(1959,113259361722383),(1960,91281500088015305449005094),(1961,134700644655253),(1963,1121528813870317752),(1964,8855486620552029077654),(1965,76472675437228434505547921),(1966,86440483764441098257408014),(1967,1139547609419653304),(1968,15089576277628300640262),(1969,7859033637662647066764),(1970,55617266144289887205113992),(1971,963857191877664907),(1972,623997043402050974995499638963),(1973,103916399558813),(1974,28110587807869520008265734),(1975,65591937173778705698422924),(1976,5111711970866114490478215791067284),(1977,616568194277295471073336410254),(1978,98967926169768),(1979,13208350699117684908079),(1980,6369300612288459074867893543829551),(1981,4464548965584940433470),(1982,66801158213357756927279240),(1983,594281947880267333963476230187),(1984,4482848325663525781442146834940040),(1985,8855148809893817745441),(1986,19261292606),(1987,824246703410520199),(1988,83569393541151),(1989,711654513232846881),(1990,4722645723090717425678),(1991,1058460825156141226),(1992,4722848400468722704410),(1994,9298240005716868702286),(1995,846779545692659869),(1996,465519862336850895076083253388),(1997,69521020050158875686846614),(2000,119310837670039),(2003,83565098557457),(2004,79172421165135),(2007,114852565094405883485233181),(2009,932332544376094859),(2010,7896048721350200778891),(2011,86871619936289),(2015,1053939631262097546),(2016,1950091627960090650),(2018,2596428235152164041324071425015822),(2019,139103322177744),(2021,8523224525001301680266),(2022,716158662213771398),(2023,123709554950301),(2024,8264843959342521901081),(2026,100949475365900790123339790),(2027,139103322112160),(2028,842273747645841542),(2029,103366643679391),(2034,11585118260681968443421),(2035,15975362285431414972430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf435983351279 0x314230897d03a6 0x31415e85a6818b 0x5ea062c1d30932) (w 0x31427d860d03fe 0x11363e380c4857b 0xaf622685330579 0x113646381271229)) (q (w 0x7fc211853b051d 0xb5c16883d48a17 0x17f62eb8c6e8be7 0x7fc062806d099a) (w 0x19862f48ce28c1b 0x1b433086b10c19 0x1b2306c0c50a16 0x164428581ff0bfa))) (q (q (w 0x27a2340c0c50c1a 0x368c62f86db87b6 0xb845dd82470512 0x101459d82388e77) (w 0x1e7a3a3c06d18be 0x102c4d9806f0fbe 0x242c62b846f0e8e 0x33d410582e10e76)) (q (w 0x1ca43928f310b4a 0x1d5c15e86b718f2 0x1acc35085e916c2 0x18342c8868100da) (w 0x7fc2b5850b018a 0xb845b0842d1c26 0x183463c87251e62 0x3142f487570a16)))) (q (q (q (w 0x12ac03686810d42 0x31430685911272 0xaf635886b3127a 0x142e1178e090c35) (w 0x92448582ab1d71 0x1904515877d0d82 0x10a422f87a70ffe 0x3c840f78427085e)) (q (w 0x7fc3af81e70246 0x122c2d288c70ad6 0x3c54105866d0c52 0x17a44e187510e4a) (w 0x1b417d859b084a 0x164449c85130a2e 0x122e15e80c51562 0x203401584270975))) (q (q (w 0x12454b87eb0492 0x245412083451536 0x102c00484e5089a 0x6cc45688d5124e) (w 0x142c0fb81f91676 0x11bc4a089390b4a 0x1ca45b08c5708fe 0x73c0c883ed0ea2)) (q (w 0x270c3ab8f1513d2 0x166c21285e90b22 0x31415e82fb1562 0x122c10a404980da) (w 0x12447b812303de 0x15ac3af89e90322 0x82c2d288c71272 0xbec21285e91e2a))))) (q (q (q (q (w 0x2ac42c8806d0b36 0x9d2024c0c5057a 0x21a458c85fb0786 0x208440e8819138e) (w 0x24e42b581230aa6 0x3c5410585a5118e 0x166c21285e90b22 0x2ac403680c505f6)) (q (w 0x29a40b54215857a 0x22b42728abd08be 0x1410a88f70a16 0x12428885b50a46) (w 0x15ac0ff8c5708de 0x10942f485911272 0x31417d8ab10b36 0xaf44a0806d0cda))) (q (q (w 0x1245d8893e8093 0x16442cd84250956 0x31415e8ab105f6 0x1ff455984bc8093) (w 0x2214456811b011a 0x135c3af851b1c12 0x12430c820b0c2a 0x3162de846f0b76)) (q (w 0x271c3fe8a1d15ad 0x3a4404684bd1022 0x1d7c7048425115a 0x186410584d71562) (w 0x27d430a849b08de 0x74c03687391c4a 0xbd45f342158092 0x31449c82150e0a)))) (q (q (q (w 0x16f40e98ab10092 0x1b439c8e2513ea 0x9d652a8556818b 0x140c27e86b91801) (w 0x74c30a8ab100da 0xad429142bd8092 0xaf62ab845f057a 0x85424486b91985)) (q (w 0x2ac40ff80670936 0x1ce471289f50c2a 0x31402481d300da 0x34a428882bc85eb) (w 0x1e9440d82f50b6e 0x18540ff875f03de 0x38944fa86190416 0x74c024806d0e72))) (q (q (w 0xaf649c80c50322 0x319c15a821518ad 0x24e415e8123118e 0x38944fa861503fe) (w 0x1240e9806d0e72 0x55450a8238842b 0xd145e942bd828e 0x64c0e789270eaa)) (q (w 0x14440e980490c32 0x249a0e7c06d0b6e 0x289c37782f5868a 0x3a4400486f3084a) (w 0x8e40ba81450e62 0x159c15e8915039e 0x2ad43d184271632 0x146c70488ad17ae)))))) (q (q (q (q (q (w 0x1d7c2db8d290a22 0x185426b81e71562 0x38944fa86190416 0x74c024806d0e72) (w 0x73e10a80c50322 0x73c03385b51679 0x31602480c5042a 0x73e0ff875f1ea1)) (q (w 0x389c48a844d14b9 0x18dc36681cf1216 0x202c52987e3110e 0x24f422f8e2f1022) (w 0xac35c89390492 0x2449384890ac6 0x6e40db81f70b6a 0x25043af81f90366))) (q (q (w 0x1164232846f045a 0x1864117849b0a1a 0x18540ff80c511ee 0x1b402481d30bae) (w 0xf040348620839f 0x2d2c38381530912 0x3a4439685670d7a 0x1b402481ff0a42)) (q (w 0x7e622c84630936 0x117c22682750979 0x5ac35c8311010e 0x7e449c8c6f0a46) (w 0x11bc15a822d09ae 0x1864117849b0a1a 0x18540ff80c511ee 0x16ec2888ab10092)))) (q (q (q (w 0x1b40e985d7039e 0x1405f816a83f3 0xad46378523090e 0x8bc0ff86150936) (w 0x12403685d70c32 0xbd448a416b83a6 0x54c377835707d6 0x1cb42b386f30e0e)) (q (w 0x202458c816b0a42 0x3d3c3e784bd053e 0x14440fc890b12f2 0x118c22c81cf0b76) (w 0x1d7c237849b0a1a 0x135c4a08ab103fe 0x175c30c822f0c2a 0x23dc0e9804900da))) (q (q (w 0x35ec404416b818a 0x132425f89150de6 0x159c4f184271f36 0x185426b8ab11896) (w 0x249c0fb85b70a22 0x16f40db800917ea 0x242c7a7816b1a52 0x175c30c822f03fe)) (q (w 0x23dc0e9804900da 0x3f0443c41cf818a 0xd143ab86eb07da 0x24545df86f30c46) (w 0x20dc21284c9127e 0x73c4f186bd127a 0x249c0048c571896 0x14440c881b703ee))))) (q (q (q (q (w 0x16dc2de8d2917ea 0x186411782b502d6 0x7fc03685d70c2a 0x23dc0e98ab10092) (w 0x48c0af40c5818a 0x5ae714872c82bf 0x5ea0e7ca111d61 0x175c2db86150936)) (q (w 0x1240ff806d156e 0x1242eb831882f7 0x14440bd81d380da 0x1e641f041f7818a) (w 0x24f435082a90eae 0x1ac43598afd127e 0x6442db846f03fe 0x242c493806d0b76))) (q (q (w 0x35620fccb3b0d6e 0x18c1758205065a 0x16cc244806900ba 0x11b4282823c842b) (w 0x360c014801d040e 0x6dc004814f0c7e 0x91c10a85bf0366 0xe8c1128d270776)) (q (w 0x1cd448587070e9a 0x1acc35886b70e5a 0x177c38a86c703fe 0x7e45a6865d0bc6) (w 0x6ce493806d0092 0x1b475f8e1d0e6d 0x7dc0d942158092 0x9d6062851102f6)))) (q (q (q (w 0x28dc03482b915d5 0xaf60dc85bf0806 0xbd600380691821 0x349c17a86b115d5) (w 0x6e42df82bd048e 0x19740ff821504ea 0x1240fb81f9169a 0x1b4062851102f6)) (q (w 0x7e45a6865d1e0a 0x1b4288817b03ee 0xbda0fbc0c50092 0x6cc0368ab70092) (w 0x2adc06281f9169a 0x9d62df81b900da 0x91a17bc6b10189 0x7fc15e82f51a4e))) (q (q (w 0x7e42d9806d0092 0x197410a81b3156e 0x177c17b8489169a 0x1b40628ab703f2) (w 0x1974782827503fe 0x12403681f9169a 0x2dda0d9cab7018a 0x1cb449e86f30c46)) (q (w 0x12449f86870d66 0x1b434d846f156e 0x2adc024872c83f3 0x2454756890a84eb) (w 0x349c49386b7127a 0x1d2c1238bf50d66 0x7e413a86f30e0e 0x1a8c3438ab70092))))))) (q (q (q (q (q (q (w 0x1b5c036869b127e 0x10420fcc1f7018a 0x18d433e80eb00aa 0x26bc43483e107a2) (w 0xaa443c88750f12 0xb24493890b0dd6 0xfb420186b70c46 0x1d5c379893f048e)) (q (w 0x24f463c86b116c2 0x197c32b8c07169a 0x1b455b86430cba 0x242c2d3833484eb) (w 0xb8449e86e50d6e 0x177c13f87570d66 0xf0213fc06d083e 0x159c39a8c1f02a6))) (q (q (w 0x1b94358845918de 0x1240ff875705c2 0x301c2108241042a 0xaf655b806d04fe) (w 0x222a17bc74d0e59 0x227c29189df02a6 0x1cd448583a3044a 0x1b1c35986b10d6e)) (q (w 0x89655b80490e2a 0x16c417b875319e6 0x9fc6038421057a 0x249c0368ab70092) (w 0x176c2d8822485f7 0x91c6938355124e 0x1b410a804905f6 0x6941124311956e)))) (q (q (q (w 0x1d443ab87050816 0x91c69383550622 0x9d410a892705f6 0x3140fb81b303f2) (w 0x8960368ab70092 0x1adc4bf8b711619 0x91c69382f50d62 0x1243a882bd17ea)) (q (w 0x7dc0d98275042a 0x2adc03681f9018a 0x2210ac2250372 0x349c30982bd98ee) (w 0x25fc62f874d0c76 0x1ac435b872d0e6a 0x6e410a8b4d0bb6 0x6cc0fc8275044a))) (q (q (w 0x7dc062804900da 0x3140e981b3956e 0x14dc36c875083a7 0x5ec30a8e1903ef) (w 0x12406281d30bae 0x3f1a0bdc1b300da 0x49425e41b38a0e 0x16dc69f846f0322)) (q (w 0x5ec47b875f03ee 0x184428084d70416 0x1f1c0368049039e 0x2adc7e38ab7018a) (w 0x22b2092c06d0092 0x23dc092808d0366 0x314024806d156e 0x4dc47b412582f6))))) (q (q (q (q (w 0x1b9209bc17b018a 0x183c16141b39e0a 0xcb419781b083a7 0x176c212865d0366) (w 0x31409285d70bbe 0x1cd20d8c06d0092 0x109432e81b30662 0x31409285df0bb6)) (q (w 0x6c60d8806d0092 0xaa44f6819711c1 0xf9a0fbc1370ebe 0x7dc49383e30c9e) (w 0xbdc16c8cb70de6 0x1acc49e86230362 0x23dc09b875f1216 0x24fc0bd85e31ba6))) (q (q (w 0x19740d983150d62 0x4942ef85db084a 0x1b42eb8049018a 0x24e20d8c0c50d6e) (w 0x1f8408d813313c6 0x5ec47b875f04a6 0x6ce0928e910746 0x1ff20afc42d02bd)) (q (w 0x158408d85111666 0x231c0af89390ace 0x188c0d989150776 0x24fc35b893d1216) (w 0x23dc3af86b10d66 0x1bcc748845902f6 0x135c28288ad0e5a 0x12409280c50cba)))) (q (q (q (w 0x374c21281b102bf 0x175c2ef85e30bb6 0x31ba0d8c06d02f6 0x7fc20f84210d62) (w 0x10920d9c0c50362 0x91c38286a304fe 0x349c0368c8d0e5a 0x7de0628049024a)) (q (w 0x20342ab8c090981 0x4cc3d287a71036 0x6440f841f9943a 0x11bc42285bd138e) (w 0x24fc31188410c66 0x6cc0fb86430d62 0x24f421681f9122a 0x3143af85470d66))) (q (q (w 0x5ec47b81b1026e 0x91c2018e408367 0x31e43ab8b610e4e 0x38a428d84250d42) (w 0x6c40ff81f70cae 0x31435b80491a4e 0x1b920fbc06d024a 0x1a8c3ab82e102be)) (q (w 0x7dc32e8c8d048e 0x49406280491a4e 0x6cc49c81b100da 0x109c23784c082bf) (w 0x46c0c885670b7a 0x271c40681f303e2 0x91a0fbc87910ea 0x1240368af7147a)))))) (q (q (q (q (q (w 0x24f431182d283f3 0x31437582158d66 0x1cc41b881f8844b 0x7e6024806d0eaa) (w 0x1bba10ac2150189 0x2eba13aca4918ca 0x1bac1df851116b6 0x249c2018215048e)) (q (w 0x24541d18275068a 0x5ec47b81f702be 0x1bcc3af8049026e 0x6cc49c81f90e0e) (w 0x57e092806d0362 0x1ac42888d75127d 0x1cd47ab8e29127a 0x23dc0fb80c503fe))) (q (q (w 0x1d7c024813702f6 0x6cc49c81f90de6 0x89210ac1250362 0x57c3ab8c230a22) (w 0x7dc0fc86f3042a 0x7fc3af81b31272 0x4dc09280c50092 0x5ec47b806d0362)) (q (w 0x57e7db893a826f 0x63c0c680251df5 0xefc01e89fd053a 0x6ce32f8d27065e) (w 0x91c75f84070ea9 0x374c734815f0366 0x12409b820b1b6a 0x1b4092817b018a)))) (q (q (q (w 0x1b8460341378362 0x386427d85010e0a 0x1b40d881370c2a 0x12ac09280c50092) (w 0x1b60da86128093 0x244a062c08b03e1 0x496725892f14a2 0x2b4209bc08715a1)) (q (w 0x6445f2417b8092 0x1472e41b18b76 0x7de2b989aa8367 0x7e63768ae11131) (w 0x21820ffc6b5126d 0x89636a82159346 0x367213ac81f0aad 0x1244e7427f8806))) (q (q (w 0xbd63798c968587 0x7d217bc7b91721 0x109c26341f5813a 0xc4610785fe85f7) (w 0x37a18cc80d0ec5 0x1672198c0a7006a 0x283219ac9d51a2e 0x3dba01cc0390286)) (q (w 0x13fc07040cf819e 0x150c08b435580fe 0x1cb41ba8734822f 0xdd6434876286e3) (w 0x1a243b389a3112d 0x1a1453782048783 0x20ba1f0cde50456 0x8b451244079346))))) (q (q (q (q (w 0x10460248a508817 0x1c146008cbd0e61 0x122e2ed84230842 0x181a255c10306ad) (w 0x168c6c9451389da 0x169e63385e50b47 0x268a306c4e10c11 0x1c140b9460f8092)) (q (w 0x3802308c6150eaa 0x307459786218b82 0x91438387908c77 0xcd611983348c9f) (w 0x3d5a32bc3a9134d 0x41a340ceed1a0e 0x41e0f881f3025e 0x1961f2806507c5))) (q (q (w 0x35da34dc7e90c31 0x1b3618083031efe 0x2c4236bcbc31279 0xf54027800f054a) (w 0x273c3d48be503e2 0x1b6605d8b911432 0x15b62b6856f0ffd 0x1222370ce311831)) (q (w 0x2bac2de851b16d2 0x136c3ff44898bae 0x3e140f844db89be 0x1da42e589a889bf) (w 0x10b479f89ce8b97 0x1c9e40f82c28e0f 0x2242394c0491355 0x163c5c747378dea)))) (q (q (q (w 0x1d1e2eb85bc8e77 0x1fa45dc47498322 0x1e1e6bf80d28ebf 0x1e6600181bd0c49) (w 0x221c2b583370c65 0x10b431188990e0e 0x1e6e6848734866f 0x1e7e024802d1721)) (q (w 0x2eb21bac3750cf9 0x1e8e7788c670b46 0x313a3d2cf891275 0x1ed2328c651057e) (w 0xd145d047a7976a 0xbfc0f98e9a8f73 0x273a3e4ca53138e 0x126c25047cb8ece))) (q (q (w 0x6ec4bf8aea8943 0x8c470a47cf800e 0x142658385088fb7 0x3c5a3f0c2290fcd) (w 0x10147cb47eb880a 0x6242348baa8fef 0x69c0ed4185830a 0x201e2028b0e8313)) (q (w 0x342404c2bf1bb9 0x27142a280d181aa 0x151604e84c081ab 0x288a405c08b13a1) (w 0x2262408c56519b6 0x156c59248199a8a 0x16447778158903b 0x35443318cd09043)))))))) (q (q (q (q (q (q (q (w 0xe441a686250f36 0x90402f8063003e 0x10842338f689063 0x119e1a6879b0cd2) (w 0x20c436086b70722 0x7e631181f88cd3 0x1ed2418c4e115b5 0x386a3e4c06f0f92)) (q (w 0x1243cf8be51632 0xcdc4804837805a 0xb402488fb11fe 0x20f60248daf066f) (w 0x3d02420cac912b5 0x36bc4a348458696 0x14cc398485191fa 0x2e52429ce750a46))) (q (q (w 0x23ec48388d90ae6 0x46c4578be51182 0x387c0a7815f1d82 0xd3442985bb0322) (w 0x50c0aa884506a6 0x23e242ac3911fb2 0x1ac441e804917ca 0x64442a86b50d66)) (q (w 0xd4c42288530b76 0x3b040aa811b069a 0x3f640a7814302be 0xcdc47c483d8722) (w 0x21560c88be5066f 0x1acc3588c6d0092 0x15cc450485f8d6a 0x3efc06f88b090cb)))) (q (q (q (w 0x1d3476284c50c0a 0x16ec2df85c11e82 0x2b4450781910116 0x122c29189cf17ca) (w 0x12476082ed0d8a 0x1d42245c99f0476 0x16ec2de8b6f0cfe 0xf9c34185be8cff)) (q (w 0x3a347a0874d0a46 0x16cc5a2467f8cfe 0x1d522d9cf410e96 0xf7c2d987571e5e) (w 0x1d5a2d9c67f07b6 0x2d341ed8c011386 0x190435f865918da 0x122c47b46418c52))) (q (q (w 0x20f442f85b30c82 0xe5408d835302be 0x5540a183911d1e 0x53c76080270036) (w 0x3a742a9448b9fb2 0x16ce44c881b15b2 0x31b2245c48b1275 0x57c36186c110aa)) (q (w 0x5540a1811b06a6 0xb448586bd0092 0xe447ec848b029e 0x2ef411a8f2c8917) (w 0x358c36846419a2e 0x24fa33fc903120e 0x12410a474b8d12 0x1243a586d0842b))))) (q (q (q (q (w 0x20f63618aea8da3 0x24fc76f8f1f0cf5 0x64441e890b05e2 0x1e7c5b58be515a2) (w 0x20f626b8049005a 0x215610585eb1a19 0x12436784d7107a 0xb410a86d10e96)) (q (w 0x36c16e82c4842b 0x250410a89448da3 0x9c0a18e8f0236 0x3f640aa8853029e) (w 0x122c3cd864306a6 0x53c47b834d0722 0x368451042159fb2 0x5cc67f8cc28e97))) (q (q (w 0x13542eb8e78907b 0x300241ec6c5107a 0x196412385e504fe 0x9fa42fc4c70cb6) (w 0xc144e6427f8bd2 0x1c94105829d17ca 0x1d5c2528bbf19ea 0x21c613f85e90f22)) (q (w 0x91c43883db15d5 0x124211852304fe 0x330c2fe4871805a 0x1b0c19b8871130a) (w 0xd4c10a885f107a 0x3a3c1ca811b069a 0x122c013801b02aa 0x8567ec814f0722)))) (q (q (q (w 0x330c2128e911f8d 0x343476f483d930a 0x17a434e8757080a 0x20f60168049107a) (w 0x85224dc49b1f1d 0x122c7ec81551762 0xb40248ede90bf 0x26145838d0d10e3)) (q (w 0x119c331885f084a 0x1af435c883d0f36 0x1aec1a683910236 0x53c0a1848b042a) (w 0x64463642159fb2 0x2154016804917ca 0xd4c3cd86b50dba 0x5540a1811b069a))) (q (q (w 0x1ac47ec814f0722 0x8e241ec48b042a 0x91c20286e5065e 0x9fc67a87570e4a) (w 0x20e42f286a118f2 0x8e655785a1130a 0x1a0441e86b5066d 0x122c10a86b10472)) (q (w 0x3f640a7814302aa 0x8561c8811b069a 0x374c68685a51bed 0xb40248be50416) (w 0x6ac7a982eb065a 0x184c3a9819100b2 0x9043518403056e 0x1f1c67a40598006)))))) (q (q (q (q (q (w 0x22d211cc20b1b6a 0x5ec04588b703f2 0xb4024832f0472 0x1a8427f86e48473) (w 0x11a40bc83070086 0x8e44854043853a 0x14f437980430652 0x91c32f8d270e5e)) (q (w 0x46c1a6833900b2 0xe4410a8003072a 0x10e35886b311ee 0x166641859f02b1) (w 0x8ec593806f15a1 0xb448580490236 0x38d456c41799ba6 0x5e40a3885310a2))) (q (q (w 0x46c1ed84011ba6 0xb4485804911ee 0x1ec68388210ad6 0x1b7435a865f048e) (w 0xc35b80590dbe 0x10c3cd8353042a 0xbaa0bcc34d0722 0x1ec36f81790d4a)) (q (w 0xadc001835300b2 0x10c3cd865f048e 0x1ee10a834d0722 0x82c6e986dd0c3d) (w 0x12408d81b082f3 0xd2c79b8179005a 0x23dc03d87311cea 0x1e6c32f8247056e)))) (q (q (q (w 0x8541c8834d0086 0xd2c0b68e948087 0x214c0da8d4680f7 0x854021815306a6) (w 0x16aa0b6c391069a 0x4fc0b684251bde 0x19741a98853036a 0x1e6c10a804302a6)) (q (w 0x8120b6c391069a 0x4fc0da823d01da 0x85402181530006 0xd343cd865f048e) (w 0x1dc03d40ed8722 0x1b7406d40778802 0x11c42e809f00ea 0xd341238003027e))) (q (q (w 0x3b436e861480eb 0x1cc41a5807700ea 0x1e6c32f824702da 0x10c0da8391069a) (w 0x27c459d4075842a 0x17e203bc3e70fee 0x1cbc5b7807707b2 0x1d403682410cbe)) (q (w 0xd4c0218153036a 0x10e10a80030722 0x1d6024802d139d 0xc9c3cd87f70479) (w 0x1fa44224077852a 0x1e6c42986591676 0xd4c577844700da 0xc1ca8391069a))))) (q (q (q (q (w 0x1e04314813f0086 0x54c55d894f036a 0xe4c03b40ed842a 0x3b46aa82e1048e) (w 0x253c1028abb08fe 0x1e042fc83d91f6a 0xd4c0a9813f036a 0x8540018391069a)) (q (w 0x156c4ca40778086 0x2f3c3098b4d0e9a 0x189403186690b7a 0x3b610a81bd0006) (w 0x1cbc02c8c9f144d 0xb8412382950e6a 0x6f431280ed1aaa 0x854001834d06a6))) (q (q (w 0xc0ac839100ee 0x242c1a98077042a 0x242c3cc821481db 0xc4c14a846682b3) (w 0xd343cd86690d82 0xaec02183950722 0x2dbc36d416d842a 0xa5439a872f00b2)) (q (w 0x3b40a3800306a6 0x8541c883db0c26 0x1dc485816d02b2 0x5e409b831282f3) (w 0x374c36086bd066e 0xe5408d8159080a 0x12407681470722 0x242c0b682150576)))) (q (q (q (w 0x34fa09bc077005a 0x8541ed86130cc6 0x3bbc5b7890b02da 0x169439a8353028e) (w 0x5641c880ed026e 0x4de0de861281db 0xa6c0784159842a 0x3bbc2d287050e6a)) (q (w 0x371a078c20b1a1a 0x1d5c0f083e7095a 0x3c462a85ed0356 0x10c10a834d02b2) (w 0x5661c8820b00ee 0x1cc02c8a090c3d 0x6ac68b81e100f2 0x169456540798006))) (q (q (w 0xa6c03c8d0d1dde 0x18620b6c20b0cc6 0x3bbc2d281798696 0x119c32c80791a1a) (w 0xd4c0ac879b02da 0x10c03b8215069a 0x10aa03cc3910416 0x57c6e981470356)) (q (w 0x1dc10a800300f2 0x5c479e85ee80f3 0x5660ed81e11f32 0x1a740b6c4c70d89) (w 0x177c3aa87570e4a 0x6c600180591f42 0x1a9c1238ca30d89 0x10c07682ed069a))))))) (q (q (q (q (q (q (w 0x19640c888368473 0x8e46e3842507ce 0x1bcc03c811b0672 0x6c439a87310e0a) (w 0x10c03b80ed05da 0xe441a98395042a 0x1a747a482468473 0x1cd43ab8239191e)) (q (w 0xd340d887310e0a 0x10c03b80ed05da 0xe441a98395042a 0x8ee53f82148473) (w 0x109452680490f91 0x184c14a86630536 0x8ec14f806107be 0x1cc439a87050472))) (q (q (w 0xe5408d83530362 0x3b041768391042a 0x1e402180ed00ee 0x6c62ad8bce80f3) (w 0x3b4176865b0d89 0xd341c8879b0086 0x2a04123407980f2 0x1e610a834d00f2)) (q (w 0x85403c82bf14fd 0x12740d8894e80f3 0xc64f873100b2 0x1cc43098e748363) (w 0x16ec36280591946 0x8e60018a271882 0x8e211dc4811689 0x1e41ed81b1069a)))) (q (q (q (w 0x10c03b80ed05da 0x1e61a98391042a 0x1cc2076c59b1ebd 0x6ac5f741b19042) (w 0x8e61058dd31b6a 0x1cc14d829501ad 0x374c6da81ab0396 0x395c4af41cb8416)) (q (w 0x35c6da42eb8e1e 0x2b4447b43078416 0x5e2194c02d010e 0xc1c0bcc1b11d26) (w 0xd4c3cd829b052a 0x18410580770006 0x85415b824700b6 0x374a0d8c34d0722))) (q (q (w 0x6c40ac80f181e2 0xf7c15b805b048e 0x1dc10a834d06a6 0x374a0acc3910416) (w 0x82c1f381ab0e96 0xe441a981788363 0x5e603b82150006 0x1ec0ed81710e61)) (q (w 0x374c6da81ab00e6 0x5640d8817902be 0xe4403c8077042a 0x28c0e5407b8416) (w 0xd343cd81791b6a 0x1e403b82150722 0x56603d83d90416 0x56420280f10c25))))) (q (q (q (q (w 0xe4403b8215069a 0x184a03dc07b07b6 0x3a44331845d182e 0x5665f288fc81e3) (w 0x3c639a80f11699 0x5e600181bd1af1 0x85403c839101e2 0x157422540f186a6)) (q (w 0x13542528e0a8363 0x16420f847b0362 0x1e400186bf01e2 0x3c61a9821500ee) (w 0x6c403584a709a9 0xc02c841f08f6 0x1cc464f817880b3 0xf641ed86bf00b2))) (q (q (w 0x85403b807901e2 0x46c19483530722 0x16603b804900f6 0x268c56888610cfd) (w 0x2f3c40e85bc80d7 0xc0de8abb1532 0x8541a984670cc6 0x1e41a683910f36)) (q (w 0x1e435f804300b2 0x1661c78e108087 0x22cc48688c31015 0xce45cc407783ce) (w 0x12fa03cc11b0736 0x2c24123407b89ca 0x11bc58b40f18516 0xeec2d2873482f3)))) (q (q (q (w 0x79c4eb8f8c8363 0x15cc09385548397 0xa2e2ae8da4842b 0x2f9214dc4f71fad) (w 0x10c1cf407980f2 0xcde2888550860f 0xc6da87731681 0x2dc542434b8416)) (q (w 0xa7c2378edc8723 0x29b21c9c3e70b7e 0xe4c0c881af1a1a 0x271c57086f10a22) (w 0x24e431187b51132 0x24fc47b893d118e 0x12401683bb0722 0x1afc35d80430672))) (q (q (w 0x24fc0fc893c8727 0xdc06d41f98092 0x261430885fc806f 0x177c66443958bae) (w 0x111e122869e8857 0x112e2eb84cd1c31 0x1aaa22ec5711339 0xfaa223cdc7088e)) (q (w 0x289c03484c30fe6 0x6f42eb85bb0b7a 0x10843828e6288cf 0x11ee2b8860488d3) (w 0x243a183c3070731 0x146c69f4481800e 0x10b419b448b8842 0x2d40a78208866f)))))) (q (q (q (q (q (w 0xedc1cb449d8372 0x31da256c14304c6 0xc1a2aec4251906 0x3c522d5c2630772) (w 0x18647eb853d1506 0x17962048dd28a7b 0x175c30a81771fad 0x17be2028c488bdb)) (q (w 0x238447b820f1159 0x18460b187a48bf3 0x36ea334c20d1e25 0x145a3467f8ed2) (w 0x1a762ef8ce28d03 0x2cfa34fc5d510ed 0x146ae46a5833e 0x1aae20b89ca8d4f))) (q (q (w 0x3d72289c76f0a25 0x1dbc30640bb8176 0x3fe3b680fe8c1b 0x262a254c4a91385) (w 0x107c6cf46c19582 0x139e3b784e68db7 0x1e8a36ec007114d 0xb410f470f846e)) (q (w 0x1c9607e8a9c843f 0x2123a5c4211d49 0x1c18440858092 0x111e22386a88613) (w 0x2e52354c7671e05 0x6d41b647538ed2 0x1d9e0168eb886db 0x41a020c4210081)))) (q (q (q (w 0x108428441078832 0x142600386508833 0x1cf20fcc02d03f1 0x1246df46518ede) (w 0x7f601681fc8e7b 0xca23b4c5950f0d 0xa2c77843298092 0x8bc10386bf004e)) (q (w 0xa2e27c80ad09aa 0x3bf207fc71501fd 0x12410f476b8ed6 0x1db620b87cc843f) (w 0x3c7239bc7650e6d 0x1dbc78d4765876a 0x10628280408edf 0x2e7239dc5910e75))) (q (q (w 0x108c20c4781829a 0x1cf6016873c8833 0xca23c3c1471795 0x69457243298162) (w 0x1e6e0998f448f33 0x1e8e0308cdb0011 0x16f23d2c3f31ab5 0x1b862eb86e11856)) (q (w 0xba225c51b0895 0x1f4c191402f88de 0x13ec14743238f66 0x241a147cfd718b6) (w 0x172c45f44fb99ee 0x3f523e4c9ab11ae 0x210440c43198632 0x3f4446647cd92b6))))) (q (q (q (q (w 0x3dc40ef480b9f16 0x20761448bc49033 0x240c45283a91ba1 0x23fc47989051182) (w 0x4ec149482191fa 0x20e64c98dfa906f 0x412203c049080d 0x10b42a841058276)) (q (w 0x21161138f86907b 0x39145168da70011 0xeac1d648518962 0x21421d5c57d0b0a) (w 0x23846da820b0696 0x87649d88ad043a 0xeb648e813311fd 0x250210dc21b1275))) (q (q (w 0x11ac0c5457d9b82 0x32ac69783ac88d7 0x154475185530aa2 0x182426e8ed0875b) (w 0x4b458845518c0a 0x91a2c2c3a7026a 0x27e2193c325064e 0x168c3f44851835e)) (q (w 0x1bd41e0485398ce 0x215624b89fa8783 0x19062f585030c81 0x10620c4c10d0311) (w 0x133427c8e090a0e 0x3bba20ccbbd1c6e 0x19147e245078776 0x23c18e8e2090bf)))) (q (q (q (w 0x24f4674894290e7 0x130243ac0491282 0x39ea43bc763101a 0xdcc0c34879885a) (w 0x2f5c4544373831a 0x273c09987a9122e 0xaa467c488597ca 0xa6614c84c69117)) (q (w 0x224649b85fb118d 0xe5460089850579 0x2bdc13f8705037a 0xf9c69a86a3191e) (w 0xaf6201875705be 0x9fc57e86bf03f1 0x1fcc19c8c8f0de6 0x100c3ab82df07c6))) (q (q (w 0x9fe2eb8af7057a 0x3a2215ec3bb1da5 0xb7e4a088ad1d86 0x25615380950ed9) (w 0x154a1cac12d1d79 0x1ba640b8a410dd2 0x125624684950ced 0xa1e143827d0c69)) (q (w 0x115422b89c90da9 0x1c166ea891e88af 0x1852355c2a90d55 0x24ec4a289f50e76) (w 0x225602487b4902f 0x345c4d94897805a 0x212e42586549143 0x3c2453c80f0981))))))))) (q (q (q (q (q (q (q (q (w 0x3b0c3b048af8572 0x17041f686b31282 0x9cc4a28bf506da 0x18c49f82410c26) (w 0x242c51680210012 0x234444488ad1696 0x2144fa427393be 0x1ce45a68e9f1476)) (q (w 0x327c6a8838f1ce6 0x2fd41b683eb03aa 0x18c01081530406 0x2413981d593be) (w 0x9ce4ef802111a2 0x12243708e1908cd 0xee41db823d0bae 0x280424584031ce6))) (q (q (w 0x24ea233c3c7128a 0x231c1148a950b06 0xee41db8d511286 0x1ce41d1802d0482) (w 0x8f43b487e88913 0x170444789430776 0x146c004806317ea 0x3ce453c856519b6)) (q (w 0xfb423387390912 0x22241a684b1146e 0x326c1d0839f145a 0x80c4ef802d04e6) (w 0x336c4dc427382a6 0x3ce41748a79168a 0xd3473982b907ce 0x2a542b5881088cf)))) (q (q (q (w 0xe8c1d084891012 0xe7c1dc8943005a 0x1a1c3f5448982a6 0x205c3008ccf047a) (w 0x2504761842513c6 0x25141698a310916 0xedc4a188c70912 0x19b410184670772)) (q (w 0x2d2c485839f0742 0x54c64d8889115a 0xba45a2446793be 0x18403181d51012) (w 0xfaa0eac46713be 0x244de8353115e 0x277c233802103aa 0x15742f081e283ab))) (q (q (w 0x29e42998b29022a 0x1e8c6078e8f0302 0x90416e88890012 0x2f6c1a9834d07b2) (w 0x9cc0308dff161a 0x54c4ef820303aa 0x1241388876822b 0x1f0c15841d5805a)) (q (w 0x13e427b8ec283c7 0x86c5af8db484e3 0x19147bb42738416 0x22b419a8fa68563) (w 0x12430881f685bb 0x6e47b9846c83ef 0x17042158c0115ee 0x182456c894509ae))))) (q (q (q (q (w 0x8bc470893b0cfe 0x2fdc4228b870416 0xb44d1882f0152 0x7401480250092) (w 0x1b2459684d487b3 0xb8406a446789ae 0x1f465a872f01b2 0x82c6e985c10776)) (q (w 0x7dc3048603118e 0x23dc024802d0c02 0xaac34583ae81ab 0x48c76e86770aa6) (w 0x6c426a88c708de 0x23dc06a893b09f2 0x268c417800b07b2 0x744e7881f1272))) (q (q (w 0x396c12389b108a2 0x190c01286451286 0x9246fa846704c6 0x1d8c4348029135e) (w 0x25043118049005a 0x1cb200ec0a9127e 0x742b5854905ea 0x26c432186451286)) (q (w 0x250449c82491bea 0x1d8c4d7893f0c46 0x1fb200ec049005a 0x13e4013801b08da) (w 0x15cc19c893b0742 0xeec37988c703f2 0x962b587350e5a 0x1dfc58b887d0e05)))) (q (q (q (w 0x91c26a82c908de 0x14b4264899509ea 0x325c37886f306c2 0x18cc12684270a92) (w 0x1c2401286431bea 0x250451a80a90e2a 0x24f449f86230d6a 0x1d8c43489af0d7e)) (q (w 0xb435d8b911632 0x962b580490962 0x231c014c2371de1 0x250c2b885771276) (w 0x1812012c56b004a 0x178c4fa85d71016 0x23dc21584c30b82 0xe7c6cb89450286))) (q (q (w 0x26741d186f30dea 0x250435f893d0ed6 0x268c440882f0d6a 0x356024802d0d76) (w 0x6c61058bf702bd 0x7de0a783910365 0x48c53681910b65 0x231c0d881f711ee)) (q (w 0x1244e787a91272 0xe7a0fbc601005a 0x363a17ac1430776 0x9fc1ed894502f2) (w 0xe841dc8e730726 0x1ad44a0839f18f6 0x24f435d893f0c46 0x2c5c6d541798d7e)))))) (q (q (q (q (q (w 0x9c26a846f0fca 0x7dc49d84f902f2 0x9406a894305ea 0x188c3b18869003a) (w 0x28d449f893d1282 0xb435d86bf0d6a 0x2405480490962 0xce47c8401d9272)) (q (w 0x53c66083a10322 0x25047618ba4804b 0x23dc124802481ab 0x3b0c15489811232) (w 0x28ac35a8a351282 0x124258802d0ec6 0x2449f8927115a 0x5e60a78cc0804b))) (q (q (w 0xb0a012c6bb0049 0x23dc04581f10f52 0x6440d781b90bf2 0x1af448584831b1e) (w 0x7401288ad005a 0x17e406288f683ef 0x22b40c881af0372 0x35cc37e89f4818b)) (q (w 0x153c2a589b10c0a 0x1244d1882f15a2 0x17e217ac5c10a2e 0xbd410e83618bb2) (w 0x23dc045802d11ee 0xa8c15585bb02f2 0x1bc40fc8edd0a22 0x2c346c7833908de)))) (q (q (q (w 0x1d43d488ad018a 0x188c0248b911632 0x242c00486bf127a 0x24e400e8025005a) (w 0x7636181f7127e 0x72012cfbf0da1 0x240a062c003000a 0x377a0bcc8b90116)) (q (w 0x16441fc41f7800a 0x34f4456421d818a 0x26ac23c84d709da 0x1ad44a0802d0092) (w 0x320c2b5821d1276 0xc002801d07f2 0x3142cc83f885eb 0x87610e82f50362))) (q (q (w 0x276c4e284a11a79 0x82c01a80a90882 0x3d9217ac1431ad2 0x14ec06843918766) (w 0x3644e28113030e 0x34665a807d05c2 0xac08984390b51 0x91c1318039194a)) (q (w 0x2fdc6e9839101a2 0xd2c054803505ea 0xae0a1821d0416 0xee21c803b08d9) (w 0x6c2068c155096d 0x3a5c004402b8056 0x3f407c8b808363 0x82c3c5861c81f3))))) (q (q (q (q (w 0x374c68685930bf2 0x374a17acd0d028e 0xd2e2fc8d0d0e1e 0x6fa1c9c5a30d35) (w 0x3be430c41bf829e 0x314c5db43b38c36 0x251406a893e87b3 0x10e61178ee08857)) (q (w 0x1062220c22d1c99 0x3c3471b4419846a 0x1dd43c6446798c6 0x27543f4859c8913) (w 0x12de0d28ae68943 0x321a296c5e30325 0x155229dc5c118d6 0x1d5a2a4c42d0ae2))) (q (q (w 0xea41c5454b9852 0x15de27085ca8abb 0x12fa2cec3bb0735 0x168e3b784e10a9a) (w 0x15ea2d4c29f0625 0xdbc1cb457b9ec2 0x140a182671cb2 0x456549811484cf)) (q (w 0x180e01680491601 0x2c2a308cec313b9 0x14442de861388de 0xf9a33fc4090bc6) (w 0x11bc14f85bd0062 0xc63448b170cf2 0x1eec1a085150de1 0x17c442b88590ee2)))) (q (q (q (w 0xb5414286cb0d32 0x246422880510026 0x1ed45298df50606 0x2e4458c8763135e) (w 0xd0631183750922 0x3582248c02d1369 0x10fc3404515836a 0x10fe66d8009017e)) (q (w 0x1a060468be90ff9 0x1b2625185d71411 0xd14368c2a904a1 0x1ee45f082f68e07) (w 0x175c147470f868a 0x8220e7c29b039e 0x1ab4372428f9736 0x1cbe09088c68537))) (q (q (w 0xf4a3b0ccf30ac9 0x3f521f7c3ef067e 0x6dc53b408d811a 0x1e2e27288728ed3) (w 0x2502188c0490621 0x1e364a2893f0782 0x12821c9c5a50725 0x1e8e6e98d0d0416)) (q (w 0x185e30b84d71835 0x17042e68b210aea 0x1bd45788bb10e8a 0x24e41c989430f1a) (w 0x223419f891505ea 0x2e64774898d10c2 0x1e8c4a088991346 0x23dc0cb820b005a))))))) (q (q (q (q (q (q (w 0x17e42d3894507ea 0x1244708dd31a1a 0x12404e84de85eb 0xbd617a89268727) (w 0x17fa112c0490449 0x1b5c4a044df8092 0x17360508b888aeb 0x1ee41a282f90f4d)) (q (w 0x3aa220bc049082e 0x1822047ce33011e 0x12430245ff8092 0x182602487208c0b) (w 0x1c7236bc0490e45 0x12438f471d8092 0x1b4e02486d28e3f 0x1d12367c0490d9d))) (q (q (w 0x12430347218092 0x1b5602486d48c0f 0x2b62391c0491639 0x1245d147458092) (w 0x1e9e0248ba68f47 0x269a3dac0491085 0x12444c47bb8092 0x1f960248b908f87)) (q (w 0x2e823b1c0490ec5 0x1245f247eb8092 0x20260248ecc8fdb 0x325a405c0491361) (w 0x1246d648118092 0x210e02489a8902f 0x2dea42bc0491731 0x12412848598092)))) (q (q (q (w 0x21ce0248edc84a3 0x36ba43bc0491231 0x12467c487d8092 0x226602488c89113) (w 0x3c1a457c0491dd1 0x12449448b18092 0x3ce02480f2917f 0x7f23b6c0490ed9)) (q (w 0x12409241fd8092 0x1ee602487b8824b 0x1c1a36cc0490db1 0x1241ba47078092) (w 0x11ee024847a86eb 0x72a2d9c0490b65 0x1240ac41cb8092 0x1e6024807882b3))) (q (q (w 0x1aa3e4c0490f91 0x1243e6406b8092 0xbde02482f68f9b 0x1e9218cc0490631) (w 0x12444247a58092 0x217e024885e910b 0x195a460c0491f21 0x1242a846578092)) (q (w 0x115e02484568aa3 0x222a04ac0490129 0x1241a0488b8092 0x1b4602486d08683) (w 0x1c3a381c0490e05 0x25e405c40498092 0x9a435b8e0e8173 0x18f439a470f871e))))) (q (q (q (q (w 0xa343878e41071e 0xd3c07d80f50316 0x2b3207dc353071e 0x16643b0418b8462) (w 0xeec5328d49028e 0x3ec07a846a851b 0xeec678873506b2 0x6e46ff8c5081eb)) (q (w 0x15ac39940fb86fa 0x6e46fe80fa869f 0x3ec2908de90cda 0x3ec08a891481f7) (w 0x4046b040fb9c0a 0x2207dc0fb0372 0x1c2a080c17d1516 0x5f63ab87550d42))) (q (q (w 0xd663b186231dc9 0x11ae01689491296 0x240c47e89ad0da5 0x208c1b382f68c7b) (w 0xd9e44a8789067e 0x1d92350c6451be9 0x3ddc48942438486 0x7e2385c931125e)) (q (w 0x1d8648a870f868a 0x24523b2cb7f1f99 0x208e49e893f1eee 0x2f8a464c3451181) (w 0x213462b48d1883e 0x2bc442a8720909b 0x129c1bb48558dea 0x33c69b4377884a)))) (q (q (q (w 0x108c2c4853f1b2a 0x186c695820306ee 0x8a40d285d90fc2 0x108c2a18184819f) (w 0x1036170840c830b 0x1fb22a1c2351de5 0x2a9c34045898322 0x11f40c947a18f42)) (q (w 0x1b9419688ac88fb 0x197442184d709c6 0x175c5a681ff1276 0x138e01686a30b82) (w 0x138a282c5051951 0x2d3432e85050436 0x138e2f185d70d46 0x1bcc358870f124d))) (q (q (w 0x138c7a68af70d66 0xd1442c893e89c7 0x1adc358890b124e 0x138c333840307da) (w 0x1416045841089c7 0x199e456893d11ee 0xe261c48ed7070d 0xcb6196807d01c1)) (q (w 0x72a351c5710ed5 0x37c43b24417882e 0x1c3e0c881da8d6f 0xb1e46382c71275) (w 0x1d96466821911cd 0x1de4125831b0601 0x374a46ac1e91b36 0x1a1400448d78bae)))))) (q (q (q (q (q (w 0x2436176897911cf 0x1ec31884c71279 0x294c40786430172 0xb444a82c3044a) (w 0x139448586c71d86 0x8c043890f915a 0x28b40528b4b0042 0x1a1c3398b789223)) (q (w 0x203c17f86d3097a 0x183c1618a5310c2 0x1b1c761802d112a 0x27c45684e51216) (w 0x2444004806300c2 0x24460438a2d1696 0x1ea2f2caa50bc9 0x21944594917884e))) (q (q (w 0x9941838e4e90cb 0x9d613a82c29233 0x250a494c4ab15d5 0x1442c249358f1a) (w 0x255652589448b0b 0x224bcc68906b1 0x5540fb49819f0e 0x141618e85049317)) (q (w 0x36d24c6c0fd15e9 0x1c9c2a9499f998a 0x23ec48285710e4f 0x28c4e284d491f7) (w 0x268e079893a9343 0x271427a85370992 0x1ad426a86bf09f2 0xfe407e8cc507f2)))) (q (q (q (w 0xb40bd49a58ab6 0x26a6045817a934f 0x242c46388ad0426 0x46c01689a50d86) (w 0xfe454c814711ee 0x18524d2c0fd0ab6 0x3f400e49ab95d2 0x17641d9401d934a)) (q (w 0x135427a8cb08767 0x6b41d9899f1b6a 0x82c00184850696 0x17403381dc9363) (w 0xb460187ec80bb 0x46c291853500cf 0x121447b8f671362 0x764d280fd003a))) (q (q (w 0xb44d2c2751271 0x157c21385110236 0xb413a401d803a 0x135c13888749363) (w 0xb4307886109ee 0x64410587ec84e3 0x287c77c8cb10c32 0x13ce01684c509e6)) (q (w 0x13542d784791e51 0x9c0ad811b09e6 0x7407e8161003e 0x3ddc45b44f391ee) (w 0x22da454c8a9116a 0x25da4d9c901178e 0x2554493495992b2 0x108c29a8d3692ab))))) (q (q (q (q (w 0x3f476a49b58a46 0x135428785229373 0x34ec4dc89b50b6a 0x1ad4279800302b6) (w 0x3f40b0801f004e 0x3662287c20b003a 0x154c1c58d7d0ae2 0xb0c44a881f0fc6)) (q (w 0x14dc0c784c90746 0x271427a85330a72 0x63a4dac511005a 0x14cc29c89b99d8e) (w 0x1c9e2b587268a67 0x24e4288811b1372 0x5840ad801b0416 0xa5401d49bd81fa))) (q (q (w 0x4440b8803b848e 0xb8c2998425137a 0x36406f8479182a 0x245428789b509aa) (w 0x56c49c811b0416 0x7c013801b0006 0x1ad427980fd02c2 0x1afc01686c31216)) (q (w 0x44401d4295803a 0x11e460a82e3084a 0x271426a80d901be 0x9c001853902e2) (w 0x26e201dc01f0036 0x5c606c80df05c6 0x26d4658858911e5 0x1ad435f84c509ea)))) (q (q (q (w 0xb8e01686c31216 0xec171872702e1 0x24e4288811b005a 0x58400f801b02b6) (w 0x1ad436184f301fa 0x36a01dc295003a 0xf9c6a98d5105ce 0x15c449d417187d6)) (q (w 0x23ba0b8c1711ef2 0x23ec2b8892b082a 0x130c3f9893b161a 0x1ea4012890b02e2) (w 0x207c2a988950f12 0x3cac49c85110586 0x13542da85af08f2 0x1b0c35a86bb0006))) (q (q (w 0x23ec0ac4025805a 0x32c4264819100ce 0x271427a85370a6a 0x5d41188025098a) (w 0x46c016803b02ee 0x9c00d815b0a22 0x13cc07e8161003e 0xa5400e86bf0d6a)) (q (w 0x5ec3338908804b 0x1b0c016890b1d86 0x2bea01dc6bf0d6a 0x15ac321863d0ce2) (w 0x21dc394822510c2 0x13b474d860f11f6 0x94c48188fd114a 0xec479890111fe)))))))) (q (q (q (q (q (q (w 0x1ad44858295004a 0x1aec27986c30d7e 0x74288811b005a 0x257c6cc8076804b) (w 0x19c2e088428077 0xee016890b0076 0x94c033c64315f5 0x3a6c47f82250c46)) (q (w 0xec47988211206 0x240a288c31366 0x1b0c26b89c51216 0xb0c3d48c7109aa) (w 0x144408d802d0d7e 0x1aec2ad801d01fa 0x942af851b0d6a 0x94c03389048077))) (q (q (w 0x23fc5a182250c46 0x23f448189ad1d36 0x19e4798901114a 0x190c4088ccd1175) (w 0x22dc45486230d42 0x94c3e188870a0a 0x5e410b81f280ef 0x1da0acc8b912be)) (q (w 0x22543f18253145e 0x256c10b89a880ef 0x24240bd415b916a 0x56c03b891482c3) (w 0x21843d4806702b2 0x242c35f860f0586 0x1ad401d89a10d86 0x74288811b005a)))) (q (q (q (w 0x9428d855f0ab6 0x230c0b0403b8d76 0x56c0ac814500ee 0x144408d890b0012) (w 0xb0c3d4855b01fa 0x121435f802d0d86 0x9400e86bb0076 0xea46be40678d6a)) (q (w 0x94c37988cf0e62 0x2cdc1c686ef0746 0x11b4321870b068a 0x242c004801b028a) (w 0x221c57086c316b2 0x22543e189150fc6 0x46c0168067138a 0x157c2ad80fd0a22))) (q (q (w 0x146c23c84250b6a 0x1aec01d84850d7e 0x23d200dc025003a 0x19f41a2829f18a2) (w 0x2b1c5708b6b0de2 0x240447f87c30fca 0x16d435f801b11e6 0x1444016803b08de)) (q (w 0x6e35d801d01fa 0xee105805d1ba5 0x17628d81731355 0x7c0ab80290179) (w 0x7407e86c300ba 0x6c012855f0ab6 0x242c35f82708053 0x82c194805c80cf))))) (q (q (q (q (w 0x157c08d80670c3a 0x942ad801b0052 0x17b4043806a80cf 0x6c08d802d00ba) (w 0x3f400e800302ae 0xa42af86bb0d6a 0x1cd432180250ab6 0x82c11b81751d86)) (q (w 0x55c485861d0d6a 0x3f400e80290006 0x19c012855b0036 0x7600d8025150e) (w 0xa400e80b300b9 0x942ad855f0036 0x2184261842a8037 0x13e426b86bb0c1e))) (q (q (w 0x14d429b84ef09ee 0xb4361890b02e6 0x8b44ff8c30803b 0x172012c0fd02ba) (w 0x156c2af861d03f6 0x26aa014c01d0036 0x9405b802710de 0x7400d80fd0052)) (q (w 0x3f46c68614803b 0x21bc00d801d02a6 0x6c00e815301fa 0x14d44518008804b) (w 0x740a7802502e6 0x2f0200ec01b01fa 0x6dc6c740258842 0x6c07e8153090a)))) (q (q (q (w 0x26c2014c01b0ee6 0x7449d405d8236 0x1ae582801a80cf 0x21bc012c0250a45) (w 0x1dc1fb85b280ef 0x19c00e811b005a 0x1ad435f80fd1272 0x2a62033c06b0b6a)) (q (w 0x6c03380fd027a 0x257c18e86aa80cf 0x2574459895b125a 0x22544218a531236) (w 0x135426b89c500d7 0xa400e8c2f004e 0x1afc2de85350b82 0x1b0c016890b0d6a))) (q (q (w 0x3f45ac86bb00ce 0x9e01486c30d76 0x1de03380fd1b1d 0xc431c83410cf1) (w 0x21044ad8d9912be 0x221c4468b6b12ba 0x183c3f2829f1086 0x135462884d70f86)) (q (w 0x7407e80770abe 0x1ad435d85bd0b82 0x1afc01686c31216 0x1aa03bc02900ce) (w 0x157c26a89a109ae 0x1704033801d005a 0x1aa059c0290a6a 0x8ac01682751572)))))) (q (q (q (q (w 0x1dc059893902ba 0x1ad448580270006 0x81435d86c30d7e 0x7407e85110236) (w 0x19c2de85c10052 0x9e00d898d0036 0x6c01381b7185d 0x15ac01283f6804f)) (q (w 0x24e4161881f0aa6 0x1afc0138151027a 0x144408d802d0d6a 0x9600d801d01fa) (w 0x9e213855f1349 0x340a014c5b50409 0x6c05880250416 0x1ae4c6801a80cf))) (q (q (w 0xb4035802709a9 0xa2013c5110236 0x82c00d802709a2 0x19c0044027804a) (w 0x2f044e2402981fa 0x1d94432406789ea 0x15ac1fb806716da 0x54428889390aa6)) (q (w 0xb0c40f8029027a 0x7408d802d16be 0x9c26586b50d7e 0x6e00d80250416) (w 0x353200ec1ad0b7d 0x9643b8895011e 0xc1a013c1270ab9 0xa612283b51d02)))) (q (q (q (w 0x1c2033c5591b49 0x1ea406581f1038a 0x1ffc3c782c30f26 0x14ac369868d0d16) (w 0xca035c31d08ae 0x33400a80e50912 0x59c18081f303e2 0x21b452989c70f2a)) (q (w 0xc74505860700d6 0x1282019c41b080e 0x26bc3b1406b845a 0x1de2ed8c0080e3) (w 0x91a047c80f00e9 0x422014c0290b56 0x182c1ba40b3823a 0x3f3205bc66d005a))) (w 0x5ec6a5108a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(13,14161666199),(14,115462278193291),(18,569514684466248475120794722346),(19,93696215524046854884212761),(20,1121499123834781831),(21,1008920128266493985),(22,63),(23,1504317188130594886),(24,940943844543340039500693594210),(25,18777515898474075305395778156616597514),(27,62871559003791606865297543),(28,6752269527285920596103),(29,67707963380129261694312481),(32,72845750544066088493457553),(33,1121499123834839191),(34,12322785372643845726225),(35,128103306305670),(36,8117089844077798023210),(44,76171514195260712051695783),(46,83018967040070),(50,8633923006042299809964),(51,1035947225468428422),(53,132506251944089),(54,9334894775043940933771),(55,927828394320977935),(56,2940990),(58,428),(59,76473745650166570382098632),(60,455617245100933824002987909146),(61,12322933991431280402446),(64,1117021358502240355),(66,1117019163707097185),(68,12322888955985366491143),(70,100949475365900790123454481),(71,335),(74,3800385095994014294027),(87,2515296122368783587787465577086982),(89,1841989291702673418),(91,126451018448938),(92,91280319496422626523660302),(93,10551803340134145040398),(94,100615985537169),(98,117661637206151),(103,8302012214354667348120),(104,968389382498607239),(105,1135044010866049236),(106,111230030490288337657135151),(118,1139547610023633080),(120,842274846687944858),(121,9150666050926625734753),(122,5132066189152294008878099034480790),(124,129206509035667),(125,118210050777247),(127,1035928528602734689),(128,7932888169051407433874),(130,64987511238522682488291475),(131,123623216840921568749264910),(133,10183021592041931055122),(135,64383048328715367900954771),(138,968376736504078470),(139,995394484165582994),(140,968383331963191431),(146,747786514375157185341655736334),(155,1139513522344231051),(175,123155906756641),(181,75264635318065312367788238),(182,72544183298052623089123494),(185,123709286916303),(190,9335137989766931775669),(191,123709890961623),(193,102816284008587),(194,8154420248466060157078),(196,56826413324833400894414988),(197,61963241226527355190780044),(201,120959836577949),(202,824246153520562329),(206,2139948428184489377798),(209,968376734893449369),(216,842273747041861766),(217,837770147146227847),(223,6863013039924072079495),(229,247715023680618510),(231,139104395993248),(232,557138306314228841378277933192),(233,1053959972227219627),(234,1035945567341592590),(235,121508719665298),(241,14905446625006609326090),(246,117660294701195),(247,10551816850933027127318),(248,10551816850933027127310),(249,10551816850933027094542),(250,86441110967258649601458198),(251,837770147750133895),(252,128658296438834),(254,8855085730906832756774),(255,1974350),(266,12618009843414642122777),(269,123155772473377),(270,136903090692231),(271,128658296061990),(274,508963937866727472),(284,67707963308071667656384545),(285,1062978718434410635),(287,222104838832168),(289,9335174029561080242357),(295,13208413748962376736809),(296,37781108826483329887191071),(300,727942899128487870845396770822),(304,788223404620783751),(307,626464157661498782072014315655),(309,123705729687699),(311,616564265785070719723181252782),(313,123154967150625),(315,842260551761551505),(319,1139534413333717165),(323,1612345298024603689),(325,1013423729169129617),(326,1121514517198987417),(327,69521167673662054769836182),(329,55616380669045303061651592),(332,1040440377990258854),(333,623994626214584615929455706284),(344,108203325476540737525309487),(346,1080981022584717456),(350,1121523313090437255),(352,9335151511563212128465),(355,123155772538913),(361,1974378),(365,1139513521673158810),(366,8892344039765488967711),(367,111230030490288337657126959),(373,1080987069696835665),(378,102265185861665),(379,63777177845810),(381,127558852329543),(387,1121499123901980838),(388,7600900832115712778387),(390,76473561187224485581463763),(392,2914864803867382726673),(396,34155954825249060804501518),(401,4132304886632550826000),(403,98967926202513),(406,72845455256526777952116872),(408,62870636662092568835793031),(410,132506251927705),(411,12618523262569463603279),(416,2515288694123937369229563317796902),(421,113810057953313),(423,1121530463204606041),(426,72845344589573134576918664),(428,486447590540820522),(432,1013431422797611041),(434,9335020891779043483802),(435,3947972561032108744751),(436,510083890325488161882828259462),(438,6936818045461095080070),(439,139102986346675),(440,9187523502580377649304),(441,7969808679346279465096),(442,481939041164967978),(443,4462655062553777987662172801679512),(447,1117024664621359281),(452,6288274916705013683695291581448232),(456,55315034689386229911437448),(457,2914864812663677116442),(458,93694961032858202682998803),(462,716152614832693382),(469,4464512927989814886425),(470,846820507706706249576388157522),(471,3210107309380807507974),(472,4427475311459307946008),(473,1013423726350540953),(478,111063292403859),(480,4612231016111887859772),(481,1892398),(488,1414163272303001642),(489,1414163272303001626),(490,1414163272302936090),(491,1414162721943142426),(492,8486475169637500330190),(496,842260551761535118),(503,1414162722144362522),(507,1117015867252736089),(508,972895730905047175),(516,139102315061402),(517,1139534414675697817),(518,1135011022429913265),(520,463901001410535438),(521,14094123083),(522,10551803340134145040406),(523,2176963524517836308502),(524,123709487816849),(526,36271058496239748084465688),(538,25994783138088232987738118),(540,1013406134097363089),(543,534855083633995103040919691402),(544,1013410532143874201),(545,13577312604388663763017),(547,8855504637148823773366),(549,9335137992516717666508),(550,100065759387671),(555,279801350429790208583092281358),(557,995413729243398294),(558,113643491678320666228826199),(559,126458200178759),(563,1085491219684491424),(564,139104932765884),(565,8634112167667311427626),(573,12987052816778924843040),(574,1058466872469971101),(576,9335106446426457358483),(581,139102651064474),(584,544999334170386520),(585,129207381500043),(586,1630361895557537869),(588,1974318),(589,129206643695786),(590,842273747377578119),(592,132506251952281),(596,15906554061),(597,116010692018355),(598,824256599686324359),(603,118208171581593),(605,1504246261309063238),(606,1504246261309063182),(607,1504246261309030414),(608,1504245711217672206),(609,9335151511563212128460),(611,127558852591782),(612,9187577558973267247304),(614,123709622509772),(615,85221950218374),(621,1837530776011939919),(623,2914864804417272758289),(625,139104395567159),(627,15200626076826045120544),(632,123155504037921),(637,9297870661063897899023),(642,4169428061659701960721),(643,1121530462734835865),(644,8670811987840037240971),(645,1013430876665798801),(649,12987016787981905428497),(650,842273197621764235),(658,1139547061006073941),(662,139101778436253),(664,203426094538802),(669,100950988043956329078448142),(670,1139545411000434848),(673,123709554925713),(674,12322780866295170981919),(676,103367622153040725921095702),(677,9335043406478376927403),(680,123323420671523352985853984),(682,1540279456911376406),(683,1540278906820018198),(692,1040449725516800150),(694,1837521980254511180),(698,13208949747138566045766),(699,37783101264010418793480221),(701,240187269024894923367306575878),(702,131955220553809),(704,1139547610023649488),(706,2454386986278150071790719528525839),(707,132505379938449),(718,1121496924475826326),(719,136903761952921),(721,6774604611388197632482549650612238),(723,139103321661585),(724,792729752825872427),(725,1121499123834757255),(729,46547223119878123004624918),(738,1837521980522823709),(741,4612122911575868964893),(742,61057211016662830317445259),(754,1139526165050114081),(757,1121520016233332893),(759,139100771729565),(760,37480832969660159670714408),(761,1414190210337841178),(762,12987070831177098764368),(763,12987052816778052313120),(764,86871888756769),(765,86441406191725022686732313),(766,76473192180279369501622476),(767,1585320401054597152),(769,66527433523256),(770,1585320401323098144),(771,1585320401323032608),(772,1693419988130136120),(773,15705358435),(774,12987016787981637378080),(775,3383358),(776,91282754466637057448337422),(777,916185044347716560333442605083),(779,62481180285764706409408955042008801321),(784,111061009932371),(786,6936818045462168944774),(790,138548934877277),(797,7708231786073141993233338164142130),(799,837770147146154119),(800,1121520013012082833),(807,9335174029561348718773),(808,309521583996816496009513918526),(809,297137346941367964621597106216),(811,4464634531777159290905),(816,1139547061341659341),(818,9150666052579047956630),(820,10551929455767118389273),(821,131957033476281),(831,7505387898409911734057123105431579),(832,55501070128021961757398629006233034769),(834,87421443252359),(843,61147003124512628533347499552801423432),(845,123709555277984),(846,139104865886413),(847,123708816744587),(848,13208413754460539248678),(849,36574175471427284665614392),(850,824246153520504977),(851,1035946125621125267),(852,4612208498113751253054),(853,91277847448039477437923375),(855,623994324019996175522141126810),(859,968361891486474385),(864,128657626120331),(868,75264487721597472930906256),(870,6125881982250684735367682497757198),(871,1657386792527921232),(872,37782879731931553494065183),(873,1657386792527724592),(874,1657386792259289136),(875,1693419987324829752),(876,2170366398229017461856369264246802),(877,118210990121095),(878,76473192009125538680750227),(880,9335169517714243510426),(884,1022573836776966639199118090262),(897,4612167936026800939039),(898,1053968768856514614),(899,3800425643785434152982),(900,1121515066753458342),(901,886435798775119776134115835951),(902,8006855288231828856971),(903,6936696433976766726171),(907,7708187196958688130282974519984208),(910,1693419988130267224),(911,1693419988130267192),(912,1711436585663037500),(913,29319698144468883111936022),(914,8634067131677480771731),(916,436897547735777312),(917,13355929156955920621615),(919,83566574952471),(923,563016481123303486),(925,1139539913442271447),(926,1116992773346967574),(929,12987016787981905813536),(930,436899747295903776),(931,139103322063002),(932,139103322062875),(933,1035949424760234190),(937,4612122915973915475997),(940,76473708738656327737770163),(942,8486326530506415587462),(943,1121520016703488200),(944,1053968768856653883),(945,3473470),(947,11142761248908380553254),(948,96218006151307),(949,4464621029226359275576),(950,463901001343385614),(951,4169401058206027333664),(952,213856219643910),(953,100615985488010),(954,216055242899462),(955,218254266155014),(956,213308745809960),(957,222652312666118),(958,224851335921670),(959,224853617901608),(960,8486470661088258408595),(961,3099395317538511470598),(962,17833685210871661313736710),(963,9187559539076192723097),(964,3547451),(965,34155954825249060334985233),(966,9298240005711164063804),(968,9335151511563211866284),(969,3514641),(972,87421711753366),(973,103366957998188231465033759),(975,416),(976,8377170021387825808525540441972753),(977,279253966913945622),(978,14020088509751536082989),(979,4464503913093844582425),(980,3514655),(981,11437373169657520111647),(983,3318049),(984,216057524879400),(985,218256548134952),(986,396364600662482975),(987,3186983),(988,32439284351002),(989,544999332492329016),(991,162179173138438),(992,3350823),(993,3440702),(994,3350827),(995,132506252378321),(996,623986463087249792682428973088),(997,235303877877822),(998,70730646958593210692648998),(999,1053955575053140115),(1000,720663361889640587),(1002,7933032281490435760271),(1003,17531416866987303042629638),(1004,123709555318944),(1005,65289410557456870878118033),(1006,3099395317540793450536),(1007,963870386419859479),(1008,1013430875927601309),(1009,3547447),(1011,123709823721632),(1012,15101305032),(1013,32438948806682),(1014,279240771163602966),(1015,13208332681418425950255),(1017,136355885244595),(1018,3318109),(1019,1139513521471742109),(1020,1824026575072108616),(1021,10551929453568162258970),(1022,86441110967250403264217105),(1023,224306009833544),(1024,15052930516600733884422),(1027,1139513522008613021),(1028,3383355),(1029,481941789675601958),(1030,3481935),(1031,3514703),(1032,63778251751486),(1035,13577312602188029493265),(1036,623988277582909994478114914452),(1037,3449175),(1038,100617193595030),(1039,3514711),(1041,13208922725544895512623),(1043,4575211411229903487004),(1044,34155733486843123370377230),(1046,111227595520068409375907920),(1048,37783101309056311812931632),(1049,626470203729578013599028363408),(1050,842258351462817825),(1051,64986551913254707258335368),(1052,64987289796530653948436616),(1053,74960116147105199498666038),(1054,12618036865563303231567),(1055,56825306493165181198278796),(1056,1053968771675086944),(1057,436899746759032864),(1060,8633913996085943459883),(1061,15053083657681976754216),(1062,120960843432138),(1063,1121520014622720153),(1064,123707608793245),(1065,15100747921),(1066,940872213253296423671303733276),(1067,32989308665882),(1068,481918149437308975),(1070,132503232192657),(1071,299615645461887276137289482254),(1073,113810125013131),(1075,3481969),(1076,3481963),(1077,1139513522210095274),(1080,927837191353401366),(1081,481941789944037418),(1082,13577920662914648899632),(1083,279249568330498086),(1084,108203325476540737525571663),(1086,355810211233259542),(1087,126455515504777),(1089,8264857502583775559738),(1090,510086307623423279368828608538),(1091,3449191),(1092,32989308600346),(1093,481918149437284378),(1095,563016480049315900),(1096,86445796845599329597259807),(1097,4169401060405654708286),(1099,432),(1100,871584749913088801011032358944),(1101,13577348635934797389872),(1102,36573880323514957748928556),(1103,1035943925054292115),(1104,1013424278790725789),(1107,1932087675817869326),(1111,32989308706842),(1112,4169432578454475628561),(1119,510087517066062468189822115862),(1120,481917599077490714),(1124,481917599413035034),(1125,4464548965584470523936),(1128,1117015867454496920),(1130,411079875843579710348956097276906538459146),(1131,1139532212364083233),(1133,950361788238839958),(1134,6369256027706776000641441565368346),(1138,8523224525001234464906),(1139,716156463190515850),(1158,48060446690969484299477039),(1159,59848248285538505636569102),(1160,87420973473905),(1163,12323321319691535917070),(1164,1121523313157791913),(1172,70729761325768275297255562),(1178,9298276037814301212732),(1191,117661301694603),(1194,138550948626493),(1196,9298276029016866521177),(1212,4612194984016065577002),(1213,12322934001327489499206),(1214,14832836817),(1215,1053958323832209555),(1216,6752228994339048661130),(1217,1013431426556256402),(1218,136904298930380),(1219,9150621011627119288416),(1220,9150621011629736509529),(1221,968376186748395655),(1223,1013428127350177942),(1224,9150593986187708997784),(1225,119311441690777),(1226,1121530462131003561),(1227,118761349890134),(1228,945838393240854617),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1231,67707483562114764608946209),(1232,7822351843439678726283),(1233,9150666050929377599622),(1235,17594266599438),(1239,3481959),(1240,47834259308566),(1243,86871888371745),(1245,119311240405195),(1247,1013397337668722827),(1250,116562259992721),(1251,3547423),(1262,11142315338119512449038),(1263,968374535870169230),(1264,14020088512500382261301),(1265,118211527385238),(1267,7933045820878834753671),(1269,1040450275608158358),(1273,88521223381088),(1274,14832074848),(1275,8117535782360900034694),(1276,123705796829338),(1281,69521352163620791612858502),(1282,968361891486449817),(1285,12987016787981636993041),(1287,3514721),(1289,3449143),(1291,10537361542),(1292,3416379),(1293,8264992611671437213754),(1294,10551929453568162258958),(1295,123709890896079),(1299,120960037904523),(1300,139102114128026),(1301,3481903),(1304,139103993176218),(1305,1695790),(1306,639022),(1308,139104597319868),(1310,136905573990569),(1311,10671579270),(1319,120960708993171),(1321,3547439),(1324,1040432131183337622),(1327,1116992771535577142),(1329,3416445),(1331,1396148323769171990),(1334,86441406115155582617075737),(1337,213310893555784),(1338,120960171851915),(1341,720663362091032723),(1342,1040449725651321031),(1346,102815008735374),(1347,1013428127820030159),(1348,118208171499662),(1350,842269348257251467),(1354,563016479780880440),(1359,118208238706835),(1360,100616052662419),(1361,129205167022126),(1362,139103322128538),(1367,9335174030110500782264),(1372,932356183070220359),(1373,117661637238923),(1375,100949475365906288218857546),(1378,13208413754460270542886),(1379,1053929181136314398),(1383,134702658117778),(1386,842274297670213779),(1389,4612194984014522073136),(1390,13557252179),(1391,846779546498138282),(1392,3449203),(1393,6494024117452704669832),(1397,1053957775351300234),(1398,2103172047373022330904),(1400,1711436585998450748),(1401,1121520016703504534),(1404,118211661627592),(1406,1053963273178300620),(1407,65289669010057027776749704),(1409,118208171532426),(1414,8633918497494601515146),(1416,1918659564040838266886),(1417,32340684347767820887670790),(1419,13356005721448725102666),(1420,3416435),(1421,8634044613675988443274),(1425,91277847263391892178780174),(1426,76171514195260714602135752),(1428,136351858401432),(1429,16912425077),(1431,1666400589724663858),(1434,9298167931629888307354),(1435,1396148323836420118),(1436,102261762416683),(1437,120960373448863),(1442,129758144315562),(1444,1139543212648267957),(1445,96217938935951),(1446,16980353224),(1448,127557845360757),(1449,118211057508499),(1450,136355885293748),(1451,7969930299079226622057),(1454,115462613713035),(1455,87971601817742),(1457,123709018054801),(1458,136355885252797),(1459,1139547061006074068),(1461,3416427),(1463,134704537428114),(1465,716156463526002822),(1470,102816283967647),(1471,968361891486376071),(1473,13577312604388730871887),(1474,1925198),(1477,136351656902713),(1481,1058469622054576282),(1483,100616656593031),(1487,1013428127551529110),(1490,13577366650333239574576),(1496,129207717511373),(1497,123709823778849),(1499,8486475169637500305608),(1500,1121520017039089872),(1503,130307229155533),(1505,13208413754460270772294),(1508,1080992019110232231),(1510,891425031574052344718489616454),(1511,115462278439051),(1512,11437373169657520209951),(1514,995411526864330902),(1515,86441110967250403264249873),(1516,827009236169709322316370542671),(1519,13651581491133874642994),(1525,203426093613138),(1528,200666509836360),(1529,64684246680382504472526987),(1530,120959836577951),(1532,87971601694743),(1534,4612194984016132833342),(1537,14765604891),(1538,14764564507),(1541,118207567044691),(1542,1139547610761617589),(1543,118211594018951),(1545,207997805689110650529914150922),(1547,8154397743114857177230),(1548,1139547061006074073),(1550,14020088512500718198876),(1552,972895730301067417),(1554,1504253408134668358),(1555,123624987840968476690931730),(1556,130305953980587),(1558,1139547061006074067),(1561,1013430876934234265),(1562,990910129078771846),(1563,100957481266335730660638790),(1564,118207567044679),(1565,1630361895557636173),(1566,198465338834984),(1567,102815075917974),(1568,129207381745803),(1571,76473192009122789901680778),(1576,842273197286178962),(1579,120960642089162),(1580,828762947488833683),(1582,1085481871217631337),(1584,13577366650333038387277),(1585,1085491220020125856),(1587,123709823328401),(1588,1053957225595887754),(1589,14765211723),(1590,8634040110076361064586),(1593,14832697501),(1594,1040450275608092807),(1597,837770147146154130),(1598,1040433780786192519),(1599,1121523315238314134),(1600,1540278906014392339),(1601,136903762043084),(1602,1040450275608289415),(1603,12322934001327489499150),(1604,1135044010866090200),(1605,1135044011470029001),(1608,1139544860908806325),(1609,138555176919241),(1610,6937411060435448559937603200712735),(1612,954879131560116373),(1613,842273746773524627),(1614,968376736504135827),(1615,16443482301),(1616,1121523865061089449),(1618,65288746528717261354746001),(1619,76171514195260714266558664),(1621,12617969311018801094687),(1622,10551785325185745502233),(1623,15906521293),(1624,114912522731674),(1625,1121530462130856089),(1628,932332544577454225),(1632,932332544376094855),(1635,112443752373287389384835154),(1640,111064097464474),(1641,1666400588180938805),(1642,9335169523212338495688),(1643,968387730009702535),(1644,9150634522432981614804),(1645,118761685377159),(1646,1053955573241077907),(1647,64986515037783707731812496),(1648,13355924648406880313355),(1650,1121523315305160857),(1651,76473708756678421285077164),(1653,824246703410593939),(1655,139103321948277),(1663,1121520016837714127),(1666,87971601719435),(1669,14905478146905801613352),(1670,86871888822305),(1671,7932924208295196278922),(1672,824246703410585742),(1674,1842004685268148230),(1675,123709890822301),(1676,13429788193594314203180),(1677,115462278439071),(1678,102816485294234),(1679,139100771664029),(1682,87421443268750),(1688,1013430876330262673),(1689,13355929156954645700650),(1695,139102315413658),(1697,118209782145162),(1704,1135011021960085660),(1707,98416425255046),(1712,842273197621723275),(1715,1396148323836420134),(1717,1135039063399309484),(1718,115462613713039),(1719,968376734960574611),(1720,69520097640890996886749318),(1721,31131758528153741401669642),(1727,128107534688406),(1729,69520097640890996886749327),(1730,118761685704851),(1731,1666430276807368786),(1732,116009148244110),(1733,139101778190490),(1735,117661301424274),(1736,9298240005718076661856),(1738,963870386017198219),(1740,8486511180284925698087),(1741,1751930493697449994),(1745,851282596503937190),(1748,12322888959833724805134),(1753,968374537145409671),(1754,123155906691105),(1755,129207717437594),(1756,1013412731167154326),(1761,13577731441903123890273),(1762,113260301246479),(1764,824256600088977543),(1765,17531121683048928624328710),(1766,788217906391621767),(1767,87971601784979),(1769,123155906789409),(1771,56826413423925238221193362),(1772,1135035757280157795),(1773,842269349062525062),(1776,76473708756678421285077169),(1781,968361341395034254),(1783,1013425378637856907),(1785,100616522227758),(1786,1612347497450889254),(1793,96217066512527),(1795,6494042137350181625991),(1796,123709286916241),(1798,9187577558973266985127),(1800,76171514195260712118804647),(1803,8855364983771751915550),(1804,1085491220020134100),(1809,139104060145757),(1812,8597218685024632193230),(1814,837770698043064486),(1817,8486322008206566809616),(1819,1013428127618662560),(1820,7600878300365559554063),(1821,113810192195723),(1822,8486511142352177471567),(1824,69520097645399546329940136),(1826,824246703410618515),(1828,117658080133195),(1830,824246703410593945),(1832,1612380483001057383),(1833,6789226074074862731402),(1842,1040450275608043655),(1843,8633859946850014077069),(1849,842273747646120104),(1850,138554908500148),(1851,1135039055613829232),(1854,1013428127618302105),(1855,13872496542763753201720),(1857,10403111055),(1858,1053955572838252627),(1859,896344759624742151614636867626),(1861,76473708756678421285118124),(1863,101167351849095),(1864,136903225057464),(1868,100949475365906288218857486),(1871,8523238036351483216022),(1872,968375087236694151),(1873,8486430102296889712670),(1875,1013431426623340704),(1877,828762948898177171),(1881,1013428676904345745),(1882,233104854622267),(1883,100949106358957323512569887),(1885,10551803352778528759833),(1889,131951059410991),(1892,37783101309046415067316241),(1896,1837537373954220104),(1900,15089702393262884872232),(1901,1842038771873669164),(1905,837770698042949779),(1907,129207381909651),(1909,1751932692720738310),(1914,1013428677642551441),(1915,1121520016233693344),(1919,626472924403049032116258603184),(1920,162181455118376),(1925,891425031574052344718489354278),(1927,1823983689688825871),(1937,837770698043023529),(1938,1010267275345448851108805279782),(1939,103916131229862),(1945,86441406191729420733243409),(1948,842273747042107549),(1949,66497856833793073716871316),(1953,94909975052706117683920943),(1955,12322785372643577421855),(1959,113259361722383),(1964,8855486620552029077654),(1965,76472675437228434505547921),(1969,7859033637662647066764),(1973,103916399558813),(1974,28110587807869520008265734),(1978,98967926169768),(1979,13208350699117684908079),(1981,4464548965584940433470),(1982,66801158213357756927279240),(1984,4482848325663525781442146834940040),(1985,8855148809893817745441),(1987,824246703410520199),(1994,9298240005716868702286),(1997,69521020050158875686846614),(2004,79172421165135),(2007,114852565094405883485233181),(2009,932332544376094859),(2011,86871619936289),(2021,8523224525001301680266),(2022,716158662213771398),(2023,123709554950301),(2027,139103322112160),(2028,842273747645841542),(2029,103366643679391),(2034,11585118260681968443421),(2035,15975362285431414972430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233447e81210fd9 0x49e1928e068213 0x1aba0acc5d90c3d 0x56e15f84870d62) (w 0x58628d874b0b75 0x5440b3c0a50411 0x38220bac1b902e3 0x147408741778a36)) (q (w 0x5e62c18744821f 0x231c456821311ed 0x14352836882f7 0x67e0a4819f000e) (w 0x192c319844f0e39 0x7ee0348d8e838b 0x2d9a109c3b91e45 0x1c431a42179852))) (q (q (w 0x1ea403a4071805a 0x9d6016860e84e3 0x21aa14ac02d0e51 0x3d1a161c2471ce6) (w 0x214c45c408f811e 0x3e0c108820f12be 0x1e8a107c8ed1206 0xb42e542e3805a)) (q (w 0xc76311896c85cf 0xc9652c859d01e5 0x9a194c02d0e89 0x5ca013c02d04a6) (w 0xda630e86190bce 0x186a1d4c2330765 0xc021d9ce370bd2 0xb417f4301805a)))) (q (q (q (w 0xbf601682fc85ff 0x7ba181c02d0605 0xb40f941ef805a 0x7c601681f083e7) (w 0xe1a1c5c02d0715 0xb41c64387805a 0x101e0168a6c871b 0x1e9a20dc02d1529)) (q (w 0xb43dd442b805a 0x11e6016889288db 0x1d8a244c02d0f85 0xb43f644c5805a) (w 0x13460168bd68997 0x202a277c02d17f9 0xb440844f3805a 0x13de016884289eb))) (q (q (w 0x3b2227cc02d111d 0xb4465450f805a 0x14ce0168ada8a3b 0x21ca26fc02d09bd) (w 0xb443b4537805a 0x1566016876a8aa7 0x19422aec02d0d51 0xb4458455f805a)) (q (w 0x16be01687528b13 0x1ff22e5c02d0edd 0xb47bd45db805a 0x17a601686cc8bcf) (w 0x1cda188c02d0621 0xb438345ed805a 0xdd601683748c1f 0x16ca30fc02d0f95))))) (q (q (q (q (w 0xb403c45b3805a 0x18e601687c880f3 0xbda31ec02d0f99 0xb418c42f7805a) (w 0x192e01688848633 0x195a328c02d0dd1 0xb41ca4657805a 0x8960168224872b)) (q (w 0x20c22bbc02d0aed 0xb41a04667805a 0xe4e01683928683 0x2e2024c02d0091) (w 0xb42d140b9805a 0x19c601686808b47 0xf0233ec02d0f19 0xb401243c1805a))) (q (q (w 0x1a0601686a2804b 0x25e2351c02d0f41 0xb40fa46a9805a 0xd66016835883eb) (w 0xd9a357c02d1645 0xb446a4367805a 0x1ba601689348d9b 0x4221c4c02d0711)) (q (w 0xb40bc4109805a 0x34606889e6805b 0x18fa0bcc1e70695 0x79c45f41bf837e) (w 0x218c00d85be8697 0x1c1e24281b70c7f 0x23dc49d808b0065 0x2ea019c8ad127e)))) (q (q (q (w 0x9c649388e104e2 0xb766da82dd0bf1 0x24f2393c249043d 0xaa435487298d7e) (w 0x25044938945127e 0x1aec35a86c31216 0x12140038d8e8e6f 0x16fc00d8d708e8b)) (q (w 0x1d2e24280070006 0x17a604380a30bd1 0x22b401984ed1275 0x36d4019c9411216) (w 0x2c944d147538096 0x1d4c4d0843700ce 0x1fa23a9c6bf0006 0x1ad43a94763973e))) (q (q (w 0x189c0ad851b0e0e 0x2f3c00d87630d7e 0x2aec0de84850b7a 0x268a0adc6c30e6e) (w 0x175c35a85671906 0x16f400d83650d7e 0x6f45e78a290916 0x56c24280031576)) (q (w 0xd9435f874a86cb 0x305c23085608917 0x11862d88b4d086e 0x1afc00380031ae1) (w 0x12142db801b06ca 0x46c0f788f68ac3 0x1afc03a8d710f52 0x6440d6856111ae)))))) (q (q (q (q (q (w 0x1c1c00380030916 0x56e361836502b6 0x7be49388af1229 0xd9624285d30b79) (w 0x26c447b81331229 0x6c43187631272 0x109c2df85bd0a22 0x12141b2817309aa)) (q (w 0x12c019417382b6 0x1b0c35d817304e6 0xce35a84850c7e 0x19c59289550dd1) (w 0x31cc5a686bf1342 0x12140018a750a6a 0x2d7435d80330d6a 0x2d442ae894082e7))) (q (q (w 0x19942e08945127e 0x2d3426a8067164a 0x2aec2de8cb10d7e 0xc5ae801b02e6) (w 0x19e35d86b5090a 0x10844d084371b1d 0xcc242800700ce 0x1c001899e8067)) (q (w 0x186a033c0330162 0x19c1b085b9150e 0x28c242820b0e8a 0x29d2033c0330162) (w 0x12142df80071306 0x16fc00d87628147 0x28e2428a750146 0x15ac2f483291b31)))) (q (q (q (w 0x1ad4269856718a2 0x225c5298061000e 0x16f42e086bf0d76 0xcc361890b02b6) (w 0x6c24280a300ce 0x1c6c784850b7e 0xb9c483401b890a 0x11d2019c8fd11b2)) (q (w 0x1cac1ba88050d16 0x248442489130efa 0x4cc0958705123e 0x1d5a033c79f16d6) (w 0x249434383ed08c2 0x2374489872b07aa 0x644382891f1092 0x225c3c4805f035a))) (q (q (w 0x6c0de879f16d6 0x1b0c48586bb02b6 0x191c40084f28147 0x24bc38582530efa) (w 0x24fc058c8c91266 0x19c49c80a30252 0x1ea444381f1001e 0x12c403a84890996)) (q (w 0x1b0c48581910096 0x6c0de86bb0d6a 0x232447a406782b6 0x24b2051c8f31202) (w 0x84445588c510a6 0x72c46f808b041a 0x245449c8133082e 0x242c0c880a300ce))))) (q (q (q (q (w 0x6b40db815b0d86 0x22e00d81bd0d76 0x2c40b9c3470719 0x24bc498809704a6) (w 0x225c3f184170396 0x1b32106c489110e 0x24c4475831707de 0x4bc0f480b1024a)) (q (w 0x22c2a3820d0252 0x12245298789110e 0x19c48a820f112e 0x12c435d86b50146) (w 0x1b0c485815b0096 0x6dc0de81ad0322 0x394200dc6bf0036 0x12e39a8ee30c86))) (q (q (w 0x17fc4cd8651105d 0x22e61c84be80cf 0x28e6fa89af0989 0x15346138c250ad9) (w 0x23445640b1825a 0x23649e894111ee 0x20fa096c47319c1 0x24fa0adc3270222)) (q (w 0x167c0c7420d9672 0x1cc004418f877e 0x3edc10580dd0662 0x18046da8e03136e) (w 0x3763008db50b0e 0xd62107c11b0719 0x229c03a42118682 0x1f8c44b4331885a)))) (q (q (q (w 0xd9631786ec86c3 0x136425e848f09ed 0xa621eac075101e 0x4743bd426584ca) (w 0x51401a8372823b 0xfbe27c89428533 0xe2a06ec32b01b9 0xd846b3432b84a6)) (q (w 0x359c0b2838c86c3 0x1f440044165868a 0xf1c6b78883082f 0xa9c3c2443796fe) (w 0x1e241e988890542 0x86447842a7912e 0x86445d43d3917a 0x36641c5446191de))) (q (q (w 0x12162c98fce88eb 0xbda1b0c25306c1 0x3f9c44b448b868a 0x74225ec95d125a) (w 0x5443cc41d18b26 0x86a269c0a50436 0x6405281d10f32 0x74610581510406)) (q (w 0x7441b9859309a5 0x6600c81510416 0x37e06f84a701ad 0x5441058019040d) (w 0x74610582068033 0x190c5c586031285 0x8427884c70b22 0x15ac00c81d1014a))))))) (q (q (q (q (q (q (w 0x7460a8844518ea 0x80c1d083db1fb5 0x82c0e8826d18fa 0x2f5430c41d182a2) (w 0x186a269c1510ac6 0x3b0c17f829f0936 0x225c529817f18c6 0x13c426680870416)) (q (w 0x49446d80d082ff 0x242c010808702a2 0x318c7618c3f016a 0x294c2c781510fd2) (w 0x2d4485817f112e 0x13c4105802309a6 0x660e88019014a 0x2d6456821911c1))) (q (q (w 0x5441058019040d 0x374c36d8c728033 0x82c753801902be 0x38f20bfcbb301a3) (w 0x12bc34386d31136 0x8460784c70b6a 0xe4412341d18046 0x2504358832f024a)) (q (w 0x840a284c703a2 0xb9413a88610046 0x294c60785b5095e 0x250c0548937112e) (w 0x29c48581af0b32 0x34406c8087062a 0x374c4c9807f01c2 0x36d40af80350416)))) (q (q (q (w 0xdfa011c01902fe 0x16d425780230dc6 0x3842cc80d1181e 0x374c4c9807f01b2) (w 0x36d40af80350416 0x19f2011c01902fe 0x646e9847d080a 0x321c4a0412587da)) (q (w 0x203c66884bd08de 0x49420680751462 0x4441708247065e 0x24dc011818b03c2) (w 0x29c05483151216 0x1fc06c80e1010e 0x16642cb89931286 0xd46e980d10416))) (q (q (w 0x640bf815f1b6a 0x91c21e8afe8047 0x29e03f807d084a 0x44c0538cdb01b1) (w 0x8c14c8187031a 0x374c6da8145006a 0x64105817f02be 0x29e20c817a8047)) (q (w 0x345c30c40a99a1a 0x5ec6da85f90b26 0x8c23280190416 0x57c20c8d0c81a3) (w 0x34600c80d1006a 0x1214092c0190151 0x45c30c417f8416 0x164c1b9818702fe))))) (q (q (q (q (w 0x141058125028a 0x126c49f411781a2 0x135c3ab89450a66 0xb847ba8315094a) (w 0xa640c68291048e 0x336c36d842501be 0x61c08985871282 0x374c0af80d1028a)) (q (w 0x45c1058db50046 0x1b6c21285e10032 0x82c0a281870226 0x45c6e9815f01a2) (w 0x25f42db40d18032 0x57c068858d1376 0x37e00c8023022e 0x2514092c55f1275))) (q (q (w 0x24dc2cc89430ad6 0x16342c38941138a 0x45c6da815f01a2 0x24fa0a2c0190046) (w 0x24f41e0817f8d72 0x25f43a88945028a 0x264c25285991286 0x3442c685871282)) (q (w 0x45c0118db502be 0x16645b283ed0032 0x45c0af80d10b1a 0x26ec0c941458032) (w 0x374c011897d0b1a 0x6408b815f01a2 0x24542458926830f 0x131c06f826d0a22)))) (q (q (q (w 0x1c7449e8643088a 0x251444086f5024a 0x61c5aa875b04ea 0x25040a281e50222) (w 0x271425384a5126e 0x16344c989430b0e 0x3442b5897d0b32 0x45c0af8dd31b6a)) (q (w 0x6610580190046 0x24fc0f083ed0781 0x82c0398493035a 0x30d2011cdb51ba6) (w 0x24f2068cdd30032 0x10444ee80df82fe 0x3844858087062a 0x82c2c380dd01b2))) (q (q (w 0x374c00c800900e6 0x3766da815f007e 0x12fc36a842716ad 0x3640708087062a) (w 0x104433380de822f 0x159c177820e81bf 0x37a092c8f704a2 0x1f8c49b81251b8a)) (q (w 0xfb40ad40df912e 0x173414f8ae307a2 0x45c22c80df1216 0x1e2406e894109c2) (w 0x225c430880f14a6 0xd1449d880900ea 0x2403989270416 0x57c01f8dd30032)))))) (q (q (q (q (q (w 0x242a06ec9371b6a 0xc545a280f3097a 0xb9419680870142 0xeec06c80e105b2) (w 0x6344f182470876 0x51c1c88ca50ace 0x177410580dd122a 0xfc03985e11326)) (q (w 0x6c6da815f18e6 0x6400481ad01a2 0x264c3ed40a19ba6 0x28409d810d18e6) (w 0x374c0af80d10bc2 0x17944a240a19b6a 0x374c29081a901a3 0x6b46c5894481bb))) (q (q (w 0x6405080dd0012 0xa240b640a19ba6 0x161c2318459064e 0x91c01f80d901ae) (w 0x4440898f5b084a 0x6b4243806308fe 0x178c039803b0036 0x82c06e89450012)) (q (w 0x36d46e9815f0032 0x14cc4a0403b8142 0x35c26b8587062a 0x24fc212803f01b2) (w 0x121c031847f1ec6 0x374c0af820b00e6 0xfc41c40d79b6a 0x206206ec5e118e6)))) (q (q (q (w 0x41406e81df06d6 0x35c004810d0a42 0x374c0af80190416 0xec50b87391b6a) (w 0xee00c8dd30142 0x176410585930c31 0x28601d80a70076 0x29e68688530bf1)) (q (w 0x186201dc03b0142 0x1182050c5d9019e 0x382436483d309f2 0x17042e98467143e) (w 0x82c30c87d90c3a 0x37bc00440cf918e 0x2a7c00c80cf099a 0x5040a980a1154a))) (q (q (w 0x2844aa820b0406 0x2a94101814102a6 0x28600c8a3f0416 0x22b2067c019147d) (w 0x281446382191a0a 0x2a7c00c88e10012 0xddc45040d78416 0x35c50285d90fc2)) (q (w 0x82c050851b019e 0x2a7c00c80088143 0x13c2067c03b0416 0x33c25b820b1a0a) (w 0x802067c03b0142 0xb1c10d8141073a 0x82c54f8019019e 0xec51f803b0142))))) (q (q (q (q (w 0x2554457403b8032 0x2d605a88c68143 0x39f2067c3131215 0x104448540d78416) (w 0x36418a8327010e 0x1cc088816f01c2 0x384148818c81bb 0xff40ed40df807a)) (q (w 0x3ce46eb40e18222 0x62400481ab056e 0x914120807d0802 0x57c01d80190416) (w 0x3df203ecdb51ba6 0x375c0a38ca5103a 0x82c01d80e103c2 0xcbc1aa4105807a))) (q (q (w 0x57c0d5870c822f 0x1e7a092cdd30076 0x8ec343872114c6 0x51637a83c1127e) (w 0x25040a28a3d1285 0x91c0af803d022e 0x82c6e98db500fa 0x5160a38ca4822f)) (q (w 0x25142118713022d 0x1c4c0898238822f 0x374c202815f193e 0x63c2e083ee828f) (w 0x57c01e820b0472 0x37449e415b9b6a 0x245422c843b01be 0x5140ad8113084a)))) (q (q (q (w 0x10140928117128a 0x1f4123810507da 0x6ac0708db5000e 0x82c01d815f1ba6) (w 0x8e011894081bb 0x250c1df86630e65 0x109406e80410046 0x51c0ad811303ae)) (q (w 0x10144a28125022e 0x1c6da810507da 0x374c0d580e1048e 0x1f4105803b02be) (w 0x14cc29689448047 0x250426b8dd30076 0x24fc06c8315065e 0xafc034806115c6))) (q (q (w 0x384123803d0046 0x57c01d820b0356 0x8e03e8db51ba6 0xf441b82911f01) (w 0x43407081dd048e 0x8c00481a70276 0x57c01d80190416 0x8e03e8db51ba6)) (q (w 0x10941238351021d 0x4ec08687db007a 0x244c98839034e 0x1f4011807300fe) (w 0x82c0af8dd31b6a 0x3822011c03b0032 0x58c054403d830a 0x35c46340418046)))))))) (q (q (q (q (q (q (q (w 0x1fa203ec0230082 0x319c011807d0a06 0x1060118041118e 0x8c02088510bf1) (w 0x22011c20b0076 0x82c01d80231ade 0x214405a40418032 0x6d44df82030282)) (q (w 0x82c01d80230082 0x10dc41a82028083 0x82c163821b0282 0x10401d80230032) (w 0x68c35b84f08033 0xec01180410032 0x89c35b40198416 0x15f404585ca8047))) (q (q (w 0x203c00c893b126e 0xa5c1b8403b80ea 0x11da020c0470e6a 0x159203ec7771006) (w 0x345203fc5210296 0x4c279408b8132 0x1541ba40a98022 0x9f417e40d780a6)) (q (w 0xacc48540dd8506 0x38635e890a81bf 0x24c0f880550661 0x309426e883d075e) (w 0x4c44e3881b101a 0x12242628329052a 0x416216860f112e 0x1dd4049819b0395)))) (q (q (q (w 0xe341d3825b0f7a 0x225c3f18345166e 0x44e0998a66821f 0x13842168c251929) (w 0x3ccc45a41178e86 0x172c4b34125923a 0x304c6d4413b9292 0x45c6128c8108e6)) (q (w 0x1d0c2168abf09c2 0x5162758294822f 0x25044568917121d 0xc041248075101e) (w 0x225c529890b1d86 0xce70b8032828f 0xf0a0adc667126d 0x366c3bc416d8726))) (q (q (w 0x5fe3bf856c82df 0x61626c85c70c0d 0x175c4fa895515e1 0x61e30085c10bb2) (w 0x9720c4c5a71159 0x1abc13d80150f7e 0x21f40cd819913ba 0xdf41e1816d1b8a)) (q (w 0x294c49b862b03ce 0x15e42a84015912e 0x5b60c285f70ffe 0x1c7c6b382810711) (w 0x1b440b687c11db6 0x62e1a286f50f4a 0x2ec20a80931b35 0xf0a0c7c82714e6))))) (q (q (q (q (w 0x15e40c783d51b8a 0x1acc4a085cb0e86 0x17dc00a89150316 0x250c493862b03ce) (w 0x20bc49b893b127e 0x1ea413a888d1102 0x1ae42448a1300ea 0x1b440c880d08317)) (q (w 0x145c217810f1192 0x4cc65587b50a22 0x1d440f81e7068a 0x3c02068c0191272) (w 0x10bc1d7825d06ce 0xc5c23884730852 0x321c357808f0636 0x37144a0857d13ba))) (q (q (w 0x15c406883c30d66 0x294c0c580191272 0x24dc03a8897101e 0x249c4a1893f1276) (w 0x1afc35c862b03ce 0x43e09781f281a3 0x22e4d3808b0995 0x22c09781290ef9)) (q (w 0xd2c20c806e8317 0x1d43d481e703e6 0x249c00a893e8333 0xb047eb40158d72) (w 0x68e2eb81cf0a7a 0x27e442681ad18d1 0x69e2ec861b0c32 0x34435c81e705ea)))) (q (q (q (w 0x1afc00a80190416 0x6a6397873c802b 0x134446382371159 0x24520d5c1971d76) (w 0x8cc47041a98352 0x11419041ab8356 0x1f4c2e786d3091e 0x3b6c3d9882b09b6)) (q (w 0x15ac4cb4045874e 0x2cdc20d8bd10236 0xfcc2938511008a 0x30747f28b2f07e2) (w 0x251437487030d12 0xd140d481ab0346 0x250c49380d10c02 0x218448a8937127e))) (q (q (w 0x203c3d48275111a 0x12245708a1300ea 0x5435c88970f12 0x2382022c6b31282) (w 0x1afc02241a9882a 0x441e681ca808b 0x1edc247825b0cf6 0x20ac08987790b9e)) (q (w 0x3b6c50983a70a4e 0xb8c2ae82f710d2 0x1a241f883f30912 0x70437a87031d6a) (w 0x25144a086e9068a 0x249c4a1893f05ea 0x18ac0f381a30d66 0x82c06886010d72)))))) (q (q (q (q (q (w 0x245400c89390266 0x5ea008c015008a 0x5610583a91a62 0x122022c1f71215) (w 0x16a448540498de6 0x68e288861281a3 0x3ca0d5c98b01fd 0x15fc34b41b59316)) (q (w 0x1a5a0e5c8610af2 0x172c3a185f70af2 0x41449c41cf89c2 0xa94348867883a3) (w 0x76e2218ed083af 0x2bf20eec56b0a85 0x79634e85d70896 0x81e24a868b0d9d))) (q (q (w 0xf340d584071271 0x83e39583591216 0x30ec10782d70be1 0x249c4638b8b005a) (w 0x2dac03a87a91286 0x122444382870f3e 0x83e1b18011127a 0xb34265816f15d9)) (q (w 0x19dc1ac8057079a 0xd8c2448887050e 0x125424b851c8433 0x58c10c82d70be2) (w 0x250c4938363041e 0x221c143879f16d6 0x83e008893d0912 0x1b0c0d581d1126d)))) (q (q (q (w 0x301405b41d1927a 0x242c154888b044f 0x160c01685c103a2 0x249c00888c71716) (w 0x1d82016c93f1286 0x11ec38c89390356 0x9d441789270652 0x7bc13380fe83a3)) (q (w 0x11bc0e885c11806 0x249c39586771216 0x182c1d1879f16d6 0x95468a4233927e) (w 0x242c3ff80a31116 0x125422985790e36 0x249c27b832903a2 0x182c3cf8b6b127a))) (q (q (w 0x89c2f941d1927e 0x7e2113c92705a2 0x89c2f886f9067e 0x8cc0e885c11876) (w 0x24fc143820f005a 0x250c49386b10c16 0x221c3638945127a 0x2dac44b87890912)) (q (w 0x472016c0110f3e 0xb34265823f023e 0xd6410c8057079a 0x122444382870cee) (w 0x27d43ab411d86c6 0xfb408e868703a3 0x83e3cf8b6b128a 0x215c073833f0db1))))) (q (q (q (q (w 0x68c55242198996 0x8640d1c1910e92 0x182c49f8287041e 0x249c016893b0d62) (w 0x2b844438945127a 0x443cf8b6b0912 0x19344cc86d6805b 0x1444074877b047e)) (q (w 0x1bc408d800f0df2 0xf2426581f103f2 0xd6402b83cd059a 0x220449e89270cee) (w 0x2b8403a87a904ea 0x182c3cf8b6b0912 0x15e45f8420f927e 0xca424a84531a32))) (q (q (w 0xb5c711823389ee 0x1b1c1f6820f0d0e 0x182c3cf8b6b128a 0x366c59b420f927e) (w 0x24e453981ab122a 0x11ec24a84530af2 0x9d441784f70652 0x1cac48584891426)) (q (w 0x2dac33b8057124e 0x15e49e83590f3e 0x132c07f811b03ed 0x15c2e08c0303de) (w 0x1cac33b890b08de 0x182c3cf8b6b124e 0x178c4704057927e 0x249c2f98227032e)))) (q (q (q (w 0x65c29285d083df 0x7de2e08945124e 0x7c40078349015d 0x7dc265888910ae) (w 0x30ec34c885b0fea 0x15c34381ef0466 0x1b1c4a18927041e 0x225c3c480750f52)) (q (w 0x182c016879f16d6 0x2514358893f0022 0xf2467781f8805b 0xfb449f893d06b2) (w 0x2be0e8894480af 0x249c1f680570d0e 0x24ec4a286b10022 0x68c4934057805a))) (q (q (w 0x1e7c5b5848915c2 0x68c44584988347 0x24fc016893b00ae 0x4449386b10c16) (w 0x73c5c2402d928a 0x24f44a189411276 0xb413a8861105e 0x9c202bc66d0022)) (q (w 0x12d41d988ad046a 0x1aec49b845f09ca 0xb44a08011128a 0x3820d1c4d700ae) (w 0x1d43d481f105e6 0x2d8c7d4893683a3 0x65c3a488e10906 0x135c0d18ac503a2))))))) (q (q (q (q (q (q (w 0x1914493889b0d9e 0x218449e89431282 0xb4244888704ea 0x68e4a280570022) (w 0x64455285d71859 0x1af46e2890a83a3 0x7440f886bb03df 0x79c02b81a30d0e)) (q (w 0x15e03a87a9128a 0x25043958b831469 0x65c33f88e08347 0x122457089270322) (w 0x24520e8c79f16d6 0x242c0d58579031e 0x117c2e587430bee 0x249c0f389371b8a))) (q (q (w 0xcfc6b98a34831f 0x2dc3f580510692 0x28ca0d5c4b1127a 0x1a340c781ab0552) (w 0x81c41789270346 0x9d4430879f16d6 0x250432286350aea 0x7c42448887127a)) (q (w 0x2514305893f03a2 0x3420c7c0750f52 0x226c3958359062a 0x864143871e81a3) (w 0x2bc3a883ed0de6 0x24ec06886870bae 0x7440f88087031e 0x182c49f86350492)))) (q (q (q (w 0x1ea44438b6b00ae 0x1e7c32288611102 0x250413a80750912 0x250c4938945005a) (w 0x2f7a016c011127a 0x17b439085c10796 0x308202bc1910dea 0x9f448a8637084e)) (q (w 0x3b44463823f1db6 0x15fc2c189390ff2 0x1c7c38e856b0ae2 0x171c2e183f3113a) (w 0x249c2f6872113c2 0x9d444688810dea 0x24da057c489110e 0xfe44858eeb0726))) (q (q (w 0x245407f81b50016 0x1a5453987ff1db6 0x31842bc857f1272 0x2184493845d015e) (w 0x9d44408e7f0c8a 0x24f44a084910ad6 0x250c01686f50022 0x27cc30b8aec81a3)) (q (w 0x2cbc4638345067e 0x1a4c34a85110756 0x61c47080570b76 0x1bd44938191032e) (w 0x9d4446888110c2 0x24ec2b5848915c2 0x7c40f381ee80af 0x39fc06880570d76))))) (q (q (q (q (w 0x24f435889410922 0x22044a1802d0dea 0x4403a87a904ea 0xf2c7b684f880af) (w 0x170c44e40d18336 0x46c4cc86050e3a 0x1a3c00580d10996 0x20bc49e80af01fe)) (q (w 0x223437a87a51102 0x1444493833f04ea 0x13e42938854815f 0x1262068c1970796) (w 0x1ad40f881e71b8a 0x24fc3b080af01a2 0x12244438881038a 0x7e430584f5127a))) (q (q (w 0x9d444686f500ae 0x1ea44938943005a 0x472057c01100ea 0x25043748e7f0d12) (w 0x15c305893f015e 0x9d43cf888116d6 0x1ce4008893d124e 0xb64a1802d0dea)) (q (w 0x1f202bc49f0985 0x36a4260848d00aa 0x72c28e407d8262 0x16da057c2750b96) (w 0x15ac2888159005e 0xbe2ec85550aae 0x5642db856b066d 0x36a419884d708de)))) (q (q (q (w 0x82c216802f03d2 0x207c40780191272 0x212017c5d900ea 0xa72068c93b0056) (w 0x98c652853f19b2 0x91c01c832f076e 0x15f401a832d0722 0x24546d4808509ae)) (q (w 0x1ed4407811b03d2 0x24f410580750c1e 0x15c40f38db502be 0x24dc49c89431276) (w 0x4417a801908be 0x28d201cc02d03ce 0x24f4493811304a6 0x245425880191272))) (q (q (w 0x284c008802d01a2 0x15d201cc0390912 0xbc49e40d18c16 0xb417a8011126e) (w 0x52008c03903ce 0xbd401c80110bb2 0x43a008c1e7005a 0x165413740158132)) (q (w 0x146c2c58bb6805b 0xe62b68104805f 0x1d440785a3134d 0x43e2888bea8133) (w 0x22a08ecbb70992 0x1d42045c41d0166 0x1bcc28884c3195e 0x31aa059c6ed0de2)))))) (q (q (q (q (q (w 0x109c21d8545169a 0x159c28d8a7c8263 0x277449f41598aca 0x63e2f188d6830f) (w 0x1ec124864305f5 0x14320d1c301102e 0x14620d5c61b0fce 0x6d637886ed0a52)) (q (w 0x188c15680011026 0x122457083450f72 0x4a403a87a90ff6 0x159a0e5c4cb025e) (w 0x14ec3a141e98b32 0x5162bf814483df 0x7de19f83f110b1 0x4cc09781290869))) (q (q (w 0xd1c19e8b12840f 0x269c1c68097041f 0x78a10cc4891426 0x104402982cb0ef6) (w 0x4a409781eb0eda 0x7c402a8c8680a7 0xd043f740938126 0x7ae2b885ca83c7)) (q (w 0x1c0db84871b1d 0x15bc05483ae836f 0x14440b589391d32 0x30ec37686f10de6) (w 0x1d0c563856b025a 0x23fc48183450b96 0x283c40788f511f2 0x2dac2448ae100ea)))) (q (q (q (w 0x78c395416b8f3e 0x1444209837483c7 0x89e2448ae10de2 0x1bd46b383650e3d) (w 0x37340044233868a 0x242a11dc7691b9e 0xbb405f424184be 0x94617682c4817f)) (q (w 0x242a12dc2bb1215 0x2ac485425d84d2 0x97e187890a8157 0x302131c30b1215) (w 0xbb436240c185da 0x9a6182890a84cf 0x20b2137c2ed0665 0xbb44bf427185da))) (q (q (w 0xa46176889e84f7 0x242a14bc2ed1ae1 0xbb462342999ac2 0xa961768d82853b) (w 0x242a130c2611215 0x372448542ad9696 0xaee6d9890a8567 0x21c2160ce531215)) (q (w 0xbb472042c585da 0xb5e1768f9a85a3 0x242a16cc2ed0eb9 0x2a3448542e38c4a) (w 0xbce176887e85df 0x399a17ac2ed1619 0x343c48542fb85da 0x74e17681d2860b))))) (q (q (q (q (w 0x242a185c2ed0f01 0xbb436e43098612 0x1961768064861f 0x242a189c2ed0f9d) (w 0x127448541838306 0xc861768480862f 0x10fa193c4391215 0xbb405c432d85da)) (q (w 0xcce6ed890a8173 0x242a080c1011215 0x145448540fb81f6 0x49e093890a866f) (w 0x242a0cfc2ed033d 0xbb40a34325864a 0xb6176802c828f 0x242a109c2131215))) (q (q (w 0x1da448542ed9316 0x8ee11d890a8683 0xc021a5c0191271 0x2162063c0c9018e) (w 0x11e2064c8c10386 0xd2c05741c38b82 0x4447b43518d02 0x15242c28e9886ab)) (q (w 0xd2c1d282d5157e 0x2184407881f1706 0x1914057822506a2 0x15f449b880900ea) (w 0x249c49e893b1282 0x250c35d87390cda 0x193476c40af8d62 0x10c400786370eda)))) (q (q (q (w 0xe2c073833b0efa 0x221c44b87e3070e 0x89604a82530912 0xf4404d83430ef9) (w 0x3b6c15083f30eda 0x5b40708095044a 0x9d444b882f0f12 0x24ec4a286bb126e)) (q (w 0x26e0578927127a 0xf3c10080870ed9 0x13a411042018322 0x22743d887170f5a) (w 0xfcc1fa873f0e82 0x46c09a8201054e 0xe1c32686ff0e02 0x82c301846d0716))) (q (q (w 0x223441782530ae2 0x225c3f1802704ea 0x227438e42018696 0x179c2fa85c70e82) (w 0x1ec43d68221018e 0xd2c2b883f307ea 0x294c13a8881105e 0xa841e840c7912e)) (q (w 0x25409a83811622 0x31c35d89370c1e 0xe5410083a7074a 0x225c3f18789004e) (w 0x24f44a280e104a6 0x2bc1aa8011124e 0x26e04d834b0ae2 0x24ea057ca7b0435))))))))) (q (q (q (q (q (q (q (q (w 0x8ca04dc9430136 0x225c58c88810fc6 0x24da063c79f04ea 0x2e2c20585a703fa) (w 0x2504129864506c2 0x249c358837d127a 0x7f607083550136 0x249a100c22d0475)) (q (w 0x8964a280c7818e 0x24f411282011715 0x7f41be83550136 0x15ac2b189388403) (w 0x1244288811b0a9e 0xd1437a8b2f071a 0x109c57088970fc6 0x94c2448887158a))) (q (q (w 0x7f4493893d128a 0x31c49e42018402 0x1ac5c540c7928a 0xd5404d837d018e) (w 0x250c0fe82011282 0x1cc42988e2880d7 0x2dcc3cc409b8e6a 0xe8c04d8938818f)) (q (w 0xe1c1c6856b0162 0xd1412985cb0e86 0x24ec4a089370afa 0x9d44178927127a) (w 0x1d440788970fc6 0x38435d848915c2 0x2fe46e240b180d6 0x94c74c838d010e)))) (q (q (q (w 0x24ec4a08937068a 0x225c3f18927127a 0x82c0708075101e 0x2c635d80b10696) (w 0x26a0fec4e50ce1 0x624226409b8b22 0xe8c04d89390f16 0x24dc1298d67071a)) (q (w 0x1f8c1be893d1282 0xd142448ae1112e 0x38405886bb124e 0x1fc004418980d6) (w 0x10640fe88ac80ff 0x8d432041fd8b22 0x7f449c808d0403 0x3f9447086bb126e))) (q (q (w 0x249c1a280b111ee 0x250430f880f0f52 0x225c3c48189128a 0x38242fc418980d6) (w 0x18642ec85d3044b 0x82c5d889851dee 0x8ce03580b10032 0x8a41b48cff0bd5)) (q (w 0x22b401e861c8477 0x1e2c2d28c33045a 0x24dc04d8939089a 0xe341d1811b0d76) (w 0x24f44a082531ace 0xdf449383450312 0x2b8444b87e30162 0xf603580e10912))))) (q (q (q (q (w 0x191c3ee406b8466 0x88c3ba87ac8137 0xe3404a878b026a 0x94c49b8165072a) (w 0x180449e89410d76 0x79c1a588970fc6 0xf40358927068a 0x109201ec0b101c2)) (q (w 0xbe6418c8b005e 0xf635c86b10079 0x24ec4a081eb126d 0x120c6c7406b9286) (w 0x2c61158d94812b 0x1ee4378819115b9 0x4d62448ae1068a 0x20143ff844f186d))) (q (q (w 0x271c049818a82cb 0x62603a880f112e 0x240203bc42100ed 0xd5401e88fd02d6) (w 0x182c0e881ca82d7 0x5ac01e893d127e 0x76c3a1416b924e 0x23dc49f86890312)) (q (w 0x24ec4a28941126e 0x9d4430882f127a 0xf4519892702d6 0x2f4413e83b082d7) (w 0xd2c44b87e30226 0x75c37e88f7068a 0x1bb43cf8b6b0dea 0xd142448ae10c46)))) (q (q (q (w 0x25140c780b28227 0x188c1a281630226 0x24fc49e892702be 0xf42448ae102d6) (w 0x13dc2e080b28227 0x2b8449d857d0c16 0x73c4b241638912 0x25744b6896f1296)) (q (w 0x5ae13a8861105e 0x28cc01e834502c5 0x6940504163924e 0x11bc31040a18322) (w 0x182c58b87430de2 0x25144a08937127e 0x2b8413a882f1276 0x6263cf8b6b0912))) (q (q (w 0x44c01e80a11466 0x58e0b18927068a 0x9cc5af88e7058d 0x82c1a08cdd055a) (w 0xf408981631466 0x58e18e89668227 0x2b842eb860b0165 0xd14089803d0912)) (q (w 0x191c27741cb924e 0x11c40c587ff09b6 0x1d8458b812d0df6 0x24dc47b893f0c16) (w 0xdf449e89451282 0x249c01e879f16d6 0x26a0c5ca330396 0x143c23884ef063e)))))) (q (q (q (q (q (w 0x2c5c37e86fb09ca 0x182c3b088ad03ae 0x25144a08937127e 0xc9c3cf8b6b127a) (w 0x72c519818b0142 0x44c01e837d124e 0xa0412b8b108137 0x1bf427986330a2e)) (q (w 0x117c0eb812d0de2 0x24dc49f860b0ec2 0x221c1be893d128a 0x2b841a2879f16d6) (w 0x72c4938a330912 0xf404d80190696 0x1aac365872a8137 0x250449f860b1046))) (q (q (w 0x294c493837d127a 0x2dac2448887112e 0x26e04d803d0f3e 0x19bc09a40a18786) (w 0x2e0c4bd846f0ce6 0x9d44308455089e 0x44e4a08075101e 0x82c15680af09e1)) (q (w 0x1243aa40ab8156 0x25141f688e10bc6 0xaa44648859032e 0x24fc47b83450e06) (w 0x2be01e80a1124e 0x71c413868b1a65 0x18343a181130a56 0x26c49d86bf126e)))) (q (q (q (w 0x1e7c5b58275105e 0x232415489410e72 0xd1401e893f10b2 0x28e204dc0a1124e) (w 0xfb404d85d70092 0x28449f82a910b2 0x1264938345007a 0x26e23485230811)) (q (w 0x250445684ed01a9 0x183418d817e81ab 0x32e449b815b030a 0x24ec06a80231272) (w 0x2bc13a8861105e 0x7dc44b87891e86 0xd1442c83f30322 0x23244a08049128a))) (q (q (w 0x28401e8927127e 0x11bc0c8863a8227 0x190416f8936826b 0x4d44a1815b8476) (w 0x1a2433d81130452 0x25147a182a91192 0x22344308941127e 0x2b8444b878904ea)) (q (w 0x2843cf8b6b0912 0x249c1a280af007a 0x43429140498092 0x178c20481df0a72) (w 0xd1421588c70227 0x3dc0ef417f8322 0x250c2f184090136 0x5fc47083ed0322))))) (q (q (q (q (w 0x216406483ed11c2 0x249c49f83451192 0x64105803d0142 0x88204dc0490696) (w 0x194c11f82150f5e 0x199c23885f5050a 0xd2c49b857d1b86 0x35406189410d12)) (q (w 0x218441780d51972 0x79c03a881f04ea 0x3dc0ad893a81ef 0xfcc33d81351286) (w 0x7dc3448f430322 0xaa446488590192 0x24fc0578945068a 0x223443089271282))) (q (q (w 0x2b8444b878904ea 0x2843cf8b6b0912 0x26c024820b007a 0x26e22e893a8093) (w 0x1952050c4990091 0x94c0f140af987a 0x24fc49e860b0552 0x12243cf8b6b110e)) (q (w 0x250c59581f88193 0x216439f872a81ef 0x24fc0fc860b0192 0x249c1a2879f16d6) (w 0x124359803d0142 0x2c5a024c915007b 0x250449f89450c16 0x1de21180768143)))) (q (q (q (w 0xa2c26a84d704e1 0x14dc2ba846f084e 0x24f44a1860b0552 0x1aec4938941127e) (w 0x1224443827510c2 0x3cc1aa893b1466 0x83417f40c98092 0x32404380ad1d86)) (q (w 0x225c52983550d76 0x9240df40c99466 0x24f44a186a1034a 0x221c35d8941127e) (w 0x1240a78cc10912 0x2302064c3550192 0x82416c81910672 0x21c0568610826b))) (q (q (w 0x1afc35a80c882b7 0x5fe55080088193 0x132c19c811b05b1 0x251450c81d107ae) (w 0x83430586a90f3e 0x249c49e88f7127e 0x8744a08a330d76 0x8fa0c2c0490192)) (q (w 0x1abc17e8f0f0636 0x1afc0c2418b9ae6 0x1ecc1268302830b 0xfec0c587f10122) (w 0x23044458349067e 0x1ce444b8a5303a2 0xaa41ac868d0c46 0x5e40e0893d1466))))))) (q (q (q (q (q (q (w 0x250435d8927127e 0x25020bcc6bf030a 0x249c49f82a90d52 0x1ca44a28a330d76) (w 0x5e635a88f702f2 0x5240c2c01b0011 0x5e449f815b026a 0x28cc44b8a53043a)) (q (w 0x249c35d80490192 0x213a064c6b50d7e 0x159c49c41358776 0x26408d856b084e) (w 0x23dc16285cb011e 0x56e0648dc5126e 0x3844a0893b0afa 0x12c56741798192))) (q (q (w 0x231c1dd8cb3064a 0x46c00780450af6 0x440e884cb03e2 0x24f424488870ad6) (w 0x22c76840458786 0x25143448443022e 0x30ec2958093008a 0x1ea4407881f16d6)) (q (w 0x20bc430879f09ee 0x182c4048075052a 0x24dc4a083c3127a 0x1c54064857d127e) (w 0xb2008c8f70022 0x56c008402d8cb2 0x1244a0893b0afa 0x460648179124e)))) (q (q (q (w 0xbb40a98a3f17b1 0x1d440780c9126e 0x962022c03d122a 0x87c31987c10152) (w 0x24e422f856d1d32 0x24fc3058c3b008a 0x221c5b5856b01c2 0x1e7c2e584f7101e)) (q (w 0xf0c49e80750912 0xf44a089370afa 0x402022c0110192 0x9740a986a7147e) (w 0x324176815318f6 0x116022893a8097 0x159446d89eb05ad 0x24dc2e5856b0ace))) (q (q (w 0x114024801102a6 0x27dc69f40458192 0x1e64316408b969a 0x4fc2ce839f01ea) (w 0x15ac2b988c70776 0x15f42e5806b09ee 0x4402480c9126e 0x24ec4a080451272)) (q (w 0x324353804a8023 0x12e070893e808b 0x250c26289af10f2 0x24e40648937127a) (w 0x1241aa804501eb 0x160406941019282 0x159c28d844908b2 0x45e2c88af31eb2))))) (q (q (q (q (w 0x23dc49b81fd0351 0x131440680c9124e 0x130a0adc897138e 0x185464983d9021e) (w 0x2b842c8811d083e 0x46c0ad410f8912 0x12410982ed022e 0x40608080110192)) (q (w 0x19a430781dd11c1 0x23442988c70246 0x32449388f7126e 0x271c262880d1272) (w 0x24f40088101112e 0x11448a408d9282 0x172022c08d007a 0x21c2388209075e))) (q (q (w 0x139418c80890976 0x191c51f8327115a 0x92409686330366 0x117c49f821f0c16) (w 0x203449c80c9126e 0x1762628869135e 0x186c220842306ed 0x17640d281ab0fc2)) (q (w 0x38402e40898452 0x23400889270092 0x1164a0893d008a 0x1140378147126d) (w 0xd5400882010192 0x371405d88e080bb 0x236064892711ee 0x11403a87a900ba)))) (q (q (q (w 0x2e4318807a80bb 0x2a84682898080f7 0x162445640bb845e 0x24f44a186450176) (w 0x4060648941126e 0x22b47a7807b0b11 0x250449b893d0176 0x1314515880d0192)) (q (w 0x12402e80450022 0x68a02ec3c3008b 0x3b0c03dc8ad1e9e 0x45e02480110176) (w 0x203c49b804506aa 0x1314515886700ea 0x4b64a080c900ba 0x37140468201028d))) (q (q (w 0x1d43d48011126e 0x46064805d025a 0x1d440781170089 0x1742628a2b10ce) (w 0x250406489370022 0x1fa427e8bb88023 0x1c92022cc7f02b2 0x1fa40ab8bb909fa)) (q (w 0x1a6a022c853008a 0x142a02ec22f1d66 0x1742cd85a10fd2 0x2367c389a280bb) (w 0x21c055890d10bd 0x39140ca8d110342 0x13c44a1893d05d6 0x82c06489370436)))))) (q (q (q (q (q (w 0xf400889150696 0xf448a820b011a 0x2452046c01106aa 0x3d2055c03d0202) (w 0x23405580110032 0x17c0bf408d86aa 0x24541058e4d1a22 0x3f3202fc011007a)) (q (w 0x17c16340ab8d4a 0xd541058f870156 0x2ec01e8011122a 0x17e1aa803d122a) (w 0x2034064807b126d 0x3b0c26288671456 0x250402f808d0786 0x2b3c1a7860e80bf))) (q (q (w 0xe6477186430236 0x188c1248633073e 0xeec070893f09e6 0x26bc49b842d02be) (w 0x3241a5893d098a 0xf4008891500be 0x50c6f9839e80f7 0x1444243801c811b)) (q (w 0xa5c004811b1362 0x10b46e9803d122a 0xd2c49e80c9126e 0x2e5c1c882d0803b) (w 0x24541058143006a 0x368c0894035807a 0x1aa412481ad128a 0x7449f82a909e6)))) (q (q (q (w 0x374c00c820b0012 0x24540af83bb124e 0x32449b842d007a 0xa4a00ec34b127a) (w 0x74771813905e6 0x57c1dd8dd3006a 0x17c008803d122a 0x150477a401d80f6)) (q (w 0x34342d2850718ce 0x82c00e80358c82 0xf4008891500be 0x3a443ec8424803b) (w 0x17ac2d283bb056a 0x3246da85f902f6 0x4448a805f0416 0xf0c00e407b807a))) (q (q (w 0x72055c07b1282 0x2ee4a0807b0d72 0xce4039870f1181 0xe6477181110012) (w 0x1d9c1248da31c5a 0xaf405d893f0552 0x374c03d801d0416 0x24540af83bb124e)) (q (w 0x131451580ab007a 0x17c00889410192 0x17c105807b006a 0x7601e8011122a) (w 0x39346888c59099d 0x2f416340358776 0xd61058f87006a 0x34441608fcb0549))))) (q (q (q (q (w 0x6540d083bb027e 0xd410d84f11c8a 0xd601e89150416 0x4402f801d00ba) (w 0xf448a808900bb 0x324008801d006a 0x17409a80b500be 0x82c02f801d006a)) (q (w 0x4601e8011122a 0x1c24716401d8932 0x1cd432186370492 0x13144d781050ad6) (w 0xeec146893908be 0x24dc48a893b127a 0x1e201ac0c9007a 0xeec0cb8aaf12aa))) (q (q (w 0xf4493891511c2 0xd42d28011066a 0x1974644403586aa 0x1ac430586ea807b) (w 0x174426e8f6d0a5e 0x209414a83290aa2 0x3bac68a8b190af6 0x283c08f819b032e)) (q (w 0xb141c9879f07aa 0x24dc493801100ea 0x231c0648dc51276 0xf202ec01d006a) (w 0x1f1c70c875f0bae 0x2bcc2c880110a36 0x741aa81990236 0x224201ec05d0192)))) (q (q (q (w 0xd403a87a90192 0x23dc01e8939003a 0xd43598010806b 0xf63588010806b) (w 0x1cac18a8c5d0c65 0x4449f81870c46 0x36a426b803d124e 0x1d4407893d085a)) (q (w 0x13144d7879f16d6 0x2741a5889714a6 0x32400e8035126e 0xd600886b311ee) (w 0x31ec12486af05a5 0x176493801102a6 0x17463d84b90e4d 0x32449b81530616))) (q (q (w 0x16fc1488d8e80bb 0x9240d98a3f00bf 0x11bc02e845f043e 0x294c106893f016e) (w 0x254202ec0c9112e 0x1ce4a388e30b5e 0x74024803d00b9 0x4600886b3006a)) (q (w 0xdbc673401d878e 0x4420285ef0bc6 0x1fcc223875a806b 0x17bc2f184091452) (w 0xf600881af080a 0x1d0c25c81070b89 0x23842ba85f70093 0x24ec30580b7126e)))))))) (q (q (q (q (q (q (w 0x250c48a894111ee 0x225c4e38275105e 0xd402ec4c5135e 0xd639c816b053e) (w 0x178c2048c290eb1 0x6bc202852d0bde 0x28cc01a40798022 0xd600880df01c2)) (q (w 0xd46e9803d00f1 0x1f14157403581c2 0x21d436785c505aa 0x24c0a286450e86) (w 0x24dc2be805d11c2 0x250447b893b127a 0x9d4430882f1286 0x13144068897138e))) (q (q (w 0x5ac01ec01d1ba6 0x4468f8dd30e72 0xd607080351466 0x1764b486a912ed) (w 0x2f0c4928049120d 0x188c3548e8706ea 0x225c4e38275105e 0x5142628869135e)) (q (w 0x25ac2bb89488093 0x12cc08340498092 0x58c0b682e706ea 0x24844a6890312ea) (w 0x271c13a882f0092 0x1744b94049912e 0x2514354893c80f7 0x58c73b84f48113)))) (q (q (q (w 0x6bc57585110112 0x24fc03d804911c2 0x36441ac40498022 0x21e44a0408992b6) (w 0x1241a58937127a 0x28cc49f807b0112 0x13144d7829f04b6 0x6bc01e40498022)) (q (w 0x12433e83ed07ce 0x28cc4a18011127e 0x23a201ac0e1006a 0xf635489490aee) (w 0x132c6638d9b10f5 0x16f42db81910a22 0x1704295837508de 0x172c3a180930c46))) (q (q (w 0x20bc492895112d6 0x203444b89c704ea 0x1262448ae1098a 0xa64494403d807a) (w 0x2ae0088d1d07d6 0x23fc05ac6a9120d 0x2ee311896a816f 0x257205bc0b71205)) (q (w 0xd3400840898112 0x3261ff8010817b 0x4207ac2b90021 0x2a8c0084101857e) (w 0x41e0de8010820b 0x42089c1bb0021 0x6e40084117835e 0x4b61ef8010823f))))) (q (q (q (q (w 0x4209ac3db0021 0xf9c008413987c6 0x5161f480108287 0x420abc3e50021) (w 0xfac0084159880a 0x37e06f801082b7 0x420b6c25b0021 0xadc008417986a6)) (q (w 0x5fe201801082f7 0x286a0c3c3dd0021 0x2b54008418b803a 0x65e6208010832b) (w 0x420ccc27b0021 0xa64008419b979e 0x68e14e80108343 0x420d2c01d1b95))) (q (q (w 0x303400841a99bae 0x6b668f80108357 0x420d7cc9b0021 0xef400841b39ce6) (w 0x6ee74f80108373 0x420cec01d0339 0xb8c00841bd83da 0x72e13b8010837f)) (q (w 0x420e7ca270021 0x253c00841d185de 0x76e17a801083af 0x420c9c1930021) (w 0x2b7c00841dd993a 0x79e59d801083c7 0x420f5cf390021 0xc2400841ed97ea)))) (q (q (q (w 0x7f6187801083ef 0x42036c06d0021 0x3dac00842019fb6 0x84e3fb8010841b) (w 0x42032c0650021 0xc4c008421587c2 0x88e28480108443 0x42114c4470021)) (q (w 0x346c0084233949e 0x60e0c180108477 0x4211cc2390021 0xc5c008424d8b56) (w 0x966183801084af 0x42021c0430021 0x314400840f181e2 0x976403801084b7))) (q (q (w 0x42138c3210021 0x2144008427384fe 0x6c60d8801084ef 0x4213dc01d0fad) (w 0xc40084115822a 0x9f668e80108063 0x4213fcb7d0021 0xcb4008428186da)) (q (w 0xa3619980108517 0x4207dc0fb0021 0x36e40084291866e 0xa5e7ec80108527) (w 0x42014c0290021 0x5d4008429996a6 0xa76542801082eb 0x42150c52d0021)))))) (q (q (q (w 0xb0c00842a585b6 0xaa66488010854f 0x14a008c1370021 0x178c2a5401d803a) (w 0x2652029c1590542 0x177c5a6874d1906 0x116a09bc5bd02ae 0x1d5c08d85df0b62)) (q (w 0x4dc0c881870996 0x4de0d5829906ae 0x315c2e08743126d 0x11bc0d58247026e) (w 0x188c1ac83750d0e 0x24f414f8275105e 0x38403b804b01be 0x16f20acca33006a))) (q (q (w 0x1a1c2378757030e 0x188c1ac85c106ea 0x56447c88ff0e86 0x28cc14f8275105e) (w 0x3a142ab41598096 0x1fec099842d0322 0x6ac12381371272 0xd641ba868708de)) (q (w 0x23f44ad89471082 0x271c4a081591236 0x38403a881f112e 0x5b406f829f006a) (w 0x9bc04b1466 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(8,139100503212171),(10,10551893424771143294983),(12,1761313),(13,1695883),(14,32040334496790677406572567),(17,118208171581585),(18,69520835506133846121111594),(19,93696215596118192817561625),(20,136901479989383),(21,1008920128266493985),(22,9187519004480523280431),(23,76171514199764313826771148),(24,114861308999722206988427362),(25,5111761499046524597998770563842078),(26,74962256289213461229191214),(27,62871559003791606865297543),(28,1010190205475785587921978130463),(29,72543814286609952011067406),(30,2810206989023738455502899339355904769849032735),(32,9187451426292628529286),(33,136901480046743),(34,2776761319898523034828350434568037574208790662),(35,128103306305670),(36,2810206989023738376274736825091567176305082399),(37,868398),(41,139102046740637),(43,76473561182727483963441355),(44,76171514195260712051695783),(46,76171477256676090521149482),(47,8486466155289607618607),(50,1053945678844493871),(51,2454411749009051610380375347691542),(53,9150666047629633970208),(54,1139511322314268811),(55,927828394320977935),(56,57181517660198),(57,76170591704893950937120800),(58,428),(59,1139547611030438101),(60,1139547058992406685),(61,76171477301772560404144170),(62,454634856566621551944209781992469311930382),(63,972895727683453062),(64,1117021358502240355),(66,1117019163707097185),(68,76171182126845790266327082),(69,9335020885178416488582),(70,828762947018874926),(71,360331405596942367),(73,827030388608137522873677111307),(74,1058463574069035154),(76,34155733464320174276730894),(77,113647291730119498471891031),(80,13356577748428913426506),(81,58830852251686),(83,123705662603297),(84,58830784421895),(85,8634004068086276374574),(87,36271907132028932963270696),(88,64684246689392452439253131),(89,111834973447847063887560754),(90,76168156315814518902308894),(91,76171182108791801486065694),(92,11142482000992471924750),(93,1135033558256935011),(94,12282405043),(95,7600707155339020124207),(96,7600770205733803311151),(98,117661637206151),(99,716158662683476102),(100,16980091061),(103,792727004046802990),(104,13208949749344904355910),(105,1135044010866049236),(106,111230030490288337657274415),(107,58830448975883),(110,1360118426701742121),(111,11611234350),(112,1925166),(118,1139547610023633080),(120,101716369662106),(121,9150666050926625734753),(122,15772000427),(123,1135043461244567602),(124,129206509035667),(125,14429708334),(127,1035928528602734689),(128,15771984011),(130,15771983918),(131,1269899),(132,67705675754146449611554842),(133,10183021592041931055122),(135,5050914273258769881255407131410530),(137,1269907),(138,118209782210694),(139,1286299),(140,968383331963191431),(142,7505108120034717828284770453880930),(143,1302683),(146,5801338654073886930349219314401311),(147,6383339152709354840110),(150,12013887643),(152,6774951275102935403015004376915999),(154,12685041819),(155,5132043910464229188725956608901152),(156,12617924778),(157,72544035606949261717733408),(161,12617859226),(162,103366039781530),(163,1080943080708104206),(171,12617924762),(173,11946770586),(175,123155906756641),(176,1035946126091075738),(177,1080992568865325155),(178,1010260021273918736031891972172),(179,716157013214765191),(181,5030631863655118206320157563633696),(182,11476754478),(183,16624648679265192862998538),(184,968361341395017863),(185,1396146123604934675),(186,118208171483271),(187,1013428127820030097),(188,12282388627),(189,11611234443),(190,9335137989766931775669),(191,16980091053),(193,11946516526),(194,13892731014),(195,12684976283),(196,5111761502069724888015948581584928),(197,1008910230916923488),(199,139103053266977),(201,14765605021),(202,101167351931027),(203,15772385419),(204,128657021624367),(205,14094516363),(206,126115634181390342),(207,7600882804521855770671),(208,100065894031406),(209,9335106441476708581423),(210,1697298636805591089158),(211,8634089654073798426781),(212,6936795525814429106322),(214,16979935389),(215,100616455241875),(216,100616723579014),(217,100617327837352),(218,13652112885100960956434),(219,129206978863243),(220,13557530771),(221,1040432681274671254),(222,14362468491),(223,846777345595457582),(225,995357646566129743),(226,113652235457531251960594505),(229,87421443268753),(231,14765629579),(232,87421241876526),(233,1053959972092993583),(234,1035945567341592590),(235,14362951819),(237,1053940179675463727),(238,118209782268051),(241,103366308298922),(242,76473708761182023395762382),(243,14765670559),(244,1121514518004048022),(245,100616723824797),(246,14765605023),(247,871610738644951669857121992718),(248,1288047087694594062),(249,1288047087694561294),(250,10551893420373029634070),(251,927842138686906414),(252,128658296438834),(253,963864338837422219),(254,9335106444225487724591),(255,1974350),(256,12617777311),(259,23576710133417695275835402),(262,12684951709),(263,32340795046248860879224838),(264,37480648475195075696345126),(265,139099630723229),(266,87421443252366),(267,76473708666594335317909675),(268,2170354015201515107819704578990102),(269,123155772473377),(270,136903090692231),(271,128658296061990),(272,128656686080047),(273,1058445978661765259),(274,8301989711199870353441),(275,693613173064220714),(276,1080994218401956022),(281,14765711507),(284,8265132223811252477985),(285,14094516383),(287,222104838832168),(288,100616656707630),(289,9335174029561080242357),(294,136901479964807),(295,13208413748962376736809),(296,1053936882281431087),(299,100615985356846),(300,136901547188390),(301,100066967896210),(302,139100167594141),(303,11476787246),(304,765704855117422638),(305,94019452526638),(306,1040440377990373545),(307,1080992568866095151),(308,11879669806),(309,123705729687699),(311,1080961228892078127),(312,1139539360867311663),(313,139103321907373),(314,413),(315,15100805277),(317,1992482575180009390086),(318,12148097178),(319,11946770591),(320,846777345931042950),(323,1612345298024603689),(325,65289927183379576785027119),(326,94018043166766),(327,69521167673662054769836182),(328,100066229575726),(329,123705729720470),(330,53332220182560),(331,100617327558790),(333,623994626214584615929455706284),(334,10671538318),(336,16980197533),(338,139099832139930),(339,1139511322582794408),(340,139104597278901),(344,108203325476540737525309487),(345,824256598612434990),(349,968374537145081902),(350,1121523313090437255),(354,927828387811295254),(355,123155772538913),(364,8486326530504804843567),(366,1085454381278830623),(367,111230030490288337657126959),(373,1080987069696835665),(377,126455045496879),(379,7785300018),(381,8633846428353745231919),(383,1360113478899417102),(384,1360113478899384334),(385,1360112928808026126),(386,7932924208294592069678),(390,76473561187224485581463763),(392,355801414938869777),(401,4132304886632550826000),(404,53332488683552),(405,11437445227251558113302),(408,463918595677175822),(421,704545),(428,59380809392170),(439,139102986346675),(440,9187523502580377649304),(442,58830449360938),(451,1396146674501828646),(453,1396146674501730326),(454,1396146124410372118),(457,355810211233259546),(470,846820507706706249576388157522),(480,563016481458970684),(481,1892398),(490,436892599731879950),(492,8486475169637500330190),(507,1117015867252736089),(508,972895730905047175),(520,463901001410535438),(523,5903674260600002846854),(544,1013410532143874201),(550,100065759387671),(555,279801350429790208583092281358),(559,126458200178759),(565,8634112167667311427626),(570,6288116497256650051988519800659990),(580,420),(588,1974318),(592,132506251952281),(596,15906554061),(597,116010692018355),(598,824256599686324359),(610,424),(611,127558852591782),(613,17594266632214),(614,123709622509772),(616,10551893412126692425745),(623,355801964828901393),(625,139104395567159),(627,15200626076826045120544),(632,123155504037921),(633,58830784872486),(634,7785431122),(635,53332488618016),(636,68727597662268),(637,9297870661063897899023),(642,4169428061659701960721),(647,4612194984014454849553),(649,12987016787981905428497),(667,58830784905258),(681,26391433527334),(683,1540278906820018198),(684,544997684231733304),(692,1040449725516800150),(699,4612194978516896579613),(702,131955220553809),(707,132505379938449),(723,139103321661585),(729,5682034072250747191318),(741,508960090113040416),(749,10551893412126692392977),(763,12987052816778052313120),(765,86441406191725022686732313),(766,76473192180279369501622476),(772,1693419988130136120),(773,15705358435),(790,138548934877277),(796,76170222544830296958304288),(798,8634112177562647789606),(805,62266394973562410019053594),(807,9335174029561348718773),(811,544999332492271641),(816,1139547061341659341),(821,131957033476281),(834,87421443252359),(847,123708816744587),(848,13208413754460539248678),(849,1022603762376443580140264611857),(852,563012083009773610),(864,128657626120331),(873,1657386792527724592),(877,118210990121095),(880,9335169517714243510426),(884,1135043461647253564),(898,1053968768856514614),(912,1711436585663037500),(913,29319698144468883111936022),(919,83566574952471),(925,1139539913442271447),(929,12987016787981905813536),(931,139103322063002),(950,463901001343385614),(952,213856219643910),(953,100615985488010),(957,222652312666118),(958,224851335921670),(961,3099395317538511470598),(963,9187559539076192723097),(968,9335151511563211866284),(969,3514641),(973,103366957998188231465033759),(975,416),(980,3514655),(981,11437373169657520111647),(995,132506252378321),(1002,7933032281490435760271),(1007,963870386419859479),(1009,3547447),(1011,123709823721632),(1012,15101305032),(1015,13208332681418425950255),(1017,136355885244595),(1021,10551929453568162258970),(1030,3481935),(1031,3514703),(1038,100617193595030),(1039,3514711),(1041,13208922725544895512623),(1044,34155733486843123370377230),(1049,626470203729578013599028363408),(1053,74960116147105199498666038),(1056,1053968771675086944),(1061,15053083657681976754216),(1062,120960843432138),(1065,15100747921),(1070,132503232192657),(1076,3481963),(1084,108203325476540737525571663),(1086,355810211233259542),(1091,3449191),(1099,432),(1100,871584749913088801011032358944),(1128,1117015867454496920),(1138,8523224525001234464906),(1160,87420973473905),(1164,1121523313157791913),(1196,9298276029016866521177),(1219,9150621011627119288416),(1220,9150621011629736509529),(1223,1013428127350177942),(1224,9150593986187708997784),(1230,13872496542763753201752),(1233,9150666050929377599622),(1235,17594266599438),(1239,3481959),(1247,1013397337668722827),(1251,3547423),(1263,968374535870169230),(1265,118211527385238),(1281,69521352163620791612858502),(1285,12987016787981636993041),(1287,3514721),(1289,3449143),(1294,10551929453568162258958),(1295,123709890896079),(1301,3481903),(1304,139103993176218),(1305,1695790),(1306,639022),(1321,3547439),(1327,1116992771535577142),(1337,213310893555784),(1348,118208171499662),(1359,118208238706835),(1362,139103322128538),(1367,9335174030110500782264),(1372,932356183070220359),(1378,13208413754460270542886),(1379,1053929181136314398),(1392,3449203),(1397,1053957775351300234),(1404,118211661627592),(1409,118208171532426),(1416,1918659564040838266886),(1417,32340684347767820887670790),(1420,3416435),(1421,8634044613675988443274),(1428,136351858401432),(1431,1666400589724663858),(1434,9298167931629888307354),(1442,129758144315562),(1444,1139543212648267957),(1446,16980353224),(1459,1139547061006074068),(1461,3416427),(1463,134704537428114),(1465,716156463526002822),(1477,136351656902713),(1481,1058469622054576282),(1490,13577366650333239574576),(1500,1121520017039089872),(1503,130307229155533),(1508,1080992019110232231),(1510,891425031574052344718489616454),(1529,64684246680382504472526987),(1541,118207567044691),(1548,1139547061006074073),(1550,14020088512500718198876),(1556,130305953980587),(1564,118207567044679),(1588,1053957225595887754),(1590,8634040110076361064586),(1599,1121523315238314134),(1601,136903762043084),(1602,1040450275608289415),(1603,12322934001327489499150),(1609,138555176919241),(1612,954879131560116373),(1616,1121523865061089449),(1619,76171514195260714266558664),(1622,10551785325185745502233),(1623,15906521293),(1632,932332544376094855),(1640,111064097464474),(1641,1666400588180938805),(1642,9335169523212338495688),(1643,968387730009702535),(1645,118761685377159),(1647,64986515037783707731812496),(1650,1121523315305160857),(1653,824246703410593939),(1669,14905478146905801613352),(1670,86871888822305),(1682,87421443268750),(1697,118209782145162),(1704,1135011021960085660),(1707,98416425255046),(1717,1135039063399309484),(1718,115462613713039),(1721,31131758528153741401669642),(1727,128107534688406),(1730,118761685704851),(1731,1666430276807368786),(1732,116009148244110),(1735,117661301424274),(1740,8486511180284925698087),(1741,1751930493697449994),(1748,12322888959833724805134),(1755,129207717437594),(1762,113260301246479),(1769,123155906789409),(1772,1135035757280157795),(1776,76473708756678421285077169),(1781,968361341395034254),(1785,100616522227758),(1796,123709286916241),(1798,9187577558973266985127),(1800,76171514195260712118804647),(1817,8486322008206566809616),(1820,7600878300365559554063),(1821,113810192195723),(1828,117658080133195),(1842,1040450275608043655),(1850,138554908500148),(1855,13872496542763753201720),(1857,10403111055),(1861,76473708756678421285118124),(1863,101167351849095),(1872,968375087236694151),(1873,8486430102296889712670),(1877,828762948898177171),(1883,100949106358957323512569887),(1889,131951059410991),(1907,129207381909651),(1919,626472924403049032116258603184),(1925,891425031574052344718489354278),(1927,1823983689688825871),(1938,1010267275345448851108805279782),(1939,103916131229862),(1949,66497856833793073716871316),(1959,113259361722383),(1964,8855486620552029077654),(1974,28110587807869520008265734),(1979,13208350699117684908079),(1994,9298240005716868702286),(2007,114852565094405883485233181),(2009,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d0c23785c10325 0x124344846b0cf6 0x21a413a882f007a 0x2dc4a0803d898a) (w 0x38402581370112 0x28cc14f80350e2a 0x11bc15089448093 0x374c49e85370d52)) (q (w 0xa7c0248941127e 0x1df40b2404981c2 0x132c29585c90252 0x1d0c27080150126) (w 0x2ac4a581910b96 0x25b448088eb1466 0x9d4417891f12ba 0x13144068897138e))) (q (q (w 0xe140594015835a 0x1d0c25c85c109e6 0x20bc3118375126e 0x7c42448ae104ea) (w 0x6442658897138e 0x12e48a893d0156 0x1a34165857d0da5 0x1bc2044c27510c2)) (q (w 0x4a407380e90e0a 0x13c04481a48127 0x3c00a804b0113 0x24c44b89c703e2) (w 0x28cc05581910996 0x122457081ad1ba6 0x166436d811c802b 0x4243fd89390097)))) (q (q (q (w 0x271c48d88410012 0x2ce2448ae1112e 0x48449c804b11a5 0x24840b180090ff6) (w 0x271c26580b3002a 0x6442448ae1112e 0x28cc0558113020e 0x5647b81ad1ba6)) (q (w 0x25c447585771295 0x12c044803c8097 0x45c00a87150166 0x7c40078113020e) (w 0x132c0498897138e 0x122457080ab0322 0xf401988fc807b 0x28cc05581171282))) (q (q (w 0x38401a8049002a 0x45c31180308067 0x24fc6e9893d128a 0x12400a80331282) (w 0x13144468869006a 0x1ca00ac0e104ea 0x262409d40338b96 0x6cc37883b70c46)) (q (w 0x554288839f0672 0x37c6368aeb0576 0x3cc6f9800502da 0xe5a01ac48915c2) (w 0x132c47b403d9d16 0x4b40c3803d0236 0x1ce40b580350322 0xf60798df301be))))) (q (q (q (q (w 0x14440b58d8712dd 0x31b457580350576 0x2b84079800502da 0x3ebc02e40358912) (w 0x2384019804b12b2 0xd409681170576 0x250413a888d007a 0x89a019c0f3053e)) (q (w 0x254c1828339025a 0x210431e88790492 0x25744ad816d053e 0x251c4c384c5135e) (w 0x384519803312c2 0xa52019c0151282 0x12b413083f705d6 0xa9a01ac0f30576))) (q (q (w 0xd4374803d82fe 0x1bc201ac13907da 0x2b8457585110c16 0x378406740498912) (w 0x21c0f888f68097 0x3da02ec897138e 0x4d4025c05d0096 0xce405e80490322)) (q (w 0x3cc0018df3006a 0x540198a331276 0x90412c403381c2 0xde470640358772) (w 0x6fc12383b51d56 0x37c014828d0226 0x12600a8033006a 0xf409382eb0c71)))) (q (q (q (w 0xa46f982bb0566 0x60c08980350012 0xd40f5813902b6 0x5401980491466) (w 0x1ce7088258807b 0xce451982a50311 0x18b2044c0350366 0x33c2e082e50eae)) (q (w 0x49c175805d09ee 0x41c09a82971be6 0x7ac07080890322 0xf40d980491466) (w 0xf600a8033006a 0xa4044cdf3024d 0x44c26f80091166 0x2ce0ad81830322))) (q (q (w 0x2de152803112c5 0x137c14b80891165 0x6cc05b8191020e 0x131444688690166) (w 0x251c4ae884104ea 0x3844a0803d11fa 0xcc0248a33006a 0x21e451a4033802a)) (q (w 0x26bc49f89411286 0xcc49e834b098a 0x234146403d81c2 0xd41dd81eb032a) (w 0xcc0af8dd3007a 0x1baa00ac499002a 0xce382892514be 0x25aa01ec08112d1)))))) (q (q (q (q (q (w 0x12601e86f51bb2 0x24ea040c0c9048d 0x2492044c94301fe 0x2f32046c91d0d52) (w 0x2ce6cd8207108e 0x96205bcf9508d5 0x37c1318247076a 0xa414640e7806a)) (q (w 0x97c6c440e981be 0x28cc57580ab18da 0x3ec0708291023e 0x268a07dc01501e7) (w 0x3ec00a82570932 0x14e02981ac8213 0xa7208ec00518d9 0x39e0b680e70ee6))) (q (q (w 0x9fc02181d1052d 0x42407d825701ce 0x2c6c1464015802a 0x38405540e7820a) (w 0x4260d080e701f7 0x175c2fe8bbf16cd 0x4dc24c86e8826f 0xeb40ab856b07da)) (q (w 0x1444081851f103e 0x4141468aeb00ea 0x28cc08489390342 0x3ee51980fb002a) (w 0x40e2eb82170b79 0xce41138b2f0175 0x1ec37483ed02ae 0x12642448ae1127e)))) (q (q (q (w 0x31b4288851b0206 0x96c14f810515d6 0x68451980fb000a 0x31a430a407b802a) (w 0x15c2de40bb8b7a 0x15e2eb84990ea2 0x2d647f80b51201 0x23648f808d1241)) (q (w 0xf205ac0b51205 0x164c37588c70cae 0x2efc288856b122a 0x1bcc11484a9195e) (w 0x2b842eb87910eae 0x1aa445a403d8912 0x3ee27d88b9116e 0x132c268872f10a6))) (q (q (w 0x2d403a87a903e2 0xf601e808d016e 0xa7c0c880150932 0x28cc03d818701be) (w 0xc444564105820a 0x1cbc2d388e1126e 0x28cc48a88f70996 0x1ec08b8191002a)) (q (w 0x4de1f686e88213 0x247c49283c11241 0x32b4085413b9246 0xb3c09d81cd0392) (w 0x1dc40d28797059a 0x9141ad803d009e 0x24c007813703c6 0x64400a81f10996))))) (q (q (q (q (w 0x1d43d482750f3a 0x384519848915c2 0x45c08488e1020a 0x3e24c88f700f6) (w 0x192c26588530fbd 0x13e49c8191007b 0x187201ec03d1271 0x6410581a7044a)) (q (w 0x34622f80d0820b 0x1ec084c117014d 0x39a007c00f002a 0x1e6c092407b8db6) (w 0x23405b807b1272 0x214c05d85d70fd2 0x1d440f87a90b4a 0xa7c0d08aeb0a22))) (q (q (w 0x1ee00a80e10156 0x15ac2c883ad1271 0x39c13480368217 0x24e422f8556806f) (w 0x21c07d8e09006e 0x1ec39781f30bb6 0x2342e987e90f52 0x20c14f85d7016e)) (q (w 0x175405580df0bb2 0x2bac288810b0176 0x3840d08075103e 0x2d400a800f1466) (w 0xa7c08580bb0bae 0x28cc57580ab0a22 0x3c0708075103e 0xde24c81a1002a)))) (q (q (q (w 0x175c027860b021d 0x3c01b8a3301c2 0x329a027c8f7002a 0x16c428d8bb91926) (w 0x132c2c8811b0aca 0x13c47b8191007a 0xdc00780151466 0x38408240378932)) (q (w 0x187430c8a1f0ba6 0x1694686403d8416 0xf61058277007a 0x3cc00a800f006e) (w 0x1bc402482f6801f 0x2bac15d85110672 0x540b680e70206 0x3c2448ae102c2))) (q (q (w 0xce402b80f6806f 0xdc13e815b0e22 0x306201bc01502c2 0x175c2de80bb1852) (w 0x6fa024c16d002a 0x28cc024800f026e 0xdc0b6811d01c2 0x15a01bc0e11466)) (q (w 0xfb43748aa50fe6 0x5401b814302b6 0x37cc004403781c2 0xed40fb839a8093) (w 0x37c07482470366 0x34a027c00f006a 0x15e2c881611eb2 0x31b40318059019d))))))) (q (q (q (q (q (q (w 0x9cc17080571b1e 0x56c0bc80430366 0xdc02780350286 0x384519800f002a) (w 0x3444a140378932 0xa3451982bb00b3 0x26bc01b812d0226 0x1264070800f098a)) (q (w 0x16415d800880c7 0x38400784c5135e 0x28cc01b81070226 0x12e6f9804a80b3) (w 0x6440258107052d 0xdc09a80bd00c6 0x3c07080590672 0x12e01b80150212))) (q (q (w 0x16613980810271 0x13a025c4990095 0x162027c04b1466 0xb840674059806a) (w 0x3c9c1d0840f1d06 0x45c08981070092 0x12c0278059006e 0x13c09c800f002a)) (q (w 0x28d428788ac8093 0x33c18a893f128a 0xf414b812700ba 0x3844a08191020e) (w 0x1cc1c78037009e 0x12c01a81b304e6 0x1264024800f002a 0x3c08f8036801f)))) (q (q (q (w 0x169c463400f8786 0x269c00e81f0802b 0x7435d8dc4803b 0x23dc336893d122a) (w 0x3c01ac0750f52 0x2454158893e806f 0x26bc01ec93d1286 0x3c01b8941098a)) (q (w 0x1b9c2d3809a8093 0xe344568071118e 0x14141298645004e 0x23dc49e89430266) (w 0x122450982751102 0x9e48a834b001e 0x94c56286bb08bd 0x26bc49e8943007a))) (q (q (w 0x6448a8941098a 0x24e2024c00f0092 0x48409988c703d2 0x109c10882190236) (w 0x24fc411821f0c92 0x24f448a8253006e 0x26bc39c804911ee 0x1264a0800f098a)) (q (w 0x1df419e88150369 0x24c09781331626 0x1aa432482ab0432 0x24fc411860b04a6) (w 0x13144d7893d128a 0x1e7c58c89150097 0x1244a0803511ee 0x3c3c6854035801e))))) (q (q (q (q (w 0x28ac3b6855301ba 0x56a024c253098a 0xd1c19e8049053e 0x94c3d5838d0672) (w 0x4cc2448a13127a 0x23dc00789150696 0x10cc10740499282 0x1aa42798649071a)) (q (w 0x251449f882304a6 0x12401a404f927a 0x7e2024c6b1006b 0x4bc589833d0df2) (w 0x13cc10882190126 0x24fc41182530c9a 0x23dc49e8943122a 0x122457084c5135e))) (q (q (w 0x3c39c804900b3 0x3c2c6cd884680bb 0x84413c82190556 0x94c27187ef048e) (w 0x24f448a893f0c16 0x26bc39c86c711ee 0x17438a86b1098a 0x7202ec035001e)) (q (w 0xe1a00ec0750f52 0x8fa031c33d074a 0xa8c311877b049e 0x74049812f0556) (w 0x13144d789a70eda 0x284c129806315c2 0x1df479240638912 0x24c09782850556)))) (q (q (q (w 0x2b844d384110eda 0x26bc12986350912 0x1ad46e24071898a 0x24f44a1806300e7) (w 0x1445884063801e 0xd641ba80a90d22 0x18c47b40518eda 0x1c8424b8f6c80c7)) (q (w 0x3bc13d835f09f2 0x95400b84f280f7 0x269c0f880d700f6 0x1bb444680750f52) (w 0x26bc0e2848915c2 0x1ee13a8881098a 0x247c03d86b51c71 0x2494382892314be))) (q (q (w 0x18c48e88f30066 0x3c01b848915c2 0x2522019c05d006a 0x1c2041c09d0d6a) (w 0x14200ec01d0c46 0xd7414380519626 0x132c1c5838d01d6 0x3ddc27984510166)) (q (w 0x1ad44a589510c46 0x7404b809d0122 0x26bc38a86c704a6 0x3c2448a13098a) (w 0x236321882280e3 0x16642b28e750e5a 0x46c0908939119e 0x1d43d489a7143a)))))) (q (q (q (q (q (w 0x1c400784c5135e 0x1c600780710106 0x1db414282a3015d 0x13fc01740838822) (w 0x24e433b86870dca 0x23e4751885d0972 0x334c04186b500de 0x3ddc3f7864308a2)) (q (w 0x23fc4808907158e 0x26bc4348ae100e2 0x3c02484c50912 0xcc38a805d0d8e) (w 0x1df44254033806a 0xc0400b8451050a 0x245200bc4f30146 0xb2c19140338066))) (q (q (w 0x30c208876d0506 0x7fa02ec6c705ba 0xe3419e805d013a 0x245409982530716) (w 0x3c2448a130696 0x23dc0198035127a 0xd614f827c8067 0x162037c451040d)) (q (w 0x16639c80c90c9e 0x25042448ae10095 0xdc48a88f700b2 0x154a025c033001e) (w 0x28ac17f405984a6 0x4a40b94071898a 0xd601a80588107 0xa8c155824b02dd)))) (q (q (q (w 0x28ac0388301134e 0x1cc00e4059898a 0x18c38a88f70d8e 0x3c49e80370096) (w 0xd449e401d922a 0xd60198915001e 0x251402e801300a1 0xa0c305821f127e)) (q (w 0x24f412987ab0106 0x3c2448a130696 0xd6c01a86b111ee 0x4e00e89150066) (w 0xdec3f3823904a1 0xdbc154817d028a 0x4c064818f1692 0x82c0198245001e))) (q (q (w 0x9c4a04013803a 0xd60278940804f 0x26bc48a834b0266 0x23dc2448a13098a) (w 0x3c0098049003a 0x32432780268097 0x7400980490096 0x21c03840138066)) (q (w 0x3ddc03784f2803b 0x94c26289af127e 0xe4c0f88091127a 0x225c4e381910996) (w 0xdc00988f7001e 0x1afc49b4027922a 0xce0078027013a 0x6d201bc09d126d))))) (q (q (q (q (w 0x2c4c643833d0cea 0x25042d3831b1276 0x2b8403a880f118e 0x3b0c09981210912) (w 0x4a415580011026 0x24dc4d3812f001e 0x225c52983030602 0x5fc0a24049801e)) (q (w 0x159467284ab048e 0x302c304404b8b32 0x12c4a186f90dde 0xbfc02c829f06b6) (w 0x294c08d82751102 0x225c4e381f10322 0x122457081331272 0x12e4d38121118e))) (q (q (w 0x3b0c2d381ef1275 0x24dc46389410096 0x1d44078275105e 0x7c40c8800f0242) (w 0xe141c18897138e 0x3a024c9a70092 0x1afc024404b8262 0x9c01986b3127e)) (q (w 0x2d12019c91511ee 0xca024c4870202 0x9a019c0270d72 0x11449d40518d72) (w 0x159c213808f09c2 0x231c16f85991cca 0x9d4430893f1282 0x24e44a28c7f001e)))) (q (q (q (w 0x48403a87a9143a 0xcc02889a70236 0x3c6e28937004e 0x43417d81a8808b) (w 0x8c40ef81e10222 0xfb42e081c711c2 0x231c16f86e9183a 0x6444a1893f1282)) (q (w 0x9d44468861128a 0x1ea40f889a70242 0xdc49b800f00ea 0x1440078033008a) (w 0x1afc47b80270d66 0x6b2013c915004e 0x46c61c403380f2 0x138443e85cb011e))) (q (q (w 0x50c1748d6a806f 0x65c08381010092 0x1461dc8918808b 0x250449b80371275) (w 0x1d3c0a14059801e 0x4040cb81070092 0x17607a82a48093 0x328412c86631791)) (q (w 0x9cc12340638772 0x1be2c880630486 0x350c1c9819100ad 0x1142c88063126e) (w 0x278a02bc00f00de 0x146c66a8e0919be 0x175c30a861907b2 0x16402b80330e76)))))))) (q (q (q (q (q (q (q (w 0x632019c6b9004e 0xe7c46382f3046e 0x39fc2b583a302d2 0x1bd40a3811b133a) (w 0x24dc6e28943058a 0x220449e8941128a 0x16402b803304ea 0xce00780270d72)) (q (w 0x371449d80991271 0x5202bc941126e 0x371449c81470bf6 0x3c03a87a9126e) (w 0x135c4268614802b 0x16675b8da908de 0x117c1c9812b00f9 0x24dc6e28939058a))) (q (q (w 0xcc03a880f127a 0x23dc35c866d001e 0x24ec01b80568067 0x15a40ee4037926e) (w 0x3a02bc14d0332 0x131a01bc941006e 0x192031c26d088a 0x19613981b30102)) (q (w 0x245dc81770d81 0x1be00782210fd2 0x22b443084e50d45 0xb4642806f05be) (w 0x14403289450b22 0x231a037c93f001e 0x269c0a3812310a6 0xdc314806f1272)))) (q (q (q (w 0x3c04e80270066 0x1b040e78af880df 0x1bc49b40738fd2 0x1be019800f04ce) (w 0x5402582650375 0x46c01b827300ca 0x24dc1c9819110fa 0x3c0138075101e)) (q (w 0xbec0a140158066 0x71c470823503c2 0x1ba460e83ed0b82 0x6444468015128a) (w 0x250c1c9814704ea 0x3c49b8dc5127e 0x99c03780370066 0x13d200ac033001e))) (q (q (w 0x544a0403380f6 0xde064864e802b 0x1acc00ac01511ed 0x204c01c81b48097) (w 0xe84000877d0672 0x35c00b824904aa 0x294c570811b01ca 0x122443e839307aa)) (q (w 0x24ec49e860b112e 0x1c5449b8dc5127e 0x5401386b10d8e 0x962000c04b001e) (w 0x2f412382490772 0x39406b82d9002e 0x21f41c98a530236 0x24fc49e860b112e))))) (q (q (q (q (w 0xe604e80290e2a 0x3c13986b10d8e 0x540138001126e 0xce40fc40018096) (w 0x9246b983a10dfa 0x46c06b80e5002e 0x225c43e839314a6 0x182c4a280390592)) (q (w 0x27438a893f127a 0x24dc00786c70d62 0x54013804b0002 0x29cc37b81f88003) (w 0x2c0d187710672 0x2141ea85f70006 0x2e03a8a0f1286 0x7942eb80591271))) (q (q (w 0x394005893b126e 0xe4c06b880f0322 0x24fc305807510fa 0x24dc00789450d62) (w 0x182c019400b927a 0x2c37a86b1127e 0xdf46e2893d1286 0x12c0078015004e)) (q (w 0x1aec000c8f70002 0x6c13880088017 0x9c005821d001e 0x44c0ed40158002) (w 0x3c00d8009052e 0x7c40c88030802f 0x9d444680750f52 0x2e92018c79f16d6)))) (q (q (q (w 0xbe4178821f1572 0x11bc3548031010e 0x1afc050893d0c16 0x9d4430800f1282) (w 0x24fc4a2879f16d6 0x54000800b0d6a 0x6c14b81da8017 0x1afc0004015801e)) (q (w 0x435d80168063 0xe8c7504017804e 0x250435085590492 0x15ac4a1893f127a) (w 0x1aec00b80c507f2 0x40188489110e 0x435a800b004e 0x6bc078839a8003))) (q (q (w 0x3d4004811301f2 0x2e00d82970362 0x672000c00111ed 0x1542178d8f01c6) (w 0x1384643808f08de 0x646e9893b0382 0x343200bc1910696 0x5c0fa402784ee)) (q (w 0x1ea449b8dc51282 0x16f200bc075101e 0x23c237854d0386 0x24ec08b857d190e) (w 0x371449b80171ba6 0xd2c03a880f1282 0x9dc0538000802f 0x3c000820b002e)))))) (q (q (q (q (q (w 0x362018c6b3002f 0x6e401f80c103b2 0x363c0eb8cd1000a 0xcc426b846f0b7a) (w 0x374c0af8117011e 0xd2c21680190416 0x12840134033813a 0x24f4105800f0066)) (q (w 0x5c49b82dd0062 0x9e35f80178002 0x4c35d802b0029 0x46e98117004e) (w 0x40538013802e 0x4c000820b04ee 0x320c03f400191ee 0x4e000893902ea))) (q (q (w 0x814101801f017d 0x2403481ec802f 0x8840ba8b4d04b6 0xb4000800f023e) (w 0x1ae4314800f1272 0x31b40ba8008804f 0x4007811f04e2 0x435c805100da)) (q (w 0x4a013c0270057 0x408f8a310092 0x21c01d89408027 0xce0a582090063) (w 0x9c007801304cd 0x240e784248027 0x3c1108077169a 0x1ae40078629005a)))) (q (q (q (w 0xd5c0d140279272 0x9c016c003000a 0x47c35c8037001e 0xaf411e40278002) (w 0x3c0fe80170012 0xe6028806d0d72 0x18c642866b11c9 0x1b449c80570012)) (q (w 0x3c35c802700a2 0xcc12d40278002 0x24e4012829f023e 0x14c11e403f9d86) (w 0x40a987870406 0x9c01f8939023e 0x4e000800f0026 0x24115809f17e5))) (q (q (w 0x40078221082e 0x408f800f005a 0x3d3c03840278a8e 0xb6761825b053e) (w 0x3c05f8d570411 0x1c0d18005007f 0x12e000800f005a 0x1560008027023e)) (q (w 0x10c14f801d0411 0x3c01c81a30426 0x47c028806d0d72 0xdc02a802b1d86) (w 0x4c000800f0d72 0x15f42b98722803b 0x24ec22f88c7089a 0x240e5802b8a8e))))) (q (q (q (q (w 0x4111801d0026 0xe4342802a8073 0xe600e80130002 0x9e0098037004d) (w 0x4013811f0071 0x974692823c804f 0x5c01f80bf0012 0x9200bc00f0002)) (q (w 0x1401bc25b053e 0x40078223002e 0x9c761801d0096 0x5e000811f001e) (w 0xa5c013c68302b5 0x99c007804900be 0x1740144039801e 0x5c133811f0072))) (q (q (w 0x3c0098547003a 0x88400440138002 0x9bc06d4017801e 0x128c069865b008e) (w 0x16f459a855b0a36 0x1a40bd805b0336 0x82410a800704b6 0x4c0078017013e)) (q (w 0x1ae400081710046 0x15dc49d401d9272 0x812011c937128a 0xe604f82090162) (w 0x151c01c86b9002d 0x94200bc001003a 0x76c12d8357048a 0xe400b8005008f)))) (q (q (q (w 0x3c00e85470d72 0x37ac00440178002 0x4111800f017e 0x3c01f81da803b) (w 0x1c01640398002 0x1ae400b800f0072 0xe4002802c8073 0x24e200bc00f002e)) (q (w 0x72c019802b8056 0x1a140b8802a805b 0x4111802d0012 0x99c007402b802e) (w 0xfa015c0170056 0xa7c12d815b000e 0x3b0c00b8001004a 0xda016c00f0056))) (q (q (w 0xac01680051d86 0x408f800f002e 0x54c01889de802f 0x10c0fd815a8057) (w 0x24fa016c09f0412 0x251449d80d5008a 0xac016827510c2 0x400b80130012)) (q (w 0x8c470402b801e 0x2502011c941033e 0x53c104802d9222 0x3c011802b0063) (w 0x47c00b80130002 0x5e35f80138002 0x144c49f85c11dcd 0x1d450788ad01aa))))))) (q (q (q (q (q (q (w 0x4a011c27510c2 0x1343c1402b830a 0x32c22b852b001a 0x13b42898a0b019a) (w 0x2e46cc8e3309ce 0x1c43c98a0f14a6 0x3b0c03a889704ea 0x52c1048087015a)) (q (w 0x822006c94101c6 0x68c0cc8d571ada 0x4003800f0d76 0x1aec226804e8067) (w 0x24ec48a80230396 0x225c3f18941128a 0x24e40198489110e 0x5c009800f001a))) (q (q (w 0x16ca006c0010056 0x24ec22688c70ae6 0x335c09e80179272 0x4c000800d1982) (w 0x52006c001023e 0x4c10e800b8016 0x36000811f001a 0x88413f86830475)) (q (w 0x6f40048d5701fa 0x81400f8019001e 0x4e000820b0406 0x32011c1d5126d) (w 0x2dcc27840138026 0x4c015ce3b015a 0x41018205003e 0x408f800d0416)))) (q (q (q (w 0x283c44c893a801b 0x82403a85c10282 0x1a40308d8f03da 0x34000800904b6) (w 0xce006806a8027 0x1c0e580bf1a49 0x824043803a806f 0x250401989390296)) (q (w 0x19a009c0010026 0x4f449c83f71716 0x2444104811b02a2 0x24ec48a857d1286) (w 0x400980051282 0x1f545444013801a 0x400d80091606 0x1aec35f803c8037))) (q (q (w 0x340078489110e 0x408f89410026 0x24e4005806a8027 0x4c0068001022a) (w 0x2c00280308017 0x408f80130002 0x258427c818a8017 0x11bc2e089371052)) (q (w 0xb1c1fb823b03ce 0xfb4004803701fa 0x340078201037a 0x81400f80870032) (w 0x2c105811f0406 0x7c01589410002 0x408f8203040a 0xdc2005c00b0416))))) (q (q (q (q (w 0x3606d832f0dbe 0x1acc02985e1005d 0x8f42c3800c8027 0x146c0a080410026) (w 0x7b410482050ab6 0x16c0308d8f0b7e 0x412d800900d2 0x1484147400d8016)) (q (w 0x5a015c14b0d66 0x2c006802b006e 0x2622006c00f0002 0x46c194883b0656) (w 0x246a00bc8970fc6 0x1f8c359801708ea 0x46c0a088971716 0x363c0f682090b82))) (q (q (w 0x96c004806900c2 0x5e0058001001e 0xae00082230011 0x882006c00d002d) (w 0x3c006800b0d62 0x5e358800a801b 0x11a017c76d1279 0x14001800f002e)) (q (w 0x35fc372400d801a 0x22c40e874f13c6 0x1acc0a989df1406 0x3fc2d989568063) (w 0x9fc02180888067 0xc40de81d30412 0x24140801102fe 0x1acc000800f0442)))) (q (q (q (w 0x8f40c08e8e8023 0x31b410482030516 0x44001814f02ce 0x884006800b00a6) (w 0x46000800f002e 0xfdc49d86b30065 0x9fc08d813f0086 0x363c0de80690412)) (q (w 0xc6110811518da 0x4c1068f3b03d5 0xa6a009c24d0052 0xf145948d7f103a) (w 0x4c46889910b5a 0x3a3c0c0823d1932 0x80c145851b017a 0x2bac63681db0412))) (q (q (w 0xc4001814f02ce 0x400782210022 0x3600b800d0016 0x2e00686b50015) (w 0x2a006c2510285 0x31b2005c001023e 0x96a008c221037a 0x5c008401380c2)) (q (w 0x82c000800f040a 0x408f800b0032 0x86c06384f0802f 0x80c102801f015a) (w 0x5c08f820b1c76 0x812005c0010016 0x4c0234017814a 0x8cc0cb80088027)))))) (q (q (q (q (q (w 0x741178a9e8033 0x7600580010056 0x361435880450011 0x133400c85d7003a) (w 0x80a00cc00b1b6e 0x3f400ec0bf045e 0x355c013401f9b12 0x7c11d822f0406)) (q (w 0x2c00c81b70056 0x9a014c001001e 0x7c11d8029007e 0x6dc005800f0056) (w 0x82200fc0010032 0x6dc00f8773003a 0x2c000800f0032 0x7605f82088033))) (q (q (w 0x6200fc6b10059 0x1a43a340198d76 0x9e005800904b6 0x2c00089bf0011) (w 0x24dc16f89448053 0x2343724031927e 0x140401286ad062a 0x1a7c039829f02f6)) (q (w 0x4023825b0d66 0x2c0078489110e 0xa413a88610062 0x96013800f0032) (w 0x940ae80110411 0x9600780190002 0x9200ec22f0039 0x9600780190442)))) (q (q (q (w 0x197c14487c71dfd 0x99c12c80ed155e 0x9e00780510772 0x175c2fe8b6f0619) (w 0x9c4198661154a 0x400589bf00da 0x24fc2878940804f 0x3b0c49b8945115a)) (q (w 0x3d3c72480228053 0x26fc01440238d66 0x244df80270046 0x2c00c8025022a) (w 0x72013c00f0002 0x9c0038ceb0292 0x2c000800f004a 0x2200dc01b000f))) (q (q (w 0x1c00d815d1f66 0x66455240098002 0x2400c800b001e 0x1afc35a80348013) (w 0x221c44b87e3001e 0x24e422689150912 0x6c00c8009000e 0x1e00c8007002a)) (q (w 0x263a004c59119b5 0xc02381191b6e 0x40a88005001e 0x5a00ac0070016) (w 0x3d3c0174017845e 0x1ae400b800f122a 0x1412d829f0016 0x1404a8001000e))))) (q (q (q (w 0x3c0238015000e 0x5600380050006 0x24008801f0411 0x53c1048cc1000a) (w 0x3c5c9828a8013 0x6600082090016 0xc00c80230059 0x8246608017000a)) (q (w 0x2c0038015029e 0x32002c00f0002 0xe843708b291aa2 0x5c001828b1d42) (w 0x53c10480210526 0x82400480050022 0x1c00a814f1982 0xe0058001001e))) (q (w 0x80c09e802b0025 0x1104116820504d6 0xc00780010016 0x1023e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h95 h96 h97 h109 h111 h119 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3651,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z772 u111 111),Z1534,Z2435⟩,⟨⟨(R Z296 u66 66),Z3858,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z974 18),Z1888,Z2736⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1154 u55 55),Z2054,Z2978⟩,⟨Z610,Z1344,Z2241,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z798 u32 32),(R u98 Z1736 98),Z2488⟩,⟨⟨Z329,Z3895,Z329,Z329⟩,Z1025,(R u98 Z1938 98),Z2793⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,(R Z1203 u32 32),(R u109 Z2103 109),(R Z3094 u59 59)⟩,⟨Z646,(R (R Z1393 u95 95) u123 123),Z2266,Z3460⟩⟩,⟨⟨⟨Z186,Z3787,Z186,Z186⟩,(R u82 Z906 82),Z1790,(R Z2644 u123 123)⟩,⟨⟨Z352,Z3919,Z352,Z352⟩,(R Z1070 u81 81),(R Z1984 u55 55),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z545,(R (R Z4075 u32 32) u96 96),Z545,Z545⟩,(R u57 Z1245 57),(R u98 Z2160 98),Z3196⟩,⟨Z671,(R Z1441 u96 96),Z2329,Z3506⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,Z949,(R u98 Z1836 98),Z2692⟩,⟨⟨Z405,(R (R Z3946 u32 32) u96 96),Z405,Z405⟩,(R u82 Z1113 82),Z2019,Z2897⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3246 63)⟩,⟨Z721,(R Z1494 u95 95),(R u109 Z2364 109),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3682,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z776 u95 95) u111 111),Z1546,Z2460⟩,⟨⟨Z307,Z3866,Z307,Z307⟩,(R u82 Z997 82),(R Z1901 u97 97),Z2755⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,(R u119 Z1165 119),Z2058,Z3007⟩,⟨Z614,(R Z1364 u59 59),Z2250,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,Z807,Z1751,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121)⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,Z1038,(R u98 Z1948 98),(R Z2800 u114 114)⟩,⟨⟨Z524,Z4053,Z524,Z524⟩,Z1215,(R u34 Z2125 34),Z3113⟩,⟨(R u109 Z651 109),Z1404,Z2270,Z3465⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3799,(R Z193 u66 66),(R Z193 u66 66)⟩,Z917,(R Z1795 u97 97),Z2654⟩,⟨⟨Z373,Z3928,Z373,Z373⟩,Z1076,(R u119 Z1990 119),Z2871⟩,⟨⟨Z550,Z4108,Z550,Z550⟩,(R u57 Z1254 57),Z2172,(R Z3201 u61 61)⟩,⟨Z692,Z1452,Z2344,Z3538⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,Z961,(R u98 Z1840 98),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z421 1),Z3955,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1120 82),Z2026,(R u57 Z2922 57)⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨Z729,(R Z1498 u125 125),Z2369,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,Z781,(R u63 Z1566 63),Z2476⟩,⟨⟨Z314,Z3875,Z314,Z314⟩,(R u82 Z1007 82),(R u34 Z1911 34),Z2762⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u119 Z1174 119),Z2064,(R (R Z3015 u114 114) u121 121)⟩,⟨Z618,Z1370,Z2255,Z3392⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,Z814,Z1765,Z2604⟩,⟨⟨Z341,Z3907,Z341,Z341⟩,(R Z1048 u17 17),Z1958,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z530,Z4060,Z530,Z530⟩,(R Z1229 u96 96),(R u34 Z2135 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z656,(R Z1420 u32 32),(R u109 Z2309 109),Z3488⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3805,(R u1 Z207 1),(R u1 Z207 1)⟩,Z934,(R u34 Z1802 34),Z2665⟩,⟨⟨Z395,Z3935,Z395,Z395⟩,(R u18 Z1083 18),(R u119 Z2000 119),(R Z2881 u55 55)⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,Z1267,(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z704,(R Z1469 u61 61),(R Z2354 u45 45),Z3543⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3835,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z965 u81 81),Z1855,Z2707⟩,⟨⟨(R u65 Z434 65),Z3960,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1132,Z2041,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,(R u82 Z1325 82),Z2229,Z3317⟩,⟨Z748,Z1507,Z2375,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,Z788,(R u63 Z1572 63),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,(R u82 Z1011 82),(R u34 Z1924 34),(R Z2779 u50 50)⟩,⟨⟨(R Z511 u66 66),Z4039,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1188,(R (R Z2086 u33 33) u45 45),Z3087⟩,⟨Z630,(R (R Z1389 u95 95) u123 123),Z2259,Z3432⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,(R Z824 u96 96),Z1779,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z345,Z3914,Z345,Z345⟩,Z1058,Z1971,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z541,(R (R Z4068 u32 32) u96 96),Z541,Z541⟩,Z1235,(R u98 Z2152 98),Z3177⟩,⟨(R u109 Z660 109),Z1429,(R (R u109 Z2324 109) u111 111),Z3496⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z938 u17 17),(R u98 Z1826 98),Z2681⟩,⟨⟨Z401,Z3940,Z401,Z401⟩,(R u82 Z1103 82),Z2013,(R u119 Z2888 119)⟩,⟨⟨Z560,Z4123,Z560,Z560⟩,(R (R Z1286 u81 81) u121 121),Z2198,(R Z3228 u125 125)⟩,⟨Z717,Z1478,(R u109 Z2359 109),Z3572⟩⟩,⟨⟨⟨Z282,Z3841,Z282,Z282⟩,Z970,(R u109 Z1880 109),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1141,Z2046,(R u57 Z2969 57)⟩,⟨Z600,(R u82 Z1332 82),Z2235,Z3323⟩,⟨Z752,Z1520,(R u63 Z2392 63),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z773 u95 95) u111 111),Z1535,Z2456⟩,⟨⟨(R Z298 u66 66),Z3859,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),(R u109 Z1892 109),(R u119 Z2742 119)⟩,⟨⟨(R u65 Z452 65),Z3977,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1155 u55 55),Z2055,(R Z2991 u50 50)⟩,⟨Z611,Z1349,Z2242,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z802 u32 32),(R u98 Z1739 98),(R u57 Z2499 57)⟩,⟨⟨Z330,Z3896,Z330,Z330⟩,Z1027,(R u98 Z1942 98),Z2794⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,(R Z1208 u32 32),(R (R Z2114 u97 97) u121 121),(R Z3096 u59 59)⟩,⟨Z647,Z1394,Z2267,Z3462⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3789,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z907 82),Z1791,Z2647⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,(R Z1071 u81 81),Z1985,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z546,(R (R Z4077 u32 32) u96 96),Z546,Z546⟩,Z1247,(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨Z674,(R Z1442 u96 96),Z2341,Z3524⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,Z951,(R u98 Z1837 98),Z2693⟩,⟨⟨Z406,Z3949,Z406,Z406⟩,(R u82 Z1114 82),Z2020,Z2898⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u18 Z1299 18),(R Z2218 u111 111),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z722,(R (R Z1495 u95 95) u125 125),(R u109 Z2365 109),Z3579⟩⟩⟩,⟨⟨⟨⟨Z88,Z3683,Z88,Z88⟩,Z777,(R Z1547 u96 96),Z2461⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,(R u82 Z998 82),Z1905,Z2756⟩,⟨⟨(R Z483 u2 2),(R (R Z4019 u32 32) u96 96),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1167,Z2059,Z3010⟩,⟨Z615,(R Z1366 u59 59),Z2252,Z3341⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,Z808,Z1752,Z2594⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,Z1039,(R u98 Z1949 98),(R Z2802 u114 114)⟩,⟨⟨Z525,Z4054,Z525,Z525⟩,Z1218,(R u34 Z2128 34),Z3117⟩,⟨Z652,Z1410,Z2271,Z3467⟩⟩,⟨⟨⟨Z194,Z3800,Z194,Z194⟩,Z922,(R Z1796 u97 97),Z2655⟩,⟨⟨Z377,Z3929,Z377,Z377⟩,(R u18 Z1077 18),(R u119 Z1994 119),Z2872⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,(R Z1256 u17 17),Z2174,Z3220⟩,⟨Z694,Z1453,Z2345,Z3539⟩⟩,⟨⟨⟨Z244,Z3831,Z244,Z244⟩,Z962,(R u98 Z1841 98),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z423 1),Z3956,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,Z2028,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z585,Z4157,Z585,Z585⟩,(R u82 Z1319 82),Z2223,(R u63 Z3269 63)⟩,⟨Z735,(R (R Z1499 u95 95) u125 125),Z2370,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3703,(R u1 Z101 1),(R u1 Z101 1)⟩,Z782,(R u63 Z1568 63),Z2479⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,(R u82 Z1008 82),(R u34 Z1916 34),Z2767⟩,⟨⟨Z498,Z4034,Z498,Z498⟩,(R Z1176 u95 95),(R u57 Z2067 57),(R (R Z3016 u114 114) u121 121)⟩,⟨Z619,Z1375,Z2256,Z3397⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3760,(R Z165 u2 2),(R Z165 u2 2)⟩,Z816,Z1766,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z342,Z3909,Z342,Z342⟩,Z1051,Z1962,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z531,Z4061,Z531,Z531⟩,(R Z1230 u96 96),(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨(R u109 Z657 109),Z1423,(R u109 Z2311 109),Z3489⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3806,(R u1 Z211 1),(R u1 Z211 1)⟩,Z935,(R u34 Z1810 34),(R Z2671 u50 50)⟩,⟨⟨Z397,Z3936,Z397,Z397⟩,(R u18 Z1087 18),(R u119 Z2003 119),(R Z2883 u55 55)⟩,⟨⟨Z557,Z4115,Z557,Z557⟩,Z1273,(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z711,(R Z1470 u61 61),(R u109 Z2356 109),Z3547⟩⟩,⟨⟨⟨Z275,Z3837,Z275,Z275⟩,(R Z966 u81 81),Z1868,Z2710⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1135,Z2042,Z2965⟩,⟨⟨Z596,Z4163,Z596,Z596⟩,(R u82 Z1328 82),Z2230,Z3318⟩,⟨Z749,Z1509,Z2381,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,Z790,(R u63 Z1573 63),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z319,Z3884,Z319,Z319⟩,(R u82 Z1012 82),(R u98 Z1932 98),Z2781⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1189,(R u109 Z2091 109),Z3091⟩,⟨Z632,(R (R Z1390 u95 95) u123 123),Z2261,Z3445⟩⟩,⟨⟨⟨Z176,Z3774,Z176,Z176⟩,(R Z826 u96 96),Z1780,(R u119 Z2626 119)⟩,⟨⟨Z346,Z3916,Z346,Z346⟩,Z1063,(R Z1979 u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z542,(R (R Z4070 u32 32) u96 96),Z542,Z542⟩,Z1236,(R u98 Z2154 98),Z3191⟩,⟨(R u109 Z663 109),Z1430,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3498⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z940 u17 17),(R u98 Z1827 98),Z2682⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,(R u82 Z1107 82),Z2014,(R u119 Z2889 119)⟩,⟨⟨Z561,Z4135,Z561,Z561⟩,Z1288,Z2200,(R Z3229 u128 128)⟩,⟨Z718,Z1479,(R u109 Z2361 109),Z3574⟩⟩,⟨⟨⟨Z283,Z3842,Z283,Z283⟩,(R u18 Z971 18),Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z446 65),Z3970,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1146,Z2051,(R u57 Z2971 57)⟩,⟨Z603,(R u82 Z1334 82),Z2236,Z3325⟩,⟨Z755,(R Z1526 u32 32),(R u63 Z2399 63),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z774 u95 95) u111 111),Z1536,Z2458⟩,⟨⟨(R Z299 u66 66),Z3860,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z983 18),(R u109 Z1893 109),(R Z2751 u125 125)⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,(R u119 Z1159 119),Z2056,Z3003⟩,⟨Z612,Z1355,Z2243,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R u65 Z128 65),(R u65 Z128 65)⟩,Z804,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,Z1032,(R u98 Z1943 98),Z2795⟩,⟨⟨Z521,Z4049,Z521,Z521⟩,Z1211,Z2117,Z3111⟩,⟨(R u109 Z648 109),Z1398,Z2268,Z3463⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3792,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z910 82),Z1792,Z2652⟩,⟨⟨Z359,Z3924,Z359,Z359⟩,(R Z1072 u81 81),(R u119 Z1987 119),(R u119 Z2855 119)⟩,⟨⟨Z547,(R (R Z4078 u32 32) u96 96),Z547,Z547⟩,(R u57 Z1248 57),(R u98 Z2163 98),(R Z3199 u61 61)⟩,⟨Z680,(R Z1446 u96 96),Z2342,Z3525⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,Z952,(R u98 Z1838 98),(R Z2694 u114 114)⟩,⟨⟨(R u1 Z417 1),Z3950,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),Z2021,(R Z2911 u128 128)⟩,⟨⟨Z571,Z4153,Z571,Z571⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨Z723,(R (R Z1496 u95 95) u125 125),Z2367,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,Z778,(R Z1548 u96 96),Z2472⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,(R u82 Z999 82),(R u34 Z1906 34),Z2757⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,(R u119 Z1168 119),Z2060,(R (R Z3012 u114 114) u121 121)⟩,⟨Z616,(R Z1367 u59 59),Z2253,Z3352⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z810,Z1763,Z2597⟩,⟨⟨Z335,(R (R Z3903 u32 32) u96 96),Z335,Z335⟩,Z1043,(R u98 Z1950 98),(R Z2804 u114 114)⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,Z1224,(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u109 Z653 109),Z1414,Z2275,Z3470⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3801,(R u1 Z200 1),(R u1 Z200 1)⟩,Z924,Z1799,Z2656⟩,⟨⟨Z378,Z3931,Z378,Z378⟩,(R u18 Z1081 18),(R u119 Z1996 119),Z2877⟩,⟨⟨Z554,Z4110,Z554,Z554⟩,Z1262,Z2179,Z3222⟩,⟨Z695,Z1455,Z2348,Z3540⟩⟩,⟨⟨⟨Z249,Z3832,Z249,Z249⟩,Z963,Z1850,Z2700⟩,⟨⟨(R u1 Z424 1),Z3957,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1129,Z2031,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z590,Z4158,Z590,Z590⟩,(R u82 Z1322 82),Z2224,(R u63 Z3270 63)⟩,⟨Z746,Z1500,Z2371,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3706,(R u1 Z102 1),(R u1 Z102 1)⟩,Z784,(R u63 Z1569 63),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z316,Z3881,Z316,Z316⟩,(R u82 Z1009 82),(R u34 Z1917 34),Z2768⟩,⟨⟨(R Z509 u66 66),(R (R Z4035 u32 32) u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1182,(R u57 Z2074 57),Z3071⟩,⟨Z620,Z1381,Z2257,Z3399⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,Z818,(R Z1768 u33 33),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z343,Z3912,Z343,Z343⟩,Z1052,Z1965,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,(R Z1232 u96 96),(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z658,Z1424,(R u109 Z2320 109),Z3491⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3809,(R u1 Z212 1),(R u1 Z212 1)⟩,Z936,(R u34 Z1813 34),(R Z2673 u50 50)⟩,⟨⟨Z399,Z3938,Z399,Z399⟩,(R u18 Z1089 18),(R Z2006 u111 111),(R Z2884 u55 55)⟩,⟨⟨Z558,Z4120,Z558,Z558⟩,(R (R Z1283 u81 81) u121 121),(R Z2195 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z713,(R Z1471 u61 61),(R u109 Z2357 109),Z3553⟩⟩,⟨⟨⟨Z276,Z3839,Z276,Z276⟩,(R Z967 u81 81),(R (R Z1874 u33 33) u45 45),Z2719⟩,⟨⟨(R u65 Z440 65),Z3965,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1137,Z2044,(R u57 Z2966 57)⟩,⟨⟨Z597,Z4164,Z597,Z597⟩,(R u82 Z1329 82),Z2231,Z3319⟩,⟨Z750,Z1510,(R u63 Z2388 63),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,Z792,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z320,Z3885,Z320,Z320⟩,Z1021,(R u98 Z1936 98),Z2787⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,Z1192,Z2094,(R Z3092 u59 59)⟩,⟨(R Z643 u45 45),(R Z1391 u123 123),Z2262,Z3451⟩⟩,⟨⟨⟨Z184,Z3784,Z184,Z184⟩,(R Z829 u96 96),Z1781,(R u119 Z2627 119)⟩,⟨⟨Z347,Z3917,Z347,Z347⟩,Z1064,(R Z1982 u55 55),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z543,(R (R Z4073 u32 32) u96 96),Z543,Z543⟩,(R u57 Z1239 57),(R u98 Z2157 98),Z3194⟩,⟨(R u109 Z664 109),Z1436,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3500⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z941 u17 17),(R u98 Z1828 98),Z2690⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,(R u82 Z1108 82),Z2016,(R u119 Z2891 119)⟩,⟨⟨Z562,Z4136,Z562,Z562⟩,(R u18 Z1290 18),Z2205,(R u63 Z3235 63)⟩,⟨Z719,Z1481,(R u109 Z2362 109),Z3575⟩⟩,⟨⟨⟨Z287,Z3849,Z287,Z287⟩,(R u18 Z972 18),(R u109 Z1886 109),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1151 u55 55),Z2052,(R u57 Z2972 57)⟩,⟨Z608,Z1341,Z2239,Z3327⟩,⟨Z761,Z1532,(R u63 Z2401 63),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z775 u95 95) u111 111),Z1545,Z2459⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,(R u18 Z985 18),(R u109 Z1898 109),Z2753⟩,⟨⟨Z460,Z3980,Z460,Z460⟩,(R u119 Z1162 119),Z2057,Z3004⟩,⟨Z613,(R Z1363 u59 59),Z2247,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R u65 Z129 65),(R u65 Z129 65)⟩,Z805,Z1746,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121)⟩,⟨⟨Z332,Z3900,Z332,Z332⟩,Z1037,(R u98 Z1944 98),Z2799⟩,⟨⟨Z522,(R (R Z4050 u32 32) u96 96),Z522,Z522⟩,Z1214,(R u34 Z2122 34),Z3112⟩,⟨Z650,Z1403,Z2269,Z3464⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3793,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),Z2653⟩,⟨⟨Z362,(R (R Z3925 u32 32) u96 96),Z362,Z362⟩,(R Z1074 u81 81),Z1988,Z2859⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,(R u57 Z1251 57),Z2170,(R Z3200 u61 61)⟩,⟨Z681,Z1447,Z2343,Z3536⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,Z960,(R u98 Z1839 98),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z420 1),Z3952,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1119 82),Z2025,(R u57 Z2921 57)⟩,⟨⟨Z574,Z4154,Z574,Z574⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨Z724,(R (R Z1497 u95 95) u125 125),Z2368,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3686,(R u1 Z99 1),(R u1 Z99 1)⟩,Z779,(R Z1552 u96 96),Z2474⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,(R u82 Z1000 82),(R u34 Z1910 34),Z2761⟩,⟨⟨Z489,Z4030,Z489,Z489⟩,(R u119 Z1171 119),Z2063,(R (R Z3013 u114 114) u121 121)⟩,⟨Z617,Z1369,Z2254,Z3380⟩⟩,⟨⟨⟨Z146,Z3758,Z146,Z146⟩,Z812,Z1764,Z2598⟩,⟨⟨Z340,Z3906,Z340,Z340⟩,(R Z1044 u17 17),Z1955,(R Z2805 u114 114)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,Z1227,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u109 Z654 109),(R Z1415 u32 32),(R u109 Z2307 109),Z3473⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3803,(R u1 Z206 1),(R u1 Z206 1)⟩,Z926,(R u34 Z1801 34),Z2664⟩,⟨⟨Z383,Z3934,Z383,Z383⟩,(R u18 Z1082 18),Z1997,(R Z2880 u55 55)⟩,⟨⟨Z555,Z4112,Z555,Z555⟩,Z1264,Z2185,Z3223⟩,⟨Z700,Z1464,(R Z2351 u45 45),Z3542⟩⟩,⟨⟨⟨Z261,Z3833,Z261,Z261⟩,(R Z964 u81 81),Z1852,Z2706⟩,⟨⟨(R u1 Z426 1),Z3959,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1130,Z2039,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,(R u82 Z1323 82),Z2228,(R u63 Z3272 63)⟩,⟨Z747,Z1506,Z2374,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,Z786,(R u63 Z1571 63),(R Z2483 u111 111)⟩,⟨⟨Z317,Z3882,Z317,Z317⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R Z2778 u50 50)⟩,⟨⟨(R Z510 u66 66),Z4038,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1186,(R u57 Z2080 57),Z3085⟩,⟨Z621,(R Z1388 u95 95),Z2258,Z3412⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,Z821,Z1777,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z344,Z3913,Z344,Z344⟩,Z1057,Z1969,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z539,(R (R Z4067 u32 32) u96 96),Z539,Z539⟩,(R Z1233 u96 96),(R u98 Z2151 98),(R Z3123 u128 128)⟩,⟨(R u109 Z659 109),Z1428,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3495⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,Z937,(R u34 Z1814 34),Z2678⟩,⟨⟨Z400,Z3939,Z400,Z400⟩,(R u18 Z1094 18),Z2011,(R u119 Z2886 119)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,(R (R Z1285 u81 81) u121 121),(R Z2196 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z716,(R Z1473 u61 61),(R u109 Z2358 109),Z3559⟩⟩,⟨⟨⟨Z281,Z3840,Z281,Z281⟩,(R Z969 u81 81),(R (R Z1877 u33 33) u45 45),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z441 65),(R (R Z3966 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1140,Z2045,(R u57 Z2968 57)⟩,⟨⟨Z598,Z4167,Z598,Z598⟩,(R u82 Z1331 82),Z2233,Z3321⟩,⟨Z751,Z1519,(R u63 Z2390 63),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,Z795,(R u98 Z1735 98),(R Z2487 u128 128)⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,Z1023,(R u98 Z1937 98),Z2788⟩,⟨⟨Z517,Z4045,Z517,Z517⟩,Z1201,(R u109 Z2097 109),(R Z3093 u59 59)⟩,⟨Z645,(R (R Z1392 u95 95) u123 123),Z2265,Z3456⟩⟩,⟨⟨⟨Z185,Z3786,Z185,Z185⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,(R u119 Z2639 119)⟩,⟨⟨Z349,Z3918,Z349,Z349⟩,Z1069,(R Z1983 u55 55),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z544,(R (R Z4074 u32 32) u96 96),Z544,Z544⟩,(R u57 Z1242 57),(R u98 Z2158 98),Z3195⟩,⟨Z665,Z1440,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,Z948,(R u98 Z1829 98),Z2691⟩,⟨⟨Z404,Z3945,Z404,Z404⟩,(R u82 Z1109 82),Z2017,(R u119 Z2892 119)⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,(R u18 Z1293 18),Z2211,(R u63 Z3236 63)⟩,⟨Z720,Z1490,(R u109 Z2363 109),Z3577⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,(R u18 Z973 18),(R u109 Z1887 109),(R u119 Z2729 119)⟩,⟨⟨(R u65 Z449 65),Z3975,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1153 u55 55),Z2053,Z2977⟩,⟨Z609,Z1342,Z2240,Z3328⟩,⟨(R Z771 u95 95),Z1533,(R u63 Z2402 63),Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

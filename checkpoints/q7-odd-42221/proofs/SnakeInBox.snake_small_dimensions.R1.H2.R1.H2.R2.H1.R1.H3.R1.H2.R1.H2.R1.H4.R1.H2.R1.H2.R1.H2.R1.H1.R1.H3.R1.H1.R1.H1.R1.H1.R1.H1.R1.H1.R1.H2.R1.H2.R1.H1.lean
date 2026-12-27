import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 6510223377) (lf 3178785) (lf 141839281831940)) (node (lf 1261025489527668744) (lf 139103322218653) (lf 3375473) (lf 1261025489527668744)) (node (lf 4094042149) (lf 1925227) (lf 125357211287616) (lf 4094042149)) (node (lf 1432179870104141854) (lf 8523833435) (lf 1432179870104141854) (lf 1432179870104141854))) (node (node (lf 1188989885118226436) (lf 188024407965766) (lf 3473729) (lf 1188989885118226436)) (node (lf 6375858207) (lf 140202833862815) (lf 3375485) (lf 6375858207)) (node (lf 401455) (lf 138554371817700) (lf 138553498501216) (lf 401455)) (node (lf 55531042054213) (lf 14093884496544902529118) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 14026940553) (lf 1008925627771322520) (lf 3244369) (lf 14026940553)) (node (lf 53330676293657) (lf 1876069) (lf 116558433779736) (lf 53330676293657)) (node (lf 12617949348) (lf 1657385143260479536) (lf 12617949348) (lf 12617949348)) (node (lf 1884359) (lf 141304224555201) (lf 1884359) (lf 1884359))) (node (node (lf 99516339658901) (lf 53332555702301) (lf 3277151) (lf 99516339658901)) (node (lf 11476967587) (lf 7047274597) (lf 1736788) (lf 11476967587)) (node (lf 8389107765) (lf 2039929) (lf 8389107765) (lf 8389107765)) (node (lf 15705260236) (lf 3547567) (lf 15705260236) (lf 15705260236)))) (node (node (node (lf 2483101701) (lf 1786068) (lf 3375413) (lf 2483101701)) (node (lf 10671595675) (lf 139103053652125) (lf 3482023) (lf 10671595675)) (node (lf 11068532865974057336844) (lf 1941613) (lf 116561655005256) (lf 11068532865974057336844)) (node (lf 1441187619047702576) (lf 1711436586065559612) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 109960827576452) (lf 188024407965766) (lf 3178821) (lf 109960827576452)) (node (lf 14966579355) (lf 53332689952801) (lf 3473789) (lf 14966579355)) (node (lf 401425) (lf 1957999) (lf 139653278580836) (lf 401425)) (node (lf 11953940565911115702276) (lf 14093884494345342271550) (lf 11953940565911115702276) (lf 11953940565911115702276))) (node (node (lf 46730922074131) (lf 1827035) (lf 3490133) (lf 46730922074131)) (node (lf 106113677910173) (lf 13134568226422339960868) (lf 1277980) (lf 106113677910173)) (node (lf 1540266) (lf 1007735) (lf 1540266) (lf 1540266)) (node (lf 57729796874309) (lf 1157563659344150720) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 117110136316053) (lf 68725718556701) (lf 3490145) (lf 117110136316053)) (node (lf 3557072901) (lf 7047274569) (lf 2031736) (lf 3557072901)) (node (lf 12953559197) (lf 206716307161192) (lf 12953559197) (lf 12953559197)) (node (lf 7315497029) (lf 3195149) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 4630814725) (lf 186923151433748) (lf 3506485) (lf 4630814725)) (node (lf 18143888187405) (lf 1826911) (lf 3408249) (lf 18143888187405)) (node (lf 7449600047) (lf 893029) (lf 139651399532616) (lf 7449600047)) (node (lf 1441187618913386528) (lf 141304224522429) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 148437157003280) (lf 136903762026697) (lf 3490121) (lf 148437157003280)) (node (lf 53328528793629) (lf 1585320401457250336) (lf 3383707) (lf 53328528793629)) (node (lf 3557187603) (lf 8523735087) (lf 138555109113976) (lf 3557187603)) (node (lf 125908377247941) (lf 141304359002361) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 46731190542357) (lf 68725987057755) (lf 3424599) (lf 46731190542357)) (node (lf 123705863938201) (lf 129757741613220) (lf 125354795368476) (lf 123705863938201)) (node (lf 1548349) (lf 1007667) (lf 1548349) (lf 1548349)) (node (lf 119310502125765) (lf 3227907) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 117110136283269) (lf 139103322218715) (lf 3391845) (lf 117110136283269)) (node (lf 125906229436579) (lf 66527500738633) (lf 116560312827956) (lf 125906229436579)) (node (lf 16980091037) (lf 17181909224) (lf 16980091037) (lf 16980091037)) (node (lf 13758931085) (lf 3244303) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 11074183301) (lf 14564368581) (lf 3350935) (lf 11074183301)) (node (lf 8117414157133615939732) (lf 6510338079) (lf 3506553) (lf 8117414157133615939732)) (node (lf 16040452267) (lf 8389501029) (lf 139652204838996) (lf 16040452267)) (node (lf 1153027620096835744) (lf 1153060608667254972) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 11678236816) (lf 123709622395033) (lf 3260747) (lf 11678236816)) (node (lf 35736342732817) (lf 6913040483) (lf 1245208) (lf 35736342732817)) (node (lf 1387137825643986964) (lf 131407344877742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1630279) (lf 141304358969537) (lf 1630279) (lf 1630279))) (node (node (lf 46731190509573) (lf 68725718605853) (lf 3244381) (lf 46731190509573)) (node (lf 123705863905425) (lf 13208400238713586335814) (lf 139648446742556) (lf 123705863905425)) (node (lf 4362575901) (lf 991351) (lf 4362575901) (lf 4362575901)) (node (lf 181426532859980) (lf 3416479) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1253401) (lf 139103322218709) (lf 3359079) (lf 1253401)) (node (lf 1892527) (lf 136904835915977) (lf 139650057355316) (lf 1892527)) (node (lf 139100905971869) (lf 8523849851) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510223437) (lf 3424537) (lf 6510223437) (lf 6510223437))))) (node (node (node (node (lf 1335429) (lf 12396644407632368042000) (lf 3375405) (lf 1335429)) (node (lf 14563877013) (lf 139103053717709) (lf 3408241) (lf 14563877013)) (node (lf 7315365937) (lf 16040960235) (lf 136352327729216) (lf 7315365937)) (node (lf 1432213954964602910) (lf 2072701) (lf 1432213954964602910) (lf 1432213954964602910))) (node (node (lf 84122371432581) (lf 22952001606) (lf 3506497) (lf 84122371432581)) (node (lf 1319071) (lf 123160269373598) (lf 3391869) (lf 1319071)) (node (lf 4362477615) (lf 130307833233612) (lf 139653010145376) (lf 4362477615)) (node (lf 55531042086981) (lf 14093884496544902529086) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 11879587985) (lf 6376104027) (lf 3391829) (lf 11879587985)) (node (lf 53330676293649) (lf 13134568226422340206660) (lf 123155503644696) (lf 53330676293649)) (node (lf 12617949332) (lf 1657385143260282928) (lf 12617949332) (lf 12617949332)) (node (lf 1646665) (lf 141303956119745) (lf 1646665) (lf 1646665))) (node (node (lf 117108525703317) (lf 68725987057693) (lf 3375457) (lf 117108525703317)) (node (lf 1400995) (lf 66527500755045) (lf 1835104) (lf 1400995)) (node (lf 68723570810909) (lf 206716307161192) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241787981) (lf 3383707) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4630585349) (lf 1744981) (lf 3391797) (lf 4630585349)) (node (lf 14698127515) (lf 8265136760400524181660) (lf 3539313) (lf 14698127515)) (node (lf 1433647) (lf 7315742821) (lf 123158724870216) (lf 1433647)) (node (lf 1441187619047702560) (lf 14020088513050138345532) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 1155085) (lf 123709622493385) (lf 3227973) (lf 1155085)) (node (lf 1826975) (lf 53332555735073) (lf 3506557) (lf 1826975)) (node (lf 4362477585) (lf 7449960551) (lf 136354877866086) (lf 4362477585)) (node (lf 125907840344261) (lf 17181958382) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 46731190509587) (lf 14967070875) (lf 3539285) (lf 46731190509587)) (node (lf 123705863954585) (lf 129757943210180) (lf 98966515908636) (lf 123705863954585)) (node (lf 1540250) (lf 974947) (lf 1540250) (lf 1540250)) (node (lf 12101532530700077023300) (lf 3162371) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 99516339626117) (lf 68725718491165) (lf 3514795) (lf 99516339626117)) (node (lf 6778429477) (lf 66527500755017) (lf 2064508) (lf 6778429477)) (node (lf 16980123837) (lf 25233924200) (lf 16980123837) (lf 16980123837)) (node (lf 7315628109) (lf 3326221) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 11074084997) (lf 186922681532436) (lf 3522869) (lf 11074084997)) (node (lf 85837127663781805736280084) (lf 6510338139) (lf 3424633) (lf 85837127663781805736280084)) (node (lf 1450159) (lf 8389501005) (lf 123159530176596) (lf 1450159)) (node (lf 106115489988768) (lf 140754468831452) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1302673) (lf 119311307448473) (lf 3162443) (lf 1302673)) (node (lf 35736342749209) (lf 1585320401323032608) (lf 3408255) (lf 35736342749209)) (node (lf 1482805) (lf 69826438324327) (lf 139654620758136) (lf 1482805)) (node (lf 125908377182341) (lf 141304359002337) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 29138736029701) (lf 53332555816989) (lf 3473751) (lf 29138736029701)) (node (lf 106113677893777) (lf 1892455) (lf 126454307012636) (lf 106113677893777)) (node (lf 4362575925) (lf 811059) (lf 4362575925) (lf 4362575925)) (node (lf 128106595131529) (lf 3252619) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 810733705035423876) (lf 123709890977949) (lf 3424613) (lf 810733705035423876)) (node (lf 125906229436549) (lf 8121032777) (lf 123157382692916) (lf 125906229436549)) (node (lf 106115557138589) (lf 17181909208) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906611405) (lf 3260687) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13221798021) (lf 14564368533) (lf 3375425) (lf 13221798021)) (node (lf 8117414157133615890572) (lf 69825498701855) (lf 3539321) (lf 8117414157133615890572)) (node (lf 1958063) (lf 8389501005) (lf 125359358771296) (lf 1958063)) (node (lf 140750441808032) (lf 139104060407996) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 1187857) (lf 136904298930329) (lf 3342667) (lf 1187857)) (node (lf 53328528777233) (lf 7181475939) (lf 98966247473176) (lf 53328528777233)) (node (lf 11363464594523139899412) (lf 139654017663150) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6912811079) (lf 141304358772929) (lf 6912811079) (lf 6912811079))) (node (node (lf 46732801187861) (lf 68725987057749) (lf 3277149) (lf 46732801187861)) (node (lf 123708011454617) (lf 16040927463) (lf 1474612) (lf 123708011454617)) (node (lf 8389140541) (lf 8523800679) (lf 8389140541) (lf 8389140541)) (node (lf 1794253) (lf 3449251) (lf 1794253) (lf 1794253))) (node (node (lf 153933775577108) (lf 123709890928797) (lf 3457383) (lf 153933775577108)) (node (lf 15436464290) (lf 136904835899593) (lf 109964048269376) (lf 15436464290)) (node (lf 1135012671898681500) (lf 8389615723) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6510223433) (lf 3490073) (lf 6510223433) (lf 6510223433))))) (node (node (node (node (lf 1327236) (lf 123709085524113) (lf 3391789) (lf 1327236)) (node (lf 972865490711117960) (lf 121510330736797) (lf 3441009) (lf 972865490711117960)) (node (lf 11068532865974057386020) (lf 15906726059) (lf 138551351017536) (lf 11068532865974057386020)) (node (lf 1581121) (lf 1711436586065690716) (lf 1581121) (lf 1581121))) (node (node (lf 110511187370117) (lf 22952198238) (lf 3522881) (lf 110511187370117)) (node (lf 14966595743) (lf 1843297) (lf 3416479) (lf 14966595743)) (node (lf 4362477585) (lf 138554371817676) (lf 126459138850916) (lf 4362477585)) (node (lf 11953868503918762827780) (lf 14093884496544902398014) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 1220629) (lf 14967087323) (lf 3424597) (lf 1220629)) (node (lf 87045020344130017658339344) (lf 13134568226422340206628) (lf 126454038577176) (lf 87045020344130017658339344)) (node (lf 12148048020) (lf 1657385142991847472) (lf 12148048020) (lf 12148048020)) (node (lf 57729796874311) (lf 1157564759124213952) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 99516071190661) (lf 68725718556749) (lf 3408225) (lf 99516071190661)) (node (lf 1351717) (lf 57731273498697) (lf 1867876) (lf 1351717)) (node (lf 8389107741) (lf 206716307161192) (lf 8389107741) (lf 8389107741)) (node (lf 5436448781) (lf 3178761) (lf 5436448781) (lf 5436448781)))) (node (node (node (lf 2483134469) (lf 186923151433796) (lf 3424565) (lf 2483134469)) (node (lf 119857371906203) (lf 9298167940976811344028) (lf 3252619) (lf 119857371906203)) (node (lf 4228259887) (lf 8389501035) (lf 125357748158536) (lf 4228259887)) (node (lf 11806208975238779502624) (lf 1711436585126035516) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 9887797112474236461060) (lf 136904298930389) (lf 3227975) (lf 9887797112474236461060)) (node (lf 1318945) (lf 1585320401457348688) (lf 3539325) (lf 1318945)) (node (lf 11879694480) (lf 8523735147) (lf 138553901154406) (lf 11879694480)) (node (lf 125908377215173) (lf 17181958366) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 46732801122323) (lf 1794203) (lf 3359063) (lf 46732801122323)) (node (lf 123708011454623) (lf 129757943210148) (lf 105563585773596) (lf 123708011454623)) (node (lf 12617859226) (lf 974899) (lf 12617859226) (lf 12617859226)) (node (lf 12101424440460528091144) (lf 3187075) (lf 12101424440460528091144) (lf 12101424440460528091144))) (node (node (lf 117108525670533) (lf 105180088500219139439820828) (lf 3539297) (lf 117108525670533)) (node (lf 6778298373) (lf 8121032805) (lf 2080894) (lf 6778298373)) (node (lf 12685058205) (lf 141303956185305) (lf 12685058205) (lf 12685058205)) (node (lf 15906513101) (lf 3162383) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13221568645) (lf 1531274456545656852) (lf 3244351) (lf 13221568645)) (node (lf 85837127663781805736230924) (lf 69825498701915) (lf 3449251) (lf 85837127663781805736230924)) (node (lf 16040468655) (lf 1024109) (lf 136353669906516) (lf 16040468655)) (node (lf 140750441906352) (lf 140754468831420) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 1433745) (lf 136903762026649) (lf 3195211) (lf 1433745)) (node (lf 35736342732825) (lf 123710025212121) (lf 3441023) (lf 35736342732825)) (node (lf 1387141674136125476) (lf 140203773485287) (lf 139654889193596) (lf 1387141674136125476)) (node (lf 954875284611965060) (lf 141304359002305) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 46730922074117) (lf 68725718605909) (lf 3490135) (lf 46730922074117)) (node (lf 123708011454621) (lf 108203214782563847118798918) (lf 136349911810076) (lf 123708011454621)) (node (lf 35738221977629) (lf 8523817079) (lf 35738221977629) (lf 35738221977629)) (node (lf 8560262142083443769540) (lf 3285391) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1302681) (lf 139103053766869) (lf 3457381) (lf 1302681)) (node (lf 125355399856260) (lf 136904835916005) (lf 136351522422836) (lf 125355399856260)) (node (lf 139101174472885) (lf 16712007896) (lf 139101174472885) (lf 139101174472885)) (node (lf 8707854109071898083468) (lf 3375385) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 40133852209157) (lf 14295802005) (lf 3408193) (lf 40133852209157)) (node (lf 4228128799) (lf 12913288357932669026334) (lf 3187075) (lf 4228128799)) (node (lf 1450033) (lf 139104127639781) (lf 126458870415456) (lf 1450033)) (node (lf 1613893) (lf 2089087) (lf 1613893) (lf 1613893))) (node (node (lf 5436088337) (lf 136903761928345) (lf 3178833) (lf 5436088337)) (node (lf 53330676293661) (lf 6778806307) (lf 105563317338136) (lf 53330676293661)) (node (lf 1387141674136010772) (lf 7449976913) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 179227241021511) (lf 141304224751841) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 46732801122309) (lf 53332555767837) (lf 3162463) (lf 46732801122309)) (node (lf 2885984291) (lf 130857454854342) (lf 1572928) (lf 2885984291)) (node (lf 68723839311901) (lf 1040503) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925325) (lf 3482023) (lf 1925325) (lf 1925325))) (node (node (lf 153933305774088) (lf 139103322218701) (lf 3506535) (lf 153933305774088)) (node (lf 15771984035) (lf 128108541542600) (lf 116561118134336) (lf 15771984035)) (node (lf 69823350956079) (lf 8389615707) (lf 69823350956079) (lf 69823350956079)) (node (lf 53331750363153) (lf 3522841) (lf 53331750363153) (lf 53331750363153))))) (node (node (node (node (lf 1089541) (lf 1794261) (lf 3522861) (lf 1089541)) (node (lf 1269787) (lf 139103053717661) (lf 3457393) (lf 1269787)) (node (lf 11068532865974057385996) (lf 16040943787) (lf 139650862661696) (lf 11068532865974057385996)) (node (lf 35738356260897) (lf 1711436586065690684) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 83572548509828) (lf 22952198214) (lf 3547567) (lf 83572548509828)) (node (lf 1302683) (lf 53332690051153) (lf 3441021) (lf 1302683)) (node (lf 532529) (lf 138554371768524) (lf 138553766936676) (lf 532529)) (node (lf 11953940561512800755716) (lf 14093884496544365527102) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 29138736029715) (lf 14832853147) (lf 3473749) (lf 29138736029715)) (node (lf 87046200935750735069642768) (lf 13134568224772871192612) (lf 138548666662936) (lf 87046200935750735069642768)) (node (lf 103366241058964) (lf 1657384043480219696) (lf 103366241058964) (lf 103366241058964)) (node (lf 44535120453641) (lf 1157564758855778496) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 117108257235077) (lf 51132995575837) (lf 3440993) (lf 117108257235077)) (node (lf 3557072931) (lf 8121032807) (lf 1884262) (lf 3557072931)) (node (lf 12953559221) (lf 25233924214) (lf 12953559221) (lf 12953559221)) (node (lf 6241755205) (lf 3178765) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 2483200005) (lf 1531274456545656852) (lf 3473717) (lf 2483200005)) (node (lf 1286173) (lf 9298167940976408625308) (lf 3375481) (lf 1286173)) (node (lf 4228243499) (lf 8389501029) (lf 138551887888456) (lf 4228243499)) (node (lf 1441187619047604256) (lf 141304224653501) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 385041) (lf 123709622493337) (lf 3424585) (lf 385041)) (node (lf 35736342749213) (lf 1585320401457348640) (lf 3359103) (lf 35736342749213)) (node (lf 3557187619) (lf 8523735143) (lf 139653412798566) (lf 3557187619)) (node (lf 125907571875973) (lf 17114710238) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 29139004497941) (lf 1810525) (lf 3408215) (lf 29139004497941)) (node (lf 106113677893785) (lf 127558718357668) (lf 123155772080156) (lf 106113677893785)) (node (lf 1392794) (lf 1007715) (lf 1392794) (lf 1392794)) (node (lf 12101532530700077023240) (lf 3195139) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 117110136348821) (lf 105181121531399715726917660) (lf 3375461) (lf 117110136348821)) (node (lf 55528894275589) (lf 7047258185) (lf 105565196386356) (lf 55528894275589)) (node (lf 16980091061) (lf 140754200363224) (lf 16980091061) (lf 16980091061)) (node (lf 15906480325) (lf 3211535) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 13221601413) (lf 14832836821) (lf 3277119) (lf 13221601413)) (node (lf 103914386186389) (lf 8523620447) (lf 3473785) (lf 103914386186389)) (node (lf 1433771) (lf 893005) (lf 138552693194836) (lf 1433771)) (node (lf 140750441906336) (lf 140754468700348) (lf 140750441906336) (lf 140750441906336))) (node (node (lf 1433759) (lf 136904298930377) (lf 3244363) (lf 1433759)) (node (lf 53328528777241) (lf 9445746396616225063072) (lf 3539327) (lf 53328528777241)) (node (lf 1387141674136125460) (lf 140203773452463) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1026932878649892996) (lf 141304358969569) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 46732801155093) (lf 51133398294557) (lf 3178845) (lf 46732801155093)) (node (lf 106113677861009) (lf 13208400242012188368994) (lf 138548935098396) (lf 106113677861009)) (node (lf 68723839311925) (lf 8121147495) (lf 68723839311925) (lf 68723839311925)) (node (lf 8560262138234951729288) (lf 3326211) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1294488) (lf 139103053766813) (lf 3506533) (lf 1294488)) (node (lf 1892515) (lf 128108608659657) (lf 138550545711156) (lf 1892515)) (node (lf 139101174472861) (lf 140754200363224) (lf 139101174472861) (lf 139101174472861)) (node (lf 1712209) (lf 3408153) (lf 1712209) (lf 1712209)))) (node (node (node (lf 40133852274697) (lf 990910679573102740) (lf 3440961) (lf 40133852274697)) (node (lf 6375612447) (lf 140202833862875) (lf 3219847) (lf 6375612447)) (node (lf 4362477615) (lf 139104127590605) (lf 136354475212896) (lf 4362477615)) (node (lf 55530505183301) (lf 69826438225983) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 11879456905) (lf 1117015867454554312) (lf 3211601) (lf 11879456905)) (node (lf 35736342700049) (lf 7181492323) (lf 109961363914776) (lf 35736342700049)) (node (lf 103366241058964) (lf 1657385143260479568) (lf 103366241058964) (lf 103366241058964)) (node (lf 1638599) (lf 141304224751809) (lf 1638599) (lf 1638599))) (node (node (lf 86321931657349) (lf 68725987057741) (lf 3211615) (lf 86321931657349)) (node (lf 1351843) (lf 1908841) (lf 1638472) (lf 1351843)) (node (lf 4094074909) (lf 974951) (lf 4094074909) (lf 4094074909)) (node (lf 1925339) (lf 3514795) (lf 1925339) (lf 1925339))) (node (node (lf 153933775577096) (lf 123709890863261) (lf 3285391) (lf 153933775577096)) (node (lf 128654538793122) (lf 136355080093896) (lf 123158187999296) (lf 128654538793122)) (node (lf 69823350956063) (lf 8523833451) (lf 69823350956063) (lf 69823350956063)) (node (lf 5436416017) (lf 3522845) (lf 5436416017) (lf 5436416017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a29bc1270311 0x14ee2488539894a 0x128c29ec4a50921 0x15061c383650a7f) (w 0xe4a2a1c3db0819 0x123421b454584f2 0x151e00081d907a2 0x10922a4c4a50885)) (q (w 0x122423a454b87c2 0x153e162840f0a9b 0xf4600083d307a1 0xc41e7849f07dd) (w 0x125420f43d38002 0x62c2a9c4930aa3 0x11e625884788aab 0x128a2abc23506e5))) (q (q (w 0x156e20e8559894a 0x62a2aec18b0712 0x3042ae455f8ab6 0xf7e1ef84488abb) (w 0x84a2b0c543094d 0xf8424d4563833a 0x159e07581348acb 0x51a2b4c263055d)) (q (w 0x1bc0a3456b82da 0x36606c80388adb 0x10422b7c2690711 0x12941fb457187be) (w 0xf84209440b8816 0x15ce18f81e08827 0x15d625a849508a1 0x122bbc2870735)))) (q (q (q (w 0xaba078c0f101e6 0x11341124579852e 0x125424943e387c6 0x15f600c80048af7) (w 0x11461ed84510449 0x50a257c4b1095d 0x1606034857f82de 0x1a42c1c0f10289)) (q (w 0x161e0ba81428b0b 0x1626078816f0281 0xb422c5c5590905 0x1294232421d843a) (w 0xabc2c7c4a30b1b 0x164e11a83748b23 0x642234c46b08d1 0xbd41b845958ab6))) (q (q (w 0x166610c82ce8b2f 0x7641f7849f0869 0x37c2be459b8062 0x5042cfc1430b3b) (w 0x168e054808c8b43 0x15ca2d2c2f506dd 0xedc28a4573863a 0x11ca2d3c5130a32)) (q (w 0xb9c1b24473892a 0x8f411985148b53 0x16b62a484908b57 0x110a2d7c5390839) (w 0x1294202458d8b1a 0x10942b28364880b 0xacc1ed8466884b 0x5d60ba81408acb))))) (q (q (q (q (w 0x120c2d8c4a508e1 0x16d60d682ce8b67 0xffa2dbc53d08e1 0x11ac25543ff87c2) (w 0x11d424484468b73 0x4e620981388b77 0x6422dec4890951 0xc641c34425884a)) (q (w 0x6422e0c3790b7f 0xf7424b45538aa6 0x4f22e1c47506ca 0x6422e2c1910b5e) (w 0x8f41bb45af8b5e 0x172625784a08b8f 0xd9a2e5c171072d 0x110c10945cd8aa6))) (q (q (w 0x10d40ec43d987b2 0x173e197833e886b 0x52a2e8c1ad0595 0xd441c440898112) (w 0x175624a84448ba7 0xd241d345d7894e 0x125425343a78752 0x17661bc83868753)) (q (w 0xb122edc201068d 0x10cc0ec45dd8572 0x45401c43cd879a 0xd541b241158086) (w 0x177e03a80388867 0xd9a2f0c35506cd 0xbdc2da45e386b2 0x179e29f83868bcb)))) (q (q (q (w 0x17a6176830f0a81 0xfce1f9847f082d 0x50220bc0310306 0x58409a447f82ce) (w 0x1136258844c8bd7 0xe1a258c0570279 0x2322f6c0c10b2a 0x17be0a78207014e)) (q (w 0x17c6162834f070d 0x4da238c4710946 0x32c06c45f38a76 0xe2c1a782c48197) (w 0xf6c1ee84a708ea 0xfe206cc40d081e 0x6bc16743db8aa2 0xf7623583fa835f))) (q (q (w 0x10e21fdc07b0932 0x116c1eac1d907aa 0x15462f9836a8873 0xda22f9c5f306cd) (w 0x8ec1b945f585d6 0x17e617d836e8bef 0x83a2fdc19d041d 0x684109420f8342)) (q (w 0x16c12e820e8bfb 0x17fe060807a841f 0x18060d082ef0591 0x762301c23d06e9) (w 0x7ec1594437886e 0x181e1de85228c0b 0xda4304c5ad0421 0xefc1b8460b86b2)))))) (q (q (q (q (q (w 0xd8c2db85dc8c1b 0x154e2a9836a8c1f 0xdba308c23d06e5 0x1bc0a1461385f2) (w 0x185e03481428c2b 0x154a1f7c3ef0061 0xf841fe4553824e 0xff629d836a87c3)) (q (w 0x11d21fcc49507f1 0x162c1a344758b7a 0x84230cc3870b7b 0x18761c5861b8bae) (w 0x84230fc4430421 0x11d4162462184b6 0xd441a9838b08eb 0xdac2b284928c47))) (q (q (w 0x15541b3456583f6 0xc3c2f3836a8aab 0x14f41b345e785da 0x8ac10f44a38946) (w 0xc241cd453d84f6 0x11c625284708c4b 0x762313c3c506e5 0x98c1c441d98876)) (q (w 0x18a602d82108877 0xd9c24884a50886 0x15c62b882108c57 0x8322d6c5ad0419) (w 0x125424244438886 0xbb41b144938926 0x10aa317c3590c5b 0xf2c000442b891a)))) (q (q (q (w 0xde41d243cb893a 0x18ce14982208c63 0x174a31ac30701fd 0xe2231bc34d0946) (w 0xd241d4c40d0752 0x103631b85f3026e 0x4da251c4a30711 0x76c14643a98752)) (q (w 0x7ec1a341db851e 0xa3e29f838c851b 0x139231bc2ed09c9 0x1294221463981d6) (w 0x11242dc838c8887 0x1254222820c8893 0xbac2734445894e 0xbcc26f45b989be))) (q (q (w 0x18f62d683668c77 0xe221f9c3f30061 0x16c1d4463f86f2 0x127420043a982c6) (w 0xc4062840187da 0x10062008030818b 0x16a2320c2f106d1 0x129430f45a986ae)) (q (w 0x187e29f8384894b 0x4f2321c61b0711 0x9141d645618ac2 0x191e257848e8c8b) (w 0xb12324c29f0759 0x1534164464b86a6 0xa441d7464d892e 0xf3e1e780008c9f))))) (q (q (q (q (w 0xea20c0c3f30301 0x46431a43a984d2 0x177617185dc87e7 0x22b2c2f30ac9) (w 0xfc4018400187ae 0xc61f6803087af 0x121a1f6c48908f5 0x11ac21843f18912)) (q (w 0x115623584548863 0x101a217c495085d 0x127422e4407884e 0xc624e8030884f) (w 0xf3a1f4c49f07d1 0x127c21a43cf893e 0x10b6246842c886b 0x21f5c41907d5))) (q (q (w 0xc3c27240018832 0x4bc09883d08833 0x48c186859a88bb 0x11ee019812c88d7) (w 0xd1a243c3db0101 0xc443004489824e 0x125602b8136891b 0x12761df83b10a0d)) (q (w 0x127e1eb842d0379 0x18d61ad832f0745 0x15d61d085750441 0xcee16e811b0675) (w 0xd02328c2f50599 0x11341fa46538b66 0x19562ff822507eb 0x195e06080b5099d)))) (q (q (q (w 0xf5a32cc31d03c1 0xb7232dc17d02fe 0x5e41cb465d8652 0x198618e839a8cbf) (w 0x6ae0d582f70595 0xc2e196830b0681 0x198e197835b0741 0x17e2332c2f906e9)) (q (w 0x8dc3324667846e 0x27404f83a48cd3 0x19b612182108cd7 0x9ba337c0b300f5) (w 0x115c109821103ce 0x9ba018c66d0062 0x84a22bc3d508b6 0x115c0f3c21103ce))) (q (q (w 0x117421b44578422 0x19b61ac822488b7 0xf5a338c0c10315 0x11341134673817e) (w 0x19de17b82cc8ceb 0x19e613283130709 0x642136c43904d9 0xaf41e84439817e)) (q (w 0xaec161467b886e 0x157612d855c8cfb 0x89233fc3b906e1 0x1a0e1ae8681852e) (w 0x1a1617d823706e9 0x1a1e12a84450711 0xcfa344c1730285 0xe82345c3870b16))))))) (q (q (q (q (q (q (w 0xe1a346c35d052e 0xd02347c54d0952 0xe322c5c5d90b16 0x3e42ef45958b2a) (w 0x112c1f0807a8bbf 0x71c1a2444b8422 0xfe41f882d50102 0x106c20f842108f2)) (q (w 0x45c07180fe8843 0x64400484868d23 0xeaa243c0530b8a 0x156c1c346938236) (w 0x6360938315031a 0x53c0a481690119 0x1a5e1d883aa8d2b 0x1ea34cc0b700f5))) (q (q (w 0xdca1fac22507ea 0x2d4225469b845a 0x8842a4844e8897 0x1a7e12e869d8422) (w 0xb5423e84550441 0x114c1f682d888ab 0xfb6188834085b3 0xb62229c23d0bf1)) (q (w 0x6d216cc2e50572 0x11e416a41b58036 0xdfc1c0859a88fb 0x1a862c6820c8bf3) (w 0x19440dac1b50595 0x16362c682ae8d47 0x622352c1fb0561 0x1a40a246a782b6)))) (q (q (q (w 0xa5c14c84168d53 0x187e30f83628d57 0x186618782ef0c31 0x18c2356c4a508c9) (w 0x16441c446af895e 0xcc4196859a8b23 0x1ac61188374865b 0x166c359c37b070d)) (q (w 0x1aca235c12308d6 0x15c424a430d861a 0x15c30d80570ba6 0x16f62de838c8c37) (w 0x16c4359c64b0269 0x117402381368d6b 0xf3e1f783d7079e 0x4f409a805308b9))) (q (q (w 0x1ade1a782c287df 0xa4e14c82930b35 0x155a227c559089d 0xbd41ba46b98772) (w 0x7ac12884368d77 0xe220f5c389070e 0xedc2fb46bd86fa 0x18cc22783888d7f)) (q (w 0x18c10f444f86fa 0x1b0e12a859a8d83 0x1b16060825b055d 0x642363c5490c41) (w 0xd341b346c98182 0x107c29c857b026e 0x97431546cb883a 0x16de2db82c48c57))))) (q (q (q (q (w 0xab229fc53f0bb1 0xe1a129c253052a 0xc642f5829586a2 0x96435e46cd81d6) (w 0x1af623a85c084b3 0x19ea367c04f0819 0x7ec15642bb8576 0x16de2db83688cf7)) (q (w 0x15d2368c34d06a6 0xd7414b8455069e 0x6c00244558376 0xc0c32882cb0037) (w 0xbd419d82dd01ee 0x1b4e35082ac8aeb 0x156409a83510715 0xde421d438b8a72))) (q (q (w 0x1b5613185908877 0x1b5e02d804f0981 0xe2236cc2690421 0x20236dc4e104b6) (w 0x1da00ec053003a 0xb8416b4081814e 0x1b7e23c86dd8572 0xd6c370c32f0942)) (q (w 0x1b8e1878379070a 0xb12372c6ad055d 0xc3c373c2b905c2 0x1bae1d883708dd3) (w 0x4ea1f1c3e308c5 0xf8c15745718ae2 0x1bbe0ad85c08ddb 0x190a378c16f0295)))) (q (q (q (w 0x112410846f384d2 0x50a224c05104d2 0xca41a146f582da 0x1be6187858a8def) (w 0xe14156833d0d19 0xde42538467096a 0x1b9219ec25b052e 0x1762372c0bd04ba)) (q (w 0x1a3c37446fb862a 0x2040a746fd861e 0xacc2c7838c8dff 0x1c0605b82630b1f) (w 0x163e13180bd0b1d 0xe82381c1fb0e01 0xa5c110470586f2 0x1c260fe82b08e0f))) (q (q (w 0x1156174832f08a9 0x1c2e07583110dcd 0x5ac386c0810295 0x1c4610c82ca8e1f) (w 0xcec0ee83030d45 0x16cc2e746a385ba 0xb3a2e7c3110e16 0x183427545638ac6)) (q (w 0x1c5618e83948e27 0x1a5233ac1bb0ce9 0x186a053c14f014e 0x1ea34ac25b02ae) (w 0xba40e5471787b6 0x9a422541cb83f6 0x1c6607180fa8897 0x163a343c37d0d0d)))))) (q (q (q (q (q (w 0xd74383458f82ba 0x108617484208e0f 0xc9a235c12b08d5 0x1a0a190c32103ba) (w 0xde41c484a1089a 0xd6431e432784b6 0x6360ad818c8c7b 0x1a92225c0510895)) (q (w 0x37c002464f8c9e 0x31e20080c68d07 0x12200c0610de9 0x1c6e03286f581ee) (w 0x106a1f7c15707dd 0x52220dc6710d5e 0x4441d04305860a 0x4e424d46af874a))) (q (q (w 0x1c76074845c8273 0xe5a38fc25b0c3d 0x174c09b47218502 0x13b2391c5390ab2) (w 0xedc27f472588aa 0xd241c347278a0e 0xe540f983968e53 0x1cb611e81be8e57)) (q (w 0x1cbe02780b50b89 0xb221c5c24f0715 0xb842734731861e 0x1c94273473389ca) (w 0x1392392c4e309be 0x14fc219473585de 0xd4c23982c48867 0x102c03d42c5894e)))) (q (q (q (w 0x1cde0ab83268817 0x150c2a684a70be1 0x8dc0df440f881e 0x1cee35881be8e73) (w 0x194e38582e10ca5 0x194a39ec22d06dd 0x1c400246538622 0x1cfe05a85cc80e3)) (q (w 0x166a307c2e30c1d 0x55c2ec4741824a 0x68432683688e87 0x1d1606781968c9b) (w 0x1bba344c06f0d11 0xd541b284910ab2 0x16b60d085ac8e8f 0x15ae072806f0ad5))) (q (q (w 0xa5c0dd82d90441 0x8342eb838485b3 0x1a0a2ebc1a1061e 0x3d2035c14100d6) (w 0xa5c372468381be 0x1d2e34881488e93 0x202046c08f0119 0x1e4386474d80f2)) (q (w 0x1d4606781928e9f 0xe1a07fc0e101fd 0x9ac1c64753862a 0x3c434147558626) (w 0xe323abc1410032 0xd5c2a047598626 0x49c18a858a8eb7 0x1d7e12d861a8ebb))))) (q (q (q (q (w 0x30c3b0c12b0321 0x14de0a985368187 0x72a21cc12b0871 0xef41b941cb8376) (w 0x1d960b583948ec7 0x78c1584767877e 0x6b410f4769855e 0x1a8e17a86a28ed7)) (q (w 0x6523b6c0e50ca1 0xbe426f476f823a 0x1dce17a84e48ee3 0x54c09385af0929) (w 0x15362a682c28b5f 0xb1e163819d043d 0x1dd60a981610a09 0x1dde1a4825b0bad))) (q (q (w 0x1a922a7c54f0269 0x174423584df0142 0xe24184831304a2 0x129c0c8818b070e) (w 0x10442a18469083e 0x1382189c0c10692 0x138c3bcc4eb0d2a 0x14b61af852c8ef7)) (q (w 0x14723bec20703c1 0xd7c273451d86be 0x1e0609386c88eff 0x1e0e28c83b10a2d) (w 0x14be1ae835f0a5d 0xbe429783b10a59 0x14b61ae87830d62 0x146433f877909f9)))) (q (q (q (w 0x1e0e1c1835d0d62 0x14b43c182f90efd 0x127406085ae8a5b 0x12761ae834d0a6a) (w 0x14123c1c1510e19 0x12741d883b90ef2 0x190a24ec52d0416 0x15c24e825b02c2)) (q (w 0x148224ec3490a5a 0x1472296c3b1076e 0x1ac417c852f076e 0x14761b0835d0b4e) (w 0x14b629686070a69 0xee41db877b0e4d 0x82c296838309da 0x12761ae849d0a3a))) (q (q (w 0x13aa28ec35d09d9 0x166229ac51d0762 0xd34189813501ca 0xdd429a83830ef2) (w 0x106432e868a8627 0x137c0fd83130e6a 0xd243bc873b0efe 0x14d43c18383093a)) (q (w 0x14741dc84dd00f2 0xca4234864e8627 0x1064394868b0956 0x137c0fd877f05ea) (w 0x137416f83490182 0x14d424e83130f06 0xc4e03c851d0772 0x147424ec3b709c5)))))))) (q (q (q (q (q (q (q (w 0xb6c1d543138626 0xc4c1b8851d0a6b 0x1e43c143138efe 0x181e34980fa8b4f) (w 0x15ca2dfc3490b7d 0xd64274464f840e 0x14ae1af852a8cbb 0xe4a349c40f0269)) (q (w 0x782358c283063e 0xc4c32e41b18362 0x19760b8814a8627 0x12e2295c3590a55) (w 0x1de630187278626 0x129c1a486db09d5 0xd3409a84e30a86 0xe1c12d8444869b))) (q (q (w 0xc241a484eb09c2 0x394167819d0ca2 0x164c3ba834d09c6 0x13821a6c6eb0e4e) (w 0x13ac26f84e50eee 0x1c9c2c9844589c6 0x14743758779069a 0x1b6e0118084869b)) (q (w 0x14d23bbc08b0411 0xd3428e87798762 0x78418082928ef7 0x87c1278285055a) (w 0xb0c0ce819f040e 0x48c239846900c6 0x129c25584c90256 0x7ec2df858f0c32)))) (q (q (q (w 0x13ac27284df0832 0xdb43ba844509c6 0xbe416f834b0692 0xd3417a877b0e4e) (w 0x13741a6851d0a6a 0xa161af84c4833f 0x1c9a0cfc19f0efd 0x13a428e819f0d7e)) (q (w 0xa4e14386c0833f 0xc060cf83b90a39 0x147429a867f0a39 0xa1618982850697) (w 0x46c15181df0671 0x14bc1d583ad00ea 0x67c180834b050a 0x67c18082850bee))) (q (q (w 0x11d41c3419f89d2 0xc061fe8134850b 0x1b920cfc359033d 0xd7427c431380b6) (w 0xde4321434b833e 0x1b521fec05b069b 0x1ddc32e444586f2 0x11d439b84ea88eb)) (q (w 0x136c26e823509c2 0xc4a262c4ed09c6 0xc4e27084c9052e 0x147627684e3046a) (w 0x8442ea84670cf5 0x133414b805b04ba 0x141c27f84fd09f6 0x131411a823d0a3a))))) (q (q (q (q (w 0x14be12e86ec8a3b 0x13c42658297017a 0x147427984ef09f2 0x13162748235098a) (w 0x15fc0a8832709d5 0x8d427080830286 0x684350860489df 0x136429480bd04ba)) (q (w 0x1a8c27785110a32 0x136611e872d046a 0x14841bc82690bad 0x146c041814302de) (w 0x148c2858513099e 0x8d4351840109b2 0x1b4a041c23d0e5a 0xa5c12e81a103f6))) (q (q (w 0x13f427d84cd0a02 0x1a8c041850709fe 0x100411a872d047a 0x136603280048107) (w 0xde4131815d0b21 0x8fa277c297017a 0x5440a1423f8416 0x13f620084c489f3)) (q (w 0x5bc29883e30ad1 0x14540348143052e 0x135405e8533047e 0x20c28f850309fa) (w 0xa5c297423f898a 0x135405e823f0b56 0x147c281853309fa 0x13aa041c4c50106)))) (q (q (q (w 0x1a0211fc4db02ae 0xd9c24784c5889a 0x13fe1e3839689fb 0x20a280c1270b99) (w 0x19b2041c4ed09fa 0xd9c281c48f089a 0x20e04184e28a17 0x1c22288c25d0c51)) (q (w 0x13640a140bb8176 0x5c427f44d982de 0x178227fc361050e 0x138c27682970a06) (w 0x45e08b87188a07 0x8f439245138292 0x20e281808309d2 0xff2281c23509c1))) (q (q (w 0x100426443fd84d2 0x146636581888a2b 0x126228dc0650289 0x16c34f451d88d2) (w 0x14a60b684c88a47 0x82227ec4fd09d1 0x3840a6824d849a 0x53626c816f0282)) (q (w 0xc4a26cc4fd09c5 0x136431384db08ea 0xcbc32943138106 0x13f619786de88eb) (w 0x7bc297c30503c1 0xa1c149839b040e 0x11bc38541ef82e2 0x1c9417d84e509fa)))))) (q (q (q (q (q (w 0x136c27384d90b26 0xf8c35242938626 0x1dc40f784c9017a 0x20c26c82970b26) (w 0x155c1e283130526 0x7be26e84d90626 0x7bc0a6c5810299 0x13640418373078a)) (q (w 0xd441a7854e8107 0x13b404184e283df 0x111c1a7854c8107 0xc4e01e80c68527) (w 0x18fa00bc017036d 0x15520dbc15d0abe 0xbe430143e382aa 0x136617d85d0888f))) (q (q (w 0x122227ec2970cf5 0x1226177831103f6 0x17fa299c0f10bc9 0x20c25c453587ee) (w 0x107c1fc85fe8a9b 0x30402b818b0a9f 0xe6c18286908aab 0x52402b84a5049e)) (q (w 0x153c3c044a58a9a 0x15c25285348a9f 0x15c2a744a58a9a 0x138c2a684a502a2) (w 0x125438e84b0894b 0x102e205813c8a6b 0x131a252c4a509c1 0x130e04184c30e6e)))) (q (q (q (w 0x130c02b82970ca9 0xc3436144a5894a 0x2fc253863f0cf2 0x15c25885c50a86) (w 0x116a261c15706f2 0x14e4391813704aa 0x129625284e288b7 0x116e2ac830d08b5)) (q (w 0x1d022a7c30d03d5 0x1294270455f861a 0x15a618f839a894b 0x14ba252c4a509b9) (w 0xe541cb872b048e 0x15fa123c16f0de2 0x12ec297c16f0eae 0x16ae04184a50aff))) (q (q (w 0x1c322dfc3050e95 0x1443a445c58106 0x17140b884cb0c33 0x16ae2d584a509e6) (w 0x16aa2e2c05100f5 0x16ae2d5816f0b42 0x1b12144c2890ad1 0x18a627b8569852e)) (q (w 0x12ec31484c508c5 0x1ac0a144638106 0x56c193406b82da 0x13162d58083098e) (w 0x18fc27c80450bfd 0x11b423283e10ab2 0x15f40a1446584b6 0x118c23285688afb))))) (q (q (q (q (w 0x61410584a50b56 0x61410584c5073a 0x186426b4465873a 0x119404184c700d6) (w 0x82c25285ab08c6 0x782231c39d030a 0x118c27144658116 0x13160b784ea88c7)) (q (w 0x1be22b4c32f0b15 0xe222c5c32f05c2 0x5742b745ab84aa 0x18660ad86fa8adf) (w 0x1cc2314c71b0289 0x18fe0d085fd0b76 0x13420aec15d0de5 0x114030815d0c7e))) (q (q (w 0xc3c347873082bb 0x13e43b9863f8342 0x39416f837902ba 0x8ec1ba82fd0c52) (w 0xdd20aec4630386 0x13e627487710476 0xdd2314c23b0d75 0x49c1f642fd85fa)) (q (w 0x3d4009808487db 0x3d607c80f70196 0x5142ea80450425 0x18fc1c380e5094e) (w 0x139420c87350342 0x56c3ae463f89be 0x1a1426f82e90c87 0x128423c86dd09ca)))) (q (q (q (w 0x118c18a815b070e 0x13ac273832f06f2 0x1956008845c8ca7 0x1862336c2030685) (w 0x17ec16746198ab2 0x104c2ea813d01ca 0xe261c484ad094e 0x17ee0c486190839)) (q (w 0x136c264845d0751 0x196c042806500be 0x32c003803b0046 0x3e407b80050072) (w 0x1e11d837900ea 0x136c27c862902b9 0xf4a011c46306c2 0x4f410a81230022))) (q (q (w 0x107420985d50312 0x12b425380b9015e 0x6dc391812f0262 0x16c13483a90ade) (w 0x31a01dc15706f2 0x62c198809f0256 0x152c1d186310312 0xde425084ad095e)) (q (w 0x17643148418813f 0x8c0ab803b013e 0x118c15284b9000e 0x1ce435140078ca6) (w 0xee35d86850047 0xec0ad86690c7d 0x118c1bc839d0416 0x3bc21c83d2813f))))))) (q (q (q (q (q (q (w 0x1254258812f0262 0x1d0c256854b0826 0x5fc0be841909ca 0x12c40728562815f) (w 0x12b425384130baa 0x130a063c2f500ae 0x176423583090eda 0xe241328255018e)) (q (w 0x5f40bf80af05ea 0xf3a057c05706f2 0x2cc05f812f01de 0x62c24a84b10662) (w 0x12bc2a584130746 0x13943a184a1095a 0x2bc01d83790832 0x1c04f84db047e))) (q (q (w 0x194c231839d0416 0xee0598672800f 0x172a003c00709d5 0x8c2d2409f8502) (w 0x1cac18283228047 0x17dc25c40af872a 0x118c00380c7877a 0xef40b780ae81df)) (q (w 0x1cba057c463000e 0x27c2648639024e 0x6de0a983bd02bb 0x1c07780af09b6) (w 0x9c432c40af88c6 0x5bc1cb83950e56 0xcbc21040ef877a 0x199c26f802309ce)))) (q (q (q (w 0x49c2d7819106a6 0xe7404f84c9016a 0x31c02b8153077a 0x1c05780ef09b6) (w 0x1762003c20b08c6 0x1d82011c30f0dc2 0x2be22e83cf0076 0x1ccc063c32f0c85)) (q (w 0x186424840ef85a6 0x13ac00384e906ce 0xe941988030842b 0xe0422b40318746) (w 0x49c2fd430586fe 0x4ac0c7437f82b6 0x4bc057418f817e 0xe061cf8224815f))) (q (q (w 0x2ba1c4c0b50b89 0x61c2f984b10012 0x104c2a5807b00fa 0x15c1b3849b07c2) (w 0x4600882128013 0x152c2f984b1015e 0x12442a4849b0826 0xf8a03ec05706ce)) (q (w 0x19bc01840af816a 0xe7e05c81908063 0x1c27443a38256 0xea60a684da874b) (w 0x108610a83e38afe 0x5fc0be80e907a5 0x4dc098812f027a 0xe8c0aa805b0826))))) (q (q (q (q (w 0x5542f1849b0a96 0xd1a1d1c3a50842 0x4da189c3130c4a 0xf4e02681318262) (w 0x13240b883130321 0xa942648281024e 0xa2433084648627 0x1394140865d02e2)) (q (w 0xc4a210c2ed0992 0xfc42a5817f02fa 0x10841b2849b092e 0xe9423182150746) (w 0xe8e2b9839a8627 0x854189815307c5 0x15ec1b284e88627 0x1c0938189083e))) (q (q (w 0x14621d2c31302b2 0x162426d805b024e 0x1c27482ed09ca 0x5641d28313042a) (w 0x152c29b83a8874b 0x12e427483650936 0xc4e10a8313000e 0x18aa00bc1f1002d)) (q (w 0xd5c30741f1833e 0xf8e0cf85f28753 0x19d221cc2e10b9d 0x554397445786be) (w 0x130e1ac873e88cb 0x2ba222c1630889 0x94422740af833e 0xc161bc8304889f)))) (q (q (q (w 0x148a27cc15b0abd 0x5843664523833e 0x13e608f84f88abf 0x118c189842109d1) (w 0xd741d28215000e 0x5062be81408627 0x78210ac35d0429 0xc4a144c2890cc2)) (q (w 0xe9610a86f10e9a 0x1086105824d0de1 0x8541c183050061 0x15241f08463054a) (w 0x63c24784af0922 0xd541b3849b0a96 0x49c0c840318626 0xd2c003418f816a))) (q (q (w 0xe941ce84e9060b 0x158e3a7831288c7 0xd541fdc3fb06cd 0xc4c02880b508c6) (w 0x132c0b885628adf 0x132e1d282150ade 0x132c0be817f0011 0x26189846306aa)) (q (w 0x24018805709b5 0x118c1d2856f0626 0x19407981448013 0x1960b686148063) (w 0x139a189c35b0045 0x13941e2831301ea 0x155c11a81450b0a 0xe0c0ad84e100d2)))))) (q (q (q (q (q (w 0x2425c839d030a 0x13842c084ea81eb 0x13a425c800901ea 0xc4e18e877c81eb) (w 0x122c24184130d69 0x8ec1a58082874b 0x3d400484f088c7 0x1e00384e08917)) (q (w 0xb7c06344cb833e 0x122e265848a8ac7 0x8a2b7c3bd0aad 0x3d426d8157033e) (w 0x15f603386da8047 0x3e400280cb0072 0x614041807501ee 0x139c065c19f073a))) (q (q (w 0x136c1ce818508c6 0x3d425c848b0046 0x3bc06585248047 0xe740c284630046) (w 0x3d425c848b09b6 0x155c1de84ea8047 0x67c1ce81850106 0x3d425c848b09b6)) (q (w 0x158c2c940238046 0x15bc27584b90916 0x67c1ce81850106 0x3d425c848b09b6) (w 0x20c31484e68197 0x136c0cf839d030a 0x8c07a84b90196 0x32e07385468047)))) (q (q (q (w 0x19e0d98067043d 0x1382077c02309d1 0xc6435e40f58012 0xbf611682fc8917) (w 0x87a20dc2970835 0x1bc13d81450036 0x13bc271401b81ee 0x133c2b5848a89df)) (q (w 0xb9415c835b05b2 0xb4c17e84ef09b6 0x190c1c0818c85b3 0x1764250844d06f2) (w 0x6361ae82ef061e 0x139c26d801b0991 0x6e116818d016a 0x63626485290c29))) (q (q (w 0x6c172c4ef09b6 0x137c07a80ef05b2 0x6e27584e502b6 0xb660ab819f0835) (w 0xbbc3a182c50d25 0x137c0758157061e 0x13e4364401b8036 0x6e00d84e4858b)) (q (w 0x12b41eb841307dd 0x13aa17ec6ef024a 0xc14278401b8036 0xd760cf84a4860b) (w 0x1aec16f80c709cd 0x3d400d822d06ea 0xe0622b84a0818f 0x106e27382e909bd))))) (q (q (q (q (w 0x73215fc2bf05a9 0xf84217801d0352 0x7f4158846d08ce 0x10dc2cd842b003e) (w 0x12cc2ac830c803f 0x97c00f83330742 0xa5c0dd8591089e 0x137c27184e70182)) (q (w 0x67c0ab83790582 0xb1200fc17d02fe 0x97c128854b0ab2 0x1a342c884b70966) (w 0xca427180c1052e 0x5fc00f82f505ba 0x55c0df820b06f2 0x7c16c84e2803f))) (q (q (w 0x3d400d80ef05ca 0xea00dc4eb018e 0x152c209819107de 0x1bbc07584ad05fa) (w 0x7e0be817f02ae 0x31e0b680f10ad9 0x197200dc01b09d1 0x6dc271417d8102)) (q (w 0x102a0bfc52f09b6 0x136c31c84c9009e 0x14bc0be817f0182 0x11920bec5a700f2) (w 0x15120bfc12701d6 0x1c920dbc3bd0c9e 0x6fc1ce8575073a 0xe741a58007036e)))) (q (q (q (w 0x3bc00d817d0a5e 0xe74182400789d2 0x13ac2e084e48037 0x49c0c8841d0ab2) (w 0x5f60a880ef016a 0x49c2c5866509a5 0x5b40be84d109ae 0x1a140a88007046e)) (q (w 0x6140bd417d800e 0x5f60be84da836f 0x1c0be82370ec5 0xdfa0e6c4cb02fb) (w 0x13ac07784e5003e 0x3842da401f82fa 0x1b404b814f000a 0x1b60d682fb0a7a))) (q (q (w 0x5f40368133036d 0x7e003801f039a 0x3bc0be815102b9 0xef4333801f077a) (w 0x189a00fc007003e 0x3d4118839d030a 0x1582036c01f000e 0x53a04bc43b009e)) (q (w 0x129400d40e18d22 0x5bc1ce81850696 0x1b200dc06d003e 0x132200fc4db02de) (w 0x7c272817102fe 0x136200fc06d01de 0x7c17d836f071e 0x1b4003801b0462))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a780ee800f 0x6e0448076800f 0x10401380130b69 0xbec0d681d703aa) (w 0x1c27440138462 0x12b42098534800f 0x4600884b0803f 0x9e02887170315)) (q (w 0x137a020c47d091d 0x6f4113406d85e2 0x117407385ea8113 0x3a409e40ef87a2) (w 0x5f6077805d02bb 0x12c20bfc1b50599 0xdf42d541b58caa 0x6f61328758836f))) (q (q (w 0x142a0e6c07900ed 0x14a42d041d586b2 0x80a0fec44b03af 0x4441a183410392) (w 0x44433641c9805e 0xc1c348402f805e 0xb161f983aa844f 0x41c082800d0059)) (q (w 0x71414e822285ab 0x10fc0e4802f0d0e 0xb41f383e9084e 0xd0c1a0800d03ca) (w 0x101c1f88107020a 0x128425684a9089a 0x360878111062a 0xd0c1a081c5005d)))) (q (q (q (w 0x101422684830442 0x118416a829d0806 0xf341ea83eb087a 0xb6087811103b2) (w 0xeac017c227029d 0xa740ea41c58102 0x79612585a28393 0x1072111c24d0295)) (q (w 0x4ac243819108b6 0x186c1328057017e 0x4ae04e83f4817f 0x82214ec009082d) (w 0x13d410583b70c92 0x2840ea42d583fa 0x6f421a845f0392 0x12442ac81b7061a))) (q (q (w 0xb5415280090bc6 0x7241c1823e8393 0xa840e641c983fa 0xa8403b41cd875a) (w 0x27403d42d5875a 0xb96126814e85b3 0x28409542fd860e 0x34186802c8257)) (q (w 0x2fc14e810d062a 0x99412a82a50012 0x4ac0ab861b04d2 0x360e4819f00ae) (w 0x138a016c1fd09b5 0x3401680bf8d2a 0x522006c00909da 0xec40e2402d844e))))) (q (q (q (q (w 0x148429682d4838b 0xe241ed87808393 0x724006806b09ae 0x1e400685310012) (w 0xb2035c00d09ee 0x3426b83af02da 0xf841c481d50522 0x13dc03585e30936)) (q (w 0x5e4390402d801a 0x72618181e080d7 0x197c395839504ee 0xe520fec1790756) (w 0xe5c322872b0392 0x108426d41c98756 0x752016c5a7005a 0x13aa0eac26f0486))) (q (q (w 0x15c03d4243801a 0x10540c1426f805a 0x84c0c881b5021a 0x14e42a4841f092a) (w 0x2413783f707f2 0xb402b819f0256 0x60e36883008257 0x6c26a426f81d6)) (q (w 0x5440aa83fb00f2 0xb402b819f0256 0x147c1d981cc8037 0x4ae00d80c10486) (w 0x79c0da845903a9 0x182420985490426 0xf8c1b3849b0922 0x2d406081870256)))) (q (q (q (w 0x15c0cf800d0036 0x1e40e2400d805a 0x13b400682430037 0x6dc27c400d8012) (w 0x624059802d837a 0x12442a585590316 0x7c01d412b8936 0x6240598123005a)) (q (w 0x116a00fc00d0316 0x107429c85490022 0x15c30d8265003e 0x178c006812a8023) (w 0x1bfa008c01109ea 0xeac17e83390232 0x441db820b00f2 0x7c26d402d83ae))) (q (q (w 0xc243288638803f 0x12c40728559070e 0x107429c849506a2 0x4426d802d003e) (w 0x7ec0d3401183ae 0xacc1e68429061e 0x11a41c6805503d2 0x108c2ac86c70886)) (q (w 0x62c1bd837d083a 0x13cc060825b0aba 0x75c00880bf001a 0x62c059807c8023) (w 0x7e28c86cb0246 0xb602b819f001a 0x1322008c01109d5 0x1ae00883b300d6)))))) (q (q (q (q (q (w 0x440fe83b109d1 0x107c2bd85e280fb 0x138c06080b38316 0x1f6035800d00fa) (w 0xe5c39586450515 0xec4008820b02de 0x1f432b80b309aa 0x136c008800d00d6)) (q (w 0x1f6075860080d7 0x135204fc09f0021 0x4404f802d0036 0x5c40e4401b80d6) (w 0x135204fc011005b 0x27c32b80b3038a 0x4400680790036 0x3400f851e8037))) (q (q (w 0xecc2aa8057033e 0x44035801b0762 0x340134011801a 0x1b62006c011016a) (w 0x10b4044401180a2 0x2400684ec8037 0xedc34d400d8b4e 0x4dc02380ee803f)) (q (w 0xdec035c437004f 0x14e412f825106a2 0x10742ca85ed090e 0xd4412f806a8113) (w 0x1ae1868387071a 0x78c136409f86fa 0x4dc029806a8167 0xd441be85390ab2)))) (q (q (q (w 0x49c3c085ed083a 0x82035c15b062a 0x8a403f82b1038e 0x12ac22683e108d2) (w 0xe1a010c4a1095a 0xa641f28021013e 0x11c07383cf0796 0x67c09b85eb00a6)) (q (w 0x62c35582248043 0x12b4226854b00ff 0x67c1a883870942 0x107c03f409f8182) (w 0x842048543089a 0x56c092811f013e 0x1b22010c0c1033e 0x3040ad80210112))) (q (q (w 0x10dc12885908043 0x56c2f583ef06a2 0x1174013407f8182 0x414087803a804f) (w 0x152c20381910d4e 0x56c2af83ef095a 0xee20780eb0632 0x7e006801f09c1)) (q (w 0x138c03580c709b5 0x7e00684e1003e 0x34032c06509c1 0xb7c093803a80d7) (w 0x3427083b70e7a 0x7c272831902b6 0x138a01dc06b09b6 0x136c31c803b0042))))) (q (q (q (q (w 0x7c272831900d6 0xc4a00fc4e909d6 0xe4c00684e10d62 0xec401640218762) (w 0xe3200fc4e9003e 0xee18a87810ab6 0xea035c1f30649 0x34270403b84c6)) (q (w 0xee0ac803a8113 0xec04fc69b09c5 0x7c26484e90112 0x37c10d8144817f) (w 0x31c3bc8606818f 0x53a063c37106e6 0xeb418382a30152 0x9e413a81e10d2e))) (q (q (w 0x1ea010c0210d62 0xf7426d84c9009e 0x8431c813d0822 0x13ac06384db009e) (w 0x132405a8159017e 0x862748089003e 0x1324275803b09c5 0x13a401083b1076e)) (q (w 0x3741e8401f803e 0xee162814e8043 0x14c02382510195 0xb643b482af00fe) (w 0xc3420b80c10142 0xf842ac84690ce2 0x49408f854b0826 0x173424d84910932)))) (q (q (q (w 0x3040ad819f06ce 0xebc1db82a280f7 0x2fe18c85f080ff 0x17e2063c2f10601) (w 0x32e1d083a7021a 0x4f206ec5bb0bf9 0x150206fc3650a76 0x39e0cf82ed03de)) (q (w 0x39a082c19f0c59 0xbec30140e7861e 0x2f40ac8190821b 0x46619582be821f) (w 0xc341c6825f086d 0x1141a982c68247 0x144a095c13d026a 0x5941c6413785a6))) (q (q (w 0x5b42664155862a 0x61e05b844482db 0x15e20c4c35d0a0d 0xd4c142418b88ce) (w 0xd1a0d3c69303de 0x6d6093836b0926 0x37a0e2c2ed04dd 0x174416882df01ca)) (q (w 0xe7a06fc1ad033e 0x9643aa859b08d6 0x98c0aa41c7861a 0x6f40db84368393) (w 0x11c09841cd861a 0xdf415580b2808f 0xc342a0838d068e 0xfc42488559062a))))))) (q (q (q (q (q (q (w 0xa22059c365092e 0x4c6103828702e2 0xb220eac5b50b71 0xb7c0ea41d7833a) (w 0x62e2ea818a83ab 0x12320f1c1650865 0x9441c240dd81ba 0xa9415141e786fa)) (q (w 0x9c029815c83d3 0x1d420aec54f004f 0x1b4406341fd82d2 0x58c04b40c785e2) (w 0x5ac1df8396812f 0x3040a985008427 0x3bc0e640c1833e 0x9c0f381228437))) (q (q (w 0x104c2ac8161062a 0x9e2f1849b0922 0x2c419680cb0689 0xa5c13082b10176) (w 0x2c60fd825309fa 0x192a05dc3bf06e5 0x79e2b380eb0622 0x8a616f86030835)) (q (w 0x1bea121c6590725 0x156410d425382c2 0x124402e804d0826 0x1361b383e30936) (w 0xd8a02ec2e70eb5 0x5840ae421b85e6 0x175c149820c82bb 0x139a12fc1a104b6)))) (q (q (q (w 0xb4c17f42618b2e 0x70616981c084db 0x3ea137c2dd09cd 0xbdc27340fb85a6) (w 0x9de17c84e684eb 0x139a142c2f509cd 0xcdc2734289866a 0xa7616d84e68527)) (q (w 0x139a07bc0f709cd 0x179427340f981f2 0xaae32884e68547 0x139a158c67709cd) (w 0x177c27341ab8356 0xafe35d84e68567 0x45a162c33b09cd 0x1dcc273411785a6))) (q (q (w 0xb563b884e6858f 0x14aa16dc6f509cd 0x1a8c27342dd85a6 0xbde29984e685eb) (w 0x139a17cc61309cd 0xb4c0ea42fd888e 0x8a6169822883ab 0x97e177830f04bd)) (q (w 0x58c2b883510c39 0x572169c26900b6 0x55c1f1415d86f2 0xbfe027869882af) (w 0xaba182c36d0589 0xb3a14dc29b0cd6 0x3ac1d442cf850a 0x61e14b8186860f))))) (q (q (q (q (w 0x44c05180430071 0x12021c195032e 0x54c0f340a38afa 0x126c20984910b62) (w 0xc243b2411386ca 0x104c2d8812a8627 0xc960b885768257 0x822195c1590aa5)) (q (w 0x3c42cc420983be 0x36606c813a865b 0x1360b0819f0099 0x16da09dc27706e9) (w 0xafa199c349069e 0x36219ac2f50e5a 0x1ec26e40d98c46 0x12442ac815d09c6))) (q (q (w 0x67c1b3849b0826 0x67c04184b909c6 0x5760cf854c80f7 0x3060ae80c109c5) (w 0x178424d83e105fd 0x57427f84cc82bb 0x67c04184bd0a0e 0x304282818909c6)) (q (w 0x1c276407b80f6 0xb2a03dc07b09ba 0x20e13782c50606 0x1ea060c3b90b8d) (w 0x1bac3068371077a 0x62611b84e280f7 0x138a0d5c31f0355 0xf04271422b8456)))) (q (q (q (w 0xb161de84e2846f 0x138a06ac0d509c5 0xeec271422d845a 0xcde1e184e285ff) (w 0x138a19cc3b309c5 0x9e4271423b8476 0x8be11784e284f3 0x138a15ac2b509c5)) (q (w 0x34427142818502 0x9ee13d84e281a3 0x138a13ec27d09c5 0xa7c271427f84fe) (w 0xa8615084e2853f 0x138a102c20509c5 0x36c27142398472 0x9c613884e281b7))) (q (q (w 0x138a139c27309c5 0xadc27140cd819a 0x76e15281da856f 0xf1a19dc2a50791) (w 0xa94120434b854a 0xa2e152828a8483 0x1f2152c2a50789 0xd7c2fa407d8622)) (q (w 0xdb61d8826086bb 0xc120e2c3110389 0x36c15b43058772 0x9e41cb436f8472) (w 0x9c613881e086ff 0xdca1c4c3bf04c1 0x36c0cb438f8476 0xe9e13a85d0873f)))))) (q (q (q (q (q (w 0x198a1d9c51d055d 0x23c03943b7852e 0xde01b847a80e7 0x15e02b813906d1) (w 0x4e635882790485 0xd040598111038d 0x125c2ac83f10e52 0x64404e83150922)) (q (w 0x10ac21b409d82b6 0xe20d2c1a50323 0x6240df41c781f2 0xece1d9836a8487) (w 0x163a1ddc6470741 0x77c14543bd83f6 0x2a40f4428b8646 0x9f613e83928153))) (q (q (w 0x126c2a5809d0d4d 0x6ec020409d86ca 0xe4a020c2eb06ba 0x174c02642eb84f2) (w 0x67c1b384910ab2 0x5f61e9817c809b 0x412b826703b1 0xaf4007804b041a)) (q (w 0xb0c2fe82c90cfa 0xe32000c2f10342 0xbb40f3400f8632 0x79e231837283b3) (w 0x69e18c80eb034d 0xab2060c2770181 0x5b201ec2af007a 0x194264416d82ce)))) (q (q (q (w 0xf406282ae80cb 0x31614f83ac807b 0x47e092811f07ad 0x732026c25b0099) (w 0x1244209855902fa 0x9b407b41258936 0x126c095849082fb 0x37602d80dc8257)) (q (w 0xdca0e6c24503d1 0x75a106c23b093a 0x16cc1f641d781ca 0x10da122c3110dce) (w 0x2f4302401b8036 0x1d9c0f9828a84af 0xcdc1b941f38426 0x4ee118813a84cf))) (q (q (w 0x10a145c0ab03d1 0x16b41b142ad82ce 0xdf421b42af85e2 0x13c1f142bd86f6) (w 0x15042d886b68593 0x18b418782ed0922 0xdf412884a286bb 0x2a612580a884a3)) (q (w 0xc92125c2a7067d 0xa9e27081710b7e 0x176a192c6470d19 0x5f400241298252) (w 0xb3416881ad0366 0x3a409a417d81e2 0x48c1c380ef06a2 0x40c08085dc81d3))))) (q (q (q (q (w 0x40e0c881a88203 0xaea091c28504dd 0xe12024c0550092 0xc0c137405584b6) (w 0x64619b838e826b 0xd020d4c2990449 0x59422441b3862a 0xa6600f84b8844b)) (q (w 0xdd215dc58d0a21 0xeec1b1433f8e5a 0xdf613c839a86f7 0x3ce0798275035d) (w 0x6be17685c30919 0xeee09382ed0849 0x52a1e0c16b026d 0xa5c15d43c382d6))) (q (q (w 0x6241b942bb84ba 0x4960b08124878b 0xaf618d80ef0579 0x5d60ba859d0b0d) (w 0xc6e0b3859f08fd 0x14220c5c18b0421 0x145a108c4bf001a 0x12e21e3c4c7001a)) (q (w 0xc6416943c9801a 0x3bc15e81ea85a7 0x14e02980e9061a 0xacc07b80d70145) (w 0xfe01f81fc8147 0x48a06bc2ef09bd 0x12a417483f10dee 0x49c18a838d0b7a)))) (q (q (q (w 0x4d415540e982b6 0x3be15f8261060a 0x20e39d82190105 0x624116824305e9) (w 0xa140414135893a 0x6140b64083857e 0x276093809c82db 0x3a0f5c35705ce)) (q (w 0xde41db400f82b6 0x12442ac86fa83fb 0x8b611b82ea8433 0xcaa06ac0d50991) (w 0x16c06c4243816a 0x132206cc16304d2 0x9ec26442ab809e 0xb16162838e857b))) (q (q (w 0xa9e0af82a70991 0x87c17ac0630991 0x1b8c195c24f04c6 0x92c1c2438f833a) (w 0x12bc25384850742 0xe3c161846f08e6 0xde418782b905c2 0x1432125c32f06b6)) (q (w 0x7f427e80830276 0x128425584af08d2 0x13b41bc838509da 0x74c01f80288107) (w 0x33c04280150b26 0x98c264401580c6 0x20a00ac32b002a 0xe0c1528015062a)))))))) (q (q (q (q (q (q (q (w 0x11a427e84de8053 0x92c1c2813b0956 0x542768379061e 0x13840148383054a) (w 0x542ab84e0802b 0x1c26e401584ce 0xfe27683610053 0x2ec2758503002a)) (q (w 0xd8400384dd046a 0x143a00ac4e109da 0x82c19a806388aa 0x149c13384ed002a) (w 0xd8427680070a0a 0x74e22a84de8107 0x20e04180bb007d 0xd6c19e829708a1))) (q (q (w 0x20e00a808309da 0x82c041833509c9 0x99c01f4083802a 0x434272403f8106) (w 0x74c19a403f807e 0x13b400a823d0416 0xfe01f84e50476 0x13ac19381650a29)) (q (w 0xd8400384dd0322 0x1c0c885048107 0x10a05dc4ed06c2 0xb7c06c84c902d2) (w 0xc44075833706ee 0x34606884c88087 0xd84003804309b9 0x5404184db0476)))) (q (q (q (w 0x10e01f84ed0176 0xa5c28886af0079 0x67c00380790536 0x96c04184db06c2) (w 0x129c2ea84a1095e 0xde402a84ab08d2 0xfc275830f002a 0x7ca01ec4ed0086)) (q (w 0x79a021c4dd0802 0x1d140f940558266 0xb04105805502d6 0xf400a803f058a) (w 0x15402184da80ab 0xb041058361000e 0x5401f803d058a 0xefc26e401589da))) (q (q (w 0xd84003803d002a 0x3ac169401589da 0xfe0af81c4807b 0x3a2021c25b0719) (w 0xa3425c82df067e 0x96c18a800d024e 0x13a412f84e503f6 0x19fc1c082c680ab)) (q (w 0x132438084b9002a 0x7ec02a84dd02e6 0xe3425483f104be 0x5bc275831504b6) (w 0x78202ac15109d2 0x92401580fd03ea 0x140f28095029e 0x51428d83af008a))))) (q (q (q (q (w 0xffc04780bd03b6 0x13ac18a838d095a 0x137400384ed02a2 0xb0c072819d0a52) (w 0x7dc19482b90dd2 0xd1c1a084e50642 0x180c17e82df05f6 0x137400681270972)) (q (w 0xfc402a84df02ce 0xe3425384a908e6 0xc54105815104b6 0xae274816f09d6) (w 0x34276820d0971 0x137202ac4e9000e 0xac02a807982ce 0x156413481548057))) (q (q (w 0x14a41ac83670922 0x90a015c4c50056 0xccc2a0405585e2 0x1a40a280e506b2) (w 0xc6401584e102a2 0x1a6178816f09d6 0x14a403480550971 0x1a609384c280ab)) (q (w 0x139403485850971 0xac270815100aa 0xb0a02ac4df0a52 0x9ac076834f034a) (w 0xc6400780bf070e 0x156412c830d0b62 0x13940f582f6801f 0xd641b28491001e)))) (q (q (q (w 0x14a401584e102a2 0x1540e1816f09d6 0x139407885b4801f 0x15400782df05da) (w 0x722007c02b09c2 0x3c03c40558ab2 0x77c055807e801f 0x1a4411383af0076)) (q (w 0x13b437f808101c6 0x13a40b384dd000e 0x1ba416a403b801e 0x16f425381fb08e6) (w 0x1aa413181c901ca 0xc5409381510a52 0x164c16f84ed041a 0x138401d858509ca))) (q (q (w 0x59c26e80070056 0x3e262800f09d2 0x1bc264402b8b42 0x138412f84de8077) (w 0x13ea034c4eb09ca 0x22426e406f8422 0x20617184e480f3 0x13b2041c1710991)) (q (w 0xf1c2824089818a 0xd541928366812b 0x58429f40ab86f2 0x58c39140bb8bc2) (w 0x132205fc05b04d2 0x5a426440c58d12 0x3a603a81e881b3 0x94204dc09b0991)))))) (q (q (q (q (q (w 0x67c08940ed833e 0x11c424140f185da 0x56c188848905de 0x44e10684ec81fb) (w 0x136a0a2c3ab09d9 0x13b2026c4e1009a 0x5a619d8155875a 0x13b2026c15b0099)) (q (w 0x3fc15840098012 0x139426f81710292 0xb9c17983090512 0xebc08583450686) (w 0x28420b81110552 0x14dc28081270186 0x7c426480f102a6 0x125c1f8849b0a96))) (q (q (w 0xe74148819f06ce 0x2627084db0012 0xa44004821502d1 0x262708361030a) (w 0x136c004819f0a15 0x30e19c84ec8013 0x139207fc3c909c1 0xaac206410b81e2)) (q (w 0xa52088c24f04f6 0x11406f81570612 0x1564085822b0ed6 0x4440cf83670922) (w 0x37e0a9800d09c2 0x137a088c29f09d9 0xf4408f40df81be 0x173400e82d9025e)))) (q (q (q (w 0x13c05a80af02ae 0x126c209804707c2 0x760a9819f06ce 0x67c09380b30a01) (w 0x74179800d02a6 0x14c2ff401d81be 0x104c02383e101da 0xd9c24885590936)) (q (w 0x760a9801d033e 0x11e0a9819f0a01 0x132200ec01d09d5 0x2d400e84e10262) (w 0x36006810b008e 0x34003801f09d9 0xec42ab84b9001b 0x341b0802309da))) (q (q (w 0xec401684c8803b 0x341b0802309da 0x9743568256803f 0x137c162801f00b6) (w 0xec4229801d09c2 0x341b0802309da 0x13b200ec00d0972 0x341b080230532)) (q (w 0xd840118112803f 0x143a016c01f001a 0xd141a081fb062a 0xd3c3a984ea808f) (w 0x120c23c855905ae 0x1fc19480470902 0x8a408b814f0116 0x54c0cf8373057e))))) (q (q (q (q (w 0xb40938075021a 0x8c276801d003e 0x382023c00d06c2 0x11c11a8209049a) (w 0x7941d74047803e 0xe408b811b029e 0x522029c0750566 0x3ec0bd812307e6)) (q (w 0xd408681bf0006 0x17bc172400380a6 0x614001800501c6 0xd8401184ed0266) (w 0x11c00e801f001a 0x1635c80148007 0x5200ec0c10029 0xdb400a401f841a))) (q (q (w 0x8e1aa862c802b 0x69a01ac1d50101 0xa14077404782c2 0x1061af804080a7) (w 0x91202dc159031d 0xd541bd407f85c2 0x22e1dc84ec8103 0x13b2057c3b109d9)) (q (w 0xa4c27640b3876a 0x30614484ec816b 0x13b206fc49d09d9 0xa8427640e185fe) (w 0x3b61d784ec81c7 0x1322077c39d0695 0x5dc264406180c2 0x44e0bc84c881f7)))) (q (q (q (w 0x132208dc2870991 0x34c26440cf819e 0x17e02f84c881a7 0x1322064c0c90991) (w 0x9fc264411f84e6 0x4be14084c88247 0x5ea04cc0990991 0xa440aa408f811e)) (q (w 0x9402f80848263 0x52a02fc2db004b 0xaf410f40858152 0x3040a2414b85ea) (w 0x5a607d839882af 0x187a0b8c28f06c5 0x56c0b8417386f2 0x150c23986b282ef))) (q (q (w 0x5e00b809a82f3 0x91a04dc58101e9 0x13ac1b0818501de 0xbb40eb417b800e) (w 0x16c01d8147043e 0x126c248854b0b62 0x1c272809b0972 0xdf418482790456)) (q (w 0x5ec31680f502de 0x13ac003835509ca 0x44c01d81428137 0x152c02d403b81ea) (w 0x126c32084e480b7 0x137c003835500b6 0x13ac01d814d0972 0x42c26d403b8136))))))) (q (q (q (q (q (q (w 0x52a01dc0070076 0x3840cd4017802e 0x66c05a812c80b7 0x3426d409b828a) (w 0x51e030813e8217 0x50a0a6c0b70765 0x94341414380c2 0xe60698038804b)) (q (w 0xcbc2d484930365 0xc540f1416f85ce 0x63e0b6814282f7 0x6460aa80a90785) (w 0x7820b4c12f02d1 0xbd400b41118222 0x65a00bc2bd045e 0x67606a80e101b2))) (q (q (w 0x13920d2c1310d39 0x7c27440d781ae 0xd741a485e6834f 0x9409f41bf8342) (w 0x11c26d800f00c2 0x137c11c802589ca 0xbb40ad80d1037e 0x18627284dd034e)) (q (w 0x13841178025002d 0x11c26d800f00c2 0x34427281a705da 0x960898396802f) (w 0x13ac030c2c509d1 0x3c426d40d1802e 0x13ac061812f004a 0x139400b80d109ba)))) (q (q (q (w 0x963688056802f 0x3426d818d00f1 0x5e26e80170972 0x136a017c02f0289) (w 0x185a016c02b005a 0x34626d8057801e 0x13a4176835902ed 0x5c270802d04d2)) (q (w 0xb6272831909ba 0xbb410583590139 0x137404f811389d2 0x44a097c02d09ca) (w 0x1394016812f01be 0x18425c402d89ba 0x84084406180f2 0x80c20381070882))) (q (q (w 0x16404881a30172 0xabc0da849b0096 0x178c305863d0776 0x3c1cb824f06b2) (w 0x18417680f109b6 0x30c00b815909c2 0x13ac18884dd024e 0x13a200bc4e5005a)) (q (w 0x3c26d80f1013e 0x13ac061801706fe 0x5e27284dd005a 0xc3c1ec80490585) (w 0x2010c5b105da 0x624885490b62 0x5a016c0eb01b9 0x38404f4049833a))))) (q (q (q (q (w 0x7425c404b802e 0x139401e84e080b3 0xac27584db0092 0x224046403d8096) (w 0x36c0cd8037005e 0x59c0a4404981c2 0xf601e84e88097 0x39a030c20506dd)) (q (w 0xab426d80eb02c2 0xf400b80e109ca 0x33408a403d89d6 0xc8a03cc197032a) (w 0x2361ca872b0606 0x5c07080790289 0x24605a814480f3 0xf400b816b00f1))) (q (q (w 0x11cc38582fc802f 0x1a420c8043094e 0x13426d823f09d2 0xac275801709ca) (w 0xf627084dd0972 0x1fc194828b01d9 0x3ac07e84df0276 0x137400b84e5040e)) (q (w 0x13ac274803d09b6 0x12441c5812a809b 0x11c03682330c5a 0x136c0cf80eb0632) (w 0x12e401e823f009a 0x15c26e84eb09ca 0x136a01ec03d0972 0x1374006804d8056)))) (q (q (q (w 0x51201ec03d00db 0x3a40aa4079811a 0x35c1d2848880ff 0x3ac188861109be) (w 0xac26d80af02a6 0xf400b84e509d2 0x137a01ec4b909ba 0x43c0a140af8aca)) (q (w 0x49c1b5849b0a96 0x1374004800f05da 0x12e407880d0816b 0x139425c803d016a) (w 0xf603684dd002e 0x10a036c311060d 0x3ec0cb404382c2 0x1b603684da816b))) (q (q (w 0x51a05cc08b06e1 0x29408a40cd82da 0x5140aa8197032a 0x5ac04640d181b2) (w 0x13a401e808b028a 0x72406c8136811b 0x11cc253808d09d6 0x136c01e80170e16)) (q (w 0x22c06840db89ca 0x139403680da81a3 0xf408b804a80db 0x3ec03c404b80da) (w 0x512036c03d0166 0x740344079853a 0x1a601e8017000a 0x34601e80d109d1)))))) (q (q (q (q (q (w 0xffc0498087005d 0x12e425680b7009e 0x22c03482630392 0x3440af84e909d6) (w 0x12c01e8017011a 0x89c076401789b6 0xc4c0c1402f83d2 0x18dc05984e501d6)) (q (w 0x1b40af8017007a 0xbb402384ea807b 0x5e01e84e5002e 0x4740cc80c90071) (w 0x51404883290366 0x5c26d403981b2 0x73404c40178056 0x64c07680370152))) (q (q (w 0x12e19b809e807b 0x13e00b803b09b9 0x3ec11b85bf02d1 0x5c3a384e480d3) (w 0xa5c0d480ca80db 0x7e4237844d095e 0xcbc37384750402 0x67c00b83110872)) (q (w 0x21e27284db01d6 0x13aa02cc05909d1 0x21c13b807b80f6 0x21e01584db09d2) (w 0x5c003806909b9 0x236043853100d3 0x234048c3370789 0x5c00384dd010e)))) (q (q (q (w 0x13843af8058810f 0x136c07581610dfa 0xde4272800709ba 0x21c02cc02b002e) (w 0x58437e813a811b 0x31426d409381d6 0x1374274808d0126 0x21c1bc84e5000e)) (q (w 0x1bf417c408d802e 0xac26d80eb02c2 0x13a4049c3370312 0x13940438379011a) (w 0x21e00b800709ba 0x11dc1ef851109c1 0x21c02684e50e16 0x23413b8712811b))) (q (q (w 0x13a400b800709ba 0x5c00384dd0122 0x24c02c808d89d2 0x13a400384dd09ca) (w 0x16600b808d06f2 0x11bc25781ef0d19 0x136c075815f0e16 0xb8419780870622)) (q (w 0x4ec015801709ca 0x1374133805909d2 0x1641188017000e 0x21e26f805989d2) (w 0x11cc242876f068d 0x3ec0fd84e100fa 0x35c2728311010e 0x13741df805909b6))))) (q (q (q (q (w 0x2362748017000e 0x138403e85bb041d 0x164272808d09be 0x138203ec4eb09b6) (w 0x139403484df005a 0x136c03e84eb00b2 0x2c405680b4805b 0x119c24284b50d4a)) (q (w 0xa9c043829702f2 0x3ac0cf8311077e 0x16426d80d709ca 0x1374274802d0416) (w 0x12c2758017000e 0x5c00384dd005a 0xbbc023400789d2 0x1c26d805909be))) (q (q (w 0x127a003c02b09ca 0xcc409482210352 0x125c040844d07e2 0xa5c3178333091e) (w 0x3ac1d4863706aa 0x13940038311002e 0xfc07d402d89b6 0x13742758237073e)) (q (w 0x3ac01284b90076 0x1c00b83550c6e 0x9601684e50622 0x764016c2a709d5) (w 0x126c24884130b62 0x942728007020a 0xb4063402589b6 0xd5407581af0622)))) (q (q (q (w 0x136c2728017000e 0x5d40274025804a 0xd8a012c4eb004a 0x39406640018002) (w 0x1372000c64d0002 0x94003863700da 0x17a4080816e805b 0xde4003835509ca)) (q (w 0x136a01dc017004a 0x1c31b84e5008e 0x1c7c270403f804a 0x1392023c37906aa) (w 0xde400383550bd2 0x63a027c017004a 0xfc012804f02ca 0xc2c00d404f805a))) (q (q (w 0xfc401d8193023a 0x954132844d0b62 0x3542478491092e 0x12e4112802302e6) (w 0xc44023800f09c2 0x1c31b835509ca 0x13c0168017004a 0x5940324023807e)) (q (w 0xfc011820b0bd2 0xde4003835509ca 0x12e2011c017004a 0x412a82650042) (w 0x1941b184910342 0xfc0b985e902ca 0x1394188802d0046 0xde4003863706aa)))))))))) (q (q (q (q (w 0x71a000c017004a 0x1e0c980c901a6 0x22200bc2c10001 0xbec000402181c2) (w 0x960d680008047 0x2016c2d10001 0xb2c000403b859a 0x11e18f8000807f)) (q (w 0x2027c31d0001 0x198400040598ae6 0x1a60d8800080cb 0x2036c3a30001) (w 0x4c000406780ce 0x1f60bf80008027 0x2040c7110001 0xa140004087859e))) (q (q (w 0x24e3b58000811b 0x204cc2a30001 0xe24000409f84ea 0x2b60d580008153) (w 0x2018c0310001 0xcb40004015802a 0x2d60be80008163 0x40a062c7150001)) (q (w 0xe9c0004017802e 0x3260798000818f 0x2065c2610001 0x14c00040cd8b06) (w 0x34609a800080a7 0x2001c0030001 0x4e400040d3843a 0x6086800081af)))) (q (q (w 0x136c07b80710199 0x15602a849080e3 0xdd201bc03700ed 0x2ea058c08d0162) (w 0xc26d40bb862a 0x13c0f0400389ba 0x2b60638207015a 0x13aa066c20700b1)) (q (w 0x36e27480710176 0x37606680b509b5 0x3ec1cd40e781b6 0x8b40ae80e98236) (w 0x39c00684dd019a 0x33627480db0972 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16711753881),(1,16711680180),(2,136903493427353),(3,869298093987512348),(4,954862085170012225),(6,4362510361),(7,1548469),(8,1531292598487195673),(9,1121513418694115480),(10,139104932274278),(11,3911115113777477492740),(13,103367511486089831526269000),(14,1121506821087109222),(15,16711360608),(16,120409476284512),(17,16712016073),(18,14295834821),(19,563016480384786457),(20,12885942392),(21,181),(22,15839297700),(23,981878737615175777),(24,12147957893),(26,959356888704426087),(27,1450136),(28,911201247287505953324329123868),(29,15839592612),(30,589317796307333845737150357532),(31,15839592644),(32,544996034964373577),(33,14020088505352818696245),(35,16980484301),(36,869278849178533917),(37,136903493427296),(38,52),(39,16980484331),(41,1121505171819757670),(42,207266331238429),(43,14295670937),(44,16980484314),(45,869291495844200544),(46,4612235524109629186108),(47,7969898751338826481692),(48,77379369928058337626300512),(49,9298059802902398820449),(50,139103993299132),(51,990910679572750469),(52,128657491927237),(53,138554371817693),(54,139102986649788),(55,954873085051469896),(56,14295023668),(57,810731505810702365),(60,140753125752934),(61,136904767930421),(62,1062977069637009608),(63,1153041361642963041),(64,129757943111893),(65,16980090908),(66,14966816865),(67,136902352339046),(68,140752186228832),(69,141303955857534),(70,16712015974),(71,1135012671898681373),(72,136902688120928),(73,990910679573143700),(74,1135023667216056444),(75,38388006895661207014055961),(76,117111478583398),(77,9445602248437967863910),(78,4612231018860465782849),(79,15638012006),(81,972894630453649510),(83,14631313578),(84,139104932601958),(85,572025880273862753),(86,139102516748390),(87,900786452437893152),(88,136903493328998),(89,141304224292990),(90,136355281281205),(92,136904768495742),(93,69827377963061),(95,1878069769794920477),(96,131407411134566),(97,141304223744096),(98,140754468823228),(99,129756667912294),(100,110513066385510),(101,17181909094),(102,1117009815777828966),(103,106113677860892),(104,1157562007995334752),(105,129756667609237),(106,106113677393948),(107,1153060607459237984),(108,12953559068),(109,1135043459834437734),(110,139104865656884),(111,141303955308640),(112,141300197212256),(113,122606217838688),(116,1139540462392582172),(118,15973728382),(119,1157561456562004065),(122,14228119617),(123,1335398),(124,1433702),(127,14228324417),(133,12080128025),(136,1053964922042433632),(139,1400935),(140,13208400240362920927302),(141,139103053717532),(143,121510732496924),(145,121509792972828),(146,207266331140149),(152,17180901471),(155,1540199),(160,12617949346),(162,17181819006),(165,7969952814325564178460),(166,36573843403010711197294617),(170,17181687934),(171,140753259970662),(184,37783396506507136058753084),(189,572025880273813533),(192,288265013855240208),(195,4686035998005518376985),(197,4685909894469320441876),(200,1153060605780803681),(206,106111328583708),(207,974901),(210,77375901566318181257625620),(219,1711436583985127484),(222,1711436583582408764),(224,1630311),(229,1477237309136511044),(233,109959686447201),(244,122610177523809),(248,544988886930464797),(265,139104932823233),(268,207266465685564),(269,206716307161161),(273,1736892),(275,1958059),(277,119311307448416),(279,119311307055200),(284,119310501748832),(288,977397680794959969),(294,1736859),(297,208915733127221),(310,136355079848039),(311,130857454583910),(312,1139539363417915488),(316,139103053717600),(318,1153060608667132000),(326,13577290084191100805168),(339,139093858558005),(342,17181450421),(346,122610379333728),(347,9445723876418527690848),(349,4685909890618882261021),(356,4464382310955767537689),(365,1081446),(366,16643973223),(373,1153060608667197536),(378,117108257234972),(384,4464580473187864035364),(386,77682671442750254937022566),(390,208915598762044),(397,1581237),(403,572025878663045180),(411,141303955857504),(413,1157563659343888481),(422,4686035995258887045140),(478,4612172460518357344285),(480,16980123751),(504,3481969),(510,4686035991408918568989),(521,3547445),(530,36574359943354027390402592),(536,3514697),(550,3383639),(555,27716804681),(572,3383655),(599,3383679),(657,3579091735398568075293),(663,2072757),(672,37783433413511580186640444),(676,3416405),(680,4464580473187864035348),(684,3416445),(692,38388006945228844958187568),(713,136904768659609),(724,25233924199),(735,1941692),(740,3137917),(746,3449173),(753,3080313),(784,1531292599292960788),(793,1540295950257053766),(794,1720444884832018494),(797,13422764137),(817,1720444884832018526),(837,37783433363966486458794044),(871,37783396389387154044985369),(875,954846687443263509),(897,37782916796566383028838425),(898,14093884498194169970782),(899,188025011970118),(902,1540248),(903,16980123800),(918,136903761911961),(925,136904768659655),(958,15705219276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x2d610380590169 0x39e038802709d5 0x55c0348079007d 0xfe066802101c2) (w 0x6403980d5056d 0x784035809303da 0xe2035c0990456 0x15041f883510592)) (q (w 0x67c31d8369092e 0xfc035830902c2 0x33401080e102ae 0x1c407384eb0266) (w 0x12e4038800d09ba 0xfe06e803989d2 0xe4c31d824f0299 0x1df2035c0c701d2))) (q (q (w 0x33401c80b302ae 0x554148806b008e 0x33401c84b90166 0x22402381e080d7) (w 0x1374059815705d6 0x1ac2744079801a 0xfc00684dd00f2 0x3606680390972)) (q (w 0x9bc18283030101 0x2341b8873b06ea 0x3600680b10006 0x81c03a802f014d) (w 0x52a017c0db001a 0x3840ab80690092 0x34017822f0042 0xcec03f402f81b6)))) (q (q (q (w 0xbc06d800d040e 0x52c04785be8073 0x8bc31d8025018e 0x67c04e403f801a) (w 0xfc03ac4eb00d7 0x13a426e81330416 0xbe01780710072 0x3bc1c94039815a)) (q (w 0x5ac036403f80b2 0xfe0178207007e 0x3401f82170145 0x137405e80ae80e3) (w 0x1c408d824f0072 0x26a01fc02f007e 0x5540f480a50066 0xce01782070166))) (q (q (w 0x2f4103808300d9 0xa9c26e8127084a 0xbc105835909b6 0xfc01980390c76) (w 0x3b41c880848067 0x81c0f080c1028a 0xfc019802f0506 0xe605a802e8067)) (q (w 0x9e4117806705b5 0xbc00680390066 0x2342c9402f89d2 0x1302006c00d005e) (w 0x10a013c125004e 0x48c0f0402f862a 0x342704033823e 0xfe023827c8073))))) (q (q (q (q (w 0x10e0aa81570221 0x11e27580bb09b5 0x34033c0ff09b9 0x67c013836680db) (w 0x1da013c00d09b6 0x9c070815501c6 0x1372013c4eb008e 0x9c03640098012)) (q (w 0x9bc0dc8706804f 0x2ac2478329089a 0x17a023c09f0bc6 0x9c06780470472) (w 0x89c01e404789d6 0x188402280d90292 0xe401784a70baa 0x182017c0cf09b6))) (q (q (w 0x16c0ab812d0066 0x3e4067802f01c2 0xbe013804709d6 0xd5426f82190435) (w 0xbc26d84eb02c2 0x96c18a81708067 0x13ac0cf816109c2 0xbc31d800d09b6)) (q (w 0x1382017c033033a 0x136c275815f07fa 0x1382019c02f001a 0x136c006804903e2) (w 0x9e013802f0066 0xc340db81bd0035 0x123c248844d0ab2 0x54c0cf81c30bc6)))) (q (q (q (w 0x18ec09283648037 0x1374275819f0036 0x3401384e109b6 0x9e06482da8037) (w 0xbe07b800f0281 0x6a019c0e10559 0xc416d401b805e 0x340b58222805f)) (q (w 0x3400480318036 0x30c01f80428013 0xc400484dd01ea 0x6a004c01b001a) (w 0x2627480090a5e 0x21c02981d106e9 0x1a00dc009011a 0xc00e80d9006e))) (q (q (w 0x9041ba40078012 0x2341b88337001a 0xc600380090006 0xc140ee830300f9) (w 0xc401bc72d04de 0xc1b88375000e 0xac004808d001a 0x145c04b84c0800f)) (q (w 0xd32018c007001a 0x2dc15d403d82c6 0xc412e803d098e 0x7400d86d701ca) (w 0x34426d8007001a 0x2341ba83710116 0x97401e401b8012 0x3436b803900f6)))))) (q (q (q (q (q (w 0x22c06884db000e 0x24046837506e2 0xdc41ba801b006e 0xac004808d001a) (w 0x6c01380028037 0x37c065401d8012 0x9e00483610052 0x25403783150779)) (q (w 0xc013801d005e 0x34003801b09ba 0x2405480078012 0x24003801500ce) (w 0x36409b8007801a 0x4c0e080068013 0xb7402a8366801b 0x13ac27480070012))) (q (q (w 0x4e0e08012802b 0x58c0c383270981 0x54011800d0172 0x52006c04d0012) (w 0x2e2009c0070026 0x2dc00a80230316 0x4c28b805104ba 0x4004800d098e)) (q (w 0xd4402e4001802a 0xb40b185510612 0x6426d84e9006a 0x94049804500e6) (w 0x13a2006c0070456 0x136c0b184b90d9e 0x4004800d049e 0x4425d400d8056)))) (q (q (q (w 0x16a42488549017e 0x3400484e1000e 0xb9c0bd400d89d2 0x462748009000e) (w 0x36000800d0066 0x3400880010091 0x404884eb0012 0x1a2a000c0070782)) (q (w 0x137a006c31502c2 0x115c24740118002 0x1c1ab80110436 0x1724129401389d2) (w 0x1c197819f0e0a 0x543878062802b 0x1c00084db052e 0x18d40508180802b))) (q (q (w 0x7fc09084af0cc6 0x94c00685690942 0x6141bc8161062a 0x44174832f09b6) (w 0x314138400d800e 0xcdc01f816b0426 0x4c00a800d09d6 0x4c0e9801e801b)) (q (w 0x36003800d0002 0x12e426f83150e05 0x426d800902c6 0x6ec09885228023) (w 0x22c00084df09c2 0x1426d8009001a 0x1600380130022 0x22c002819109d5))))) (q (q (q (q (w 0x692002c013001a 0x2436b819f04d2 0x426f81bb003e 0x22c002804b09c2) (w 0x1c00984db001a 0xad402783928003 0x13ac01f815503c2 0xdcc00280210002)) (q (w 0xc6c009800d0116 0x42c002c4dd0003 0x3c38640098972 0x16406940098012) (w 0x1ac002400d840e 0x1c173820b09b6 0x3e004805709d2 0x400480570005))) (q (q (w 0x400784ea8003 0x2411980928007 0x2c18b8016801f 0xa343198119039e) (w 0x137c0dd81cb03f6 0x113423c843107e2 0xd942478499092e 0x1c09382e706ae)) (q (w 0x14001811b001e 0xe004820b05ea 0x2f409381590849 0xd5c00182e7000a) (w 0xe00084e9000e 0x82c173807509b5 0xc02005c007000a 0xec02080e506a6)))) (q (q (w 0x54426d826d09be 0x1a402c832f00ca 0x3c10f80c305ce 0x4005827901ae) (w 0x1c0018207045e 0x39400640038012 0x16a424d8413027a 0x1400584db02a6)) (q (w 0x15c0038003008a 0x427440038012 0x45c00340018006 0x53c000824c8007) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h22 h28 h44 h56 h58 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u43 := (R (R (R Z3991 u20 20) u84 84) u107 107)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u56 Z2031 56),Z3469,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R Z572 u28 28) u44 44),Z2371,Z3826,(R (R Z572 u28 28) u44 44)⟩,⟨(R u22 Z1087 22),Z2700,Z4073,(R u22 Z1087 22)⟩,⟨(R (R Z1574 u27 27) u29 29),(R u57 Z3117 57),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R u43 (R Z2191 u41 41) 43) u44 44),Z3617,(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z725 7),Z2418,Z3873,(R u7 Z725 7)⟩,⟨(R u56 (R u22 Z1186 22) 56),(R (R Z2801 u86 86) u120 120),Z4151,(R u56 (R u22 Z1186 22) 56)⟩,⟨Z1726,(R Z3232 u64 64),Z1726,Z1726⟩⟩,⟨⟨(R u71 Z367 71),(R Z2271 u107 107),Z3691,(R u71 Z367 71)⟩,⟨Z777,Z2541,Z3951,Z777⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R u56 Z2881 56) u64 64),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3306,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨Z478,Z2344,Z3754,Z478⟩,⟨(R u65 Z843 65),(R u56 Z2648 56),(R (R Z3990 u20 20) u84 84),(R u65 Z843 65)⟩,⟨(R u22 Z1518 22),Z3052,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3339,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3563,(R u1 Z38 1)⟩,⟨(R u93 Z628 93),Z2375,Z3830,(R u93 Z628 93)⟩,⟨(R u22 Z1102 22),Z2753,Z4105,(R u22 Z1102 22)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z3181 u58 58) u64 64),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R (R u43 (R Z2195 u11 11) 43) u44 44),Z3632,(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z746 71),Z2444,Z3877,(R u71 Z746 71)⟩,⟨(R u56 (R u22 Z1198 22) 56),Z2806,Z4157,(R u56 (R u22 Z1198 22) 56)⟩,⟨(R Z1737 u33 33),(R Z3236 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩,⟨⟨Z444,(R u105 (R u101 Z2313 101) 105),Z3713,Z444⟩,⟨Z787,(R Z2567 u58 58),(R (R Z3960 u20 20) u84 84),Z787⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R u57 Z2919 57),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩,⟨Z1830,(R Z3316 u120 120),Z1830,Z1830⟩⟩,⟨⟨Z482,Z2348,Z3762,Z482⟩,⟨(R u22 Z881 22),(R u56 Z2653 56),(R (R Z3996 u20 20) u84 84),(R u22 Z881 22)⟩,⟨(R u93 Z1529 93),(R (R (R Z3076 u28 28) u44 44) u58 58),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u37 Z1911 37),Z3373,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3569,(R u1 Z45 1)⟩,⟨Z663,Z2382,Z3859,Z663⟩,⟨(R u7 Z1149 7),(R u56 (R u22 Z2766 22) 56),Z4113,(R u7 Z1149 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3200,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2263,Z3658,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z762,(R (R Z2460 u44 44) u64 64),Z3881,Z762⟩,⟨(R u57 Z1245 57),(R u56 Z2815 56),Z4165,(R u57 Z1245 57)⟩,⟨Z1755,Z3291,Z1755,Z1755⟩⟩,⟨⟨Z453,Z2332,Z3719,Z453⟩,⟨Z797,(R (R Z2592 u113 113) u122 122),Z3974,Z797⟩,⟨Z1500,(R u57 Z2925 57),Z1500,Z1500⟩,⟨Z1846,Z3321,Z1846,Z1846⟩⟩,⟨⟨Z486,Z2358,Z3776,Z486⟩,⟨Z899,Z2661,Z4025,Z899⟩,⟨(R u93 Z1536 93),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u101 Z1938 101),Z3385,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u105 Z2145 105),Z3613,(R u65 Z69 65)⟩,⟨Z701,(R u43 Z2389 43),Z3863,Z701⟩,⟨(R u71 Z1171 71),(R u22 Z2771 22),Z4139,(R u71 Z1171 71)⟩,⟨(R Z1656 u95 95),(R Z3208 u125 125),(R Z1656 u95 95),(R Z1656 u95 95)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2267,Z3666,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z772,(R u57 Z2490 57),(R (R Z3940 u20 20) u84 84),Z772⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2855 u103 103) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1765,Z3297,Z1765,Z1765⟩⟩,⟨⟨Z458,Z2339,Z3745,Z458⟩,⟨Z802,(R Z2618 u19 19),Z3979,Z802⟩,⟨(R u22 Z1514 22),(R u57 (R u43 Z3002 43) 57),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3331,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z546,Z2367,Z3784,Z546⟩,⟨(R u91 (R u83 Z961 83) 91),Z2681,Z4033,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1545,(R u57 Z3106 57),Z1545,Z1545⟩,⟨(R u56 Z2025 56),Z3434,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2033 u39 39),Z3527,(R u65 Z22 65)⟩,⟨(R u75 Z576 75),Z2372,Z3827,(R u75 Z576 75)⟩,⟨(R u22 Z1091 22),(R u101 Z2729 101),Z4076,(R u22 Z1091 22)⟩,⟨(R (R Z1579 u27 27) u29 29),Z3158,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩⟩,⟨⟨Z178,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3618,Z178⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2430 u103 103) u107 107),Z3874,(R u75 (R u71 Z736 71) 75)⟩,⟨(R u56 Z1191 56),(R (R Z2802 u86 86) u120 120),Z4152,(R u56 Z1191 56)⟩,⟨Z1729,(R Z3233 u64 64),Z1729,Z1729⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z2278 37),Z3708,(R u71 Z368 71)⟩,⟨Z778,(R Z2562 u58 58),Z3953,Z778⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R u56 Z2883 56) u64 64),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1818,Z3309,Z1818,Z1818⟩⟩,⟨⟨Z479,Z2345,Z3758,Z479⟩,⟨(R u83 (R u65 Z849 65) 83),Z2649,(R (R Z3992 u20 20) u84 84),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1519,(R (R (R Z3073 u44 44) u58 58) u64 64),Z1519,Z1519⟩,⟨(R u37 Z1907 37),Z3341,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2117,Z3564,(R u1 Z39 1)⟩,⟨(R u93 Z635 93),Z2377,Z3832,(R u93 Z635 93)⟩,⟨Z1129,(R u56 Z2754 56),Z4107,Z1129⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z3183 u58 58),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z2260,Z3635,Z247⟩,⟨(R u75 (R u71 Z749 71) 75),Z2450,Z3878,(R u75 (R u71 Z749 71) 75)⟩,⟨(R u56 Z1202 56),(R u56 Z2807 56),Z4159,(R u56 Z1202 56)⟩,⟨Z1750,(R (R (R Z3259 u95 95) u123 123) u125 125),Z1750,Z1750⟩⟩,⟨⟨Z447,(R u101 Z2317 101),Z3715,Z447⟩,⟨Z791,(R (R Z2588 u113 113) u122 122),Z3962,Z791⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R u57 Z2920 57),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩,⟨(R Z1839 u44 44),Z3317,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z483,Z2349,Z3763,Z483⟩,⟨(R u22 Z882 22),Z2655,(R (R Z3997 u20 20) u84 84),(R u22 Z882 22)⟩,⟨(R u93 Z1530 93),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u37 Z1913 37),Z3380,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3570,(R u65 Z64 65)⟩,⟨Z675,(R u43 Z2383 43),Z3860,Z675⟩,⟨(R u83 (R u71 Z1161 71) 83),(R u56 Z2767 56),Z4133,(R u83 (R u71 Z1161 71) 83)⟩,⟨(R (R Z1653 u92 92) u95 95),(R (R Z3205 u122 122) u125 125),(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z320 71),Z2264,Z3661,(R u71 Z320 71)⟩,⟨Z764,(R (R Z2461 u44 44) u64 64),Z3882,Z764⟩,⟨Z1288,Z2817,Z4166,Z1288⟩,⟨Z1758,Z3293,Z1758,Z1758⟩⟩,⟨⟨Z454,Z2333,Z3721,Z454⟩,⟨Z798,Z2594,Z3975,Z798⟩,⟨(R u22 Z1511 22),(R u57 Z2927 57),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z1860,Z3322,Z1860,Z1860⟩⟩,⟨⟨(R Z487 u73 73),Z2359,Z3778,(R Z487 u73 73)⟩,⟨Z910,(R u56 Z2664 56),Z4027,Z910⟩,⟨Z1538,(R (R (R Z3101 u92 92) u122 122) u123 123),Z1538,Z1538⟩,⟨(R u101 Z1939 101),Z3386,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u105 Z2147 105),Z3614,(R u65 Z71 65)⟩,⟨Z704,Z2392,Z3864,Z704⟩,⟨(R u83 (R u71 Z1174 71) 83),(R u22 Z2773 22),Z4147,(R u83 (R u71 Z1174 71) 83)⟩,⟨(R (R Z1657 u92 92) u95 95),(R (R Z3209 u122 122) u125 125),(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩⟩,⟨⟨Z334,Z2268,Z3670,Z334⟩,⟨Z773,(R u57 Z2493 57),Z3942,Z773⟩,⟨(R Z1313 u58 58),(R (R Z2856 u103 103) u120 120),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u43 Z1773 43),Z3300,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩,⟨⟨Z459,Z2341,Z3746,Z459⟩,⟨Z803,(R u83 Z2627 83),(R (R Z3981 u20 20) u84 84),Z803⟩,⟨(R u22 Z1515 22),(R u57 Z3010 57),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u101 Z1891 101),Z3333,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z2368,Z3789,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2687,Z4067,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R Z1552 u86 86),(R u57 Z3110 57),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u56 Z2028 56),Z3437,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z2055,Z3528,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R Z598 u92 92),Z2373,Z3828,(R Z598 u92 92)⟩,⟨(R u22 Z1098 22),(R u101 Z2736 101),Z4077,(R u22 Z1098 22)⟩,⟨Z1606,(R (R Z3179 u58 58) u64 64),Z1606,Z1606⟩⟩,⟨⟨Z182,(R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44),Z3619,Z182⟩,⟨(R u71 Z740 71),Z2435,Z3875,(R u71 Z740 71)⟩,⟨(R u22 Z1196 22),(R (R Z2803 u86 86) u120 120),Z4153,(R u22 Z1196 22)⟩,⟨(R Z1734 u33 33),(R Z3234 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨Z440,(R u101 Z2304 101),Z3710,Z440⟩,⟨Z779,(R Z2563 u58 58),Z3955,Z779⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u56 Z2884 56) u64 64),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z1824,(R Z3314 u120 120),Z1824,Z1824⟩⟩,⟨⟨Z480,Z2346,Z3759,Z480⟩,⟨Z864,Z2650,(R (R Z3993 u20 20) u84 84),Z864⟩,⟨(R u22 Z1520 22),(R (R (R Z3074 u28 28) u58 58) u64 64),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u37 Z1909 37),Z3351,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3566,(R u1 Z41 1)⟩,⟨(R (R Z647 u69 69) u73 73),Z2378,Z3854,(R (R Z647 u69 69) u73 73)⟩,⟨(R u7 Z1137 7),(R u56 Z2755 56),Z4108,(R u7 Z1137 7)⟩,⟨(R Z1630 u64 64),(R (R Z3184 u58 58) u64 64),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R Z269 u5 5),Z2261,Z3645,(R Z269 u5 5)⟩,⟨Z758,(R (R Z2456 u44 44) u64 64),Z3879,Z758⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R u56 Z2808 56),Z4160,(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z1752,(R (R (R Z3260 u95 95) u123 123) u125 125),Z1752,Z1752⟩⟩,⟨⟨Z450,(R u105 (R u101 Z2320 101) 105),Z3716,Z450⟩,⟨Z794,(R (R Z2589 u113 113) u122 122),Z3965,Z794⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R u57 Z2922 57),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R Z1840 u44 44),Z3318,(R Z1840 u44 44),(R Z1840 u44 44)⟩⟩,⟨⟨Z484,Z2351,Z3764,Z484⟩,⟨(R u22 Z883 22),(R u56 Z2658 56),(R (R Z3998 u20 20) u84 84),(R u22 Z883 22)⟩,⟨(R u93 Z1532 93),Z3095,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u101 Z1934 101),Z3382,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2142 u41 41) u58 58),Z3609,(R u65 Z65 65)⟩,⟨Z678,Z2385,Z3861,Z678⟩,⟨(R u71 Z1165 71),(R u56 (R u22 Z2768 22) 56),Z4137,(R u71 Z1165 71)⟩,⟨(R (R Z1654 u92 92) u95 95),(R (R Z3206 u122 122) u125 125),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z321 71),Z2265,Z3663,(R u71 Z321 71)⟩,⟨Z770,Z2462,Z3883,Z770⟩,⟨(R (R Z1310 u28 28) u58 58),Z2843,Z4167,(R (R Z1310 u28 28) u58 58)⟩,⟨(R Z1760 u97 97),Z3294,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z455,Z2335,Z3722,Z455⟩,⟨Z800,Z2615,Z3977,Z800⟩,⟨Z1512,(R u57 Z3000 57),Z1512,Z1512⟩,⟨Z1865,Z3324,Z1865,Z1865⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z2361,Z3780,(R u91 (R u75 Z525 75) 91)⟩,⟨(R (R Z913 u84 84) u86 86),Z2675,Z4031,(R (R Z913 u84 84) u86 86)⟩,⟨Z1539,(R (R (R Z3102 u92 92) u122 122) u123 123),Z1539,Z1539⟩,⟨Z1957,Z3432,Z1957,Z1957⟩⟩⟩,⟨⟨⟨Z156,(R u105 Z2152 105),Z3615,Z156⟩,⟨(R u7 Z713 7),(R Z2406 u39 39),Z3866,(R u7 Z713 7)⟩,⟨Z1182,Z2784,Z4148,Z1182⟩,⟨Z1712,Z3211,Z1712,Z1712⟩⟩,⟨⟨(R u7 Z343 7),Z2269,Z3689,(R u7 Z343 7)⟩,⟨Z774,(R u57 Z2497 57),Z3945,Z774⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z2862 56),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z3302,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z460,Z2342,Z3750,Z460⟩,⟨(R u1 Z817 1),(R (R Z2641 u113 113) u123 123),(R (R Z3984 u20 20) u84 84),(R u1 Z817 1)⟩,⟨Z1516,(R u57 (R u43 Z3011 43) 57),Z1516,Z1516⟩,⟨(R u101 Z1892 101),Z3335,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z2369,Z3791,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u93 Z1067 93),(R (R Z2696 u84 84) u120 120),Z4070,(R u93 Z1067 93)⟩,⟨Z1562,(R u57 Z3111 57),Z1562,Z1562⟩,⟨Z2029,Z3439,Z2029,Z2029⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 (R u105 Z2096 105) 121),Z3534,Z35⟩,⟨Z599,Z2374,Z3829,Z599⟩,⟨(R u22 Z1100 22),(R u101 Z2742 101),Z4078,(R u22 Z1100 22)⟩,⟨Z1609,(R (R Z3180 u58 58) u64 64),Z1609,Z1609⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44),Z3620,(R (R Z188 u67 67) u84 84)⟩,⟨(R u75 (R u71 Z742 71) 75),Z2437,Z3876,(R u75 (R u71 Z742 71) 75)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R (R Z2805 u86 86) u120 120),Z4156,(R u56 (R u22 Z1197 22) 56)⟩,⟨(R Z1735 u33 33),(R Z3235 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z443,(R u101 Z2311 101),Z3712,Z443⟩,⟨Z780,(R Z2566 u58 58),Z3958,Z780⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R u56 Z2885 56) u64 64),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1825,(R Z3315 u120 120),Z1825,Z1825⟩⟩,⟨⟨Z481,Z2347,Z3760,Z481⟩,⟨(R u22 Z869 22),(R u56 Z2652 56),(R (R Z3994 u20 20) u84 84),(R u22 Z869 22)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u37 Z1910 37),Z3372,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2139 u41 41) u44 44),Z3568,(R u1 Z43 1)⟩,⟨Z652,Z2381,Z3858,Z652⟩,⟨(R u7 Z1143 7),(R u56 Z2764 56),Z4112,(R u7 Z1143 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3199,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z2262,Z3654,(R u7 Z305 7)⟩,⟨Z761,(R (R Z2458 u44 44) u64 64),Z3880,Z761⟩,⟨(R u57 Z1244 57),(R u56 Z2811 56),Z4161,(R u57 Z1244 57)⟩,⟨Z1754,(R (R (R Z3263 u95 95) u123 123) u125 125),Z1754,Z1754⟩⟩,⟨⟨Z452,Z2329,Z3718,Z452⟩,⟨Z796,(R (R Z2591 u113 113) u122 122),Z3973,Z796⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R u57 Z2923 57),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩,⟨(R Z1843 u44 44),Z3319,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z485,Z2353,Z3775,Z485⟩,⟨Z884,(R u56 Z2659 56),Z4019,Z884⟩,⟨(R u93 Z1533 93),(R (R Z3099 u122 122) u123 123),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u101 Z1937 101),Z3384,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u105 Z2144 105),Z3610,(R u65 Z68 65)⟩,⟨Z684,(R u43 Z2388 43),Z3862,Z684⟩,⟨(R u83 (R u71 Z1167 71) 83),(R u56 (R u22 Z2769 22) 56),Z4138,(R u83 (R u71 Z1167 71) 83)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z3207 u122 122) u125 125),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z330 71),Z2266,Z3665,(R u71 Z330 71)⟩,⟨Z771,Z2487,Z3886,Z771⟩,⟨(R (R Z1311 u28 28) u58 58),Z2850,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R Z1761 u97 97),Z3296,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z456,Z2336,Z3742,Z456⟩,⟨Z801,(R Z2616 u19 19),Z3978,Z801⟩,⟨Z1513,(R u57 Z3001 57),Z1513,Z1513⟩,⟨Z1868,Z3327,Z1868,Z1868⟩⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z2365,Z3782,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨(R u91 (R u83 Z958 83) 91),Z2676,Z4032,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1542,(R (R Z3103 u92 92) u123 123),Z1542,Z1542⟩,⟨Z2011,Z3433,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z159,(R Z2169 u122 122),Z3616,Z159⟩,⟨(R u7 Z714 7),Z2411,Z3868,(R u7 Z714 7)⟩,⟨(R u22 Z1184 22),Z2796,Z4150,(R u22 Z1184 22)⟩,⟨Z1724,Z3231,Z1724,Z1724⟩⟩,⟨⟨(R u71 Z366 71),(R Z2270 u107 107),Z3690,(R u71 Z366 71)⟩,⟨Z775,(R u57 Z2499 57),Z3948,Z775⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R u56 Z2880 56) u64 64),(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3303,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨Z477,Z2343,Z3752,Z477⟩,⟨(R u83 (R u65 Z840 65) 83),Z2647,(R (R Z3987 u20 20) u84 84),(R u83 (R u65 Z840 65) 83)⟩,⟨(R u22 Z1517 22),(R u57 (R u43 Z3013 43) 57),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u101 Z1901 101),Z3337,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z2370,Z3823,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R (R Z1072 u69 69) u86 86),(R (R Z2698 u84 84) u120 120),Z4072,(R (R Z1072 u69 69) u86 86)⟩,⟨Z1563,(R u57 Z3116 57),Z1563,Z1563⟩,⟨(R u56 Z2030 56),Z3458,(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

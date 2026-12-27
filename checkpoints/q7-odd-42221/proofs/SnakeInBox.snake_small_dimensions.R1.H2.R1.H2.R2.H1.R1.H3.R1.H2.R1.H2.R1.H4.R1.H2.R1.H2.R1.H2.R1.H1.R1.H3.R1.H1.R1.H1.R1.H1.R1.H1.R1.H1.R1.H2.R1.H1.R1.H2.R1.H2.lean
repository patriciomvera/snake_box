import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125476) (lf 6913040483) (lf 3490135)) (node (lf 5436219409) (lf 55531042021381) (lf 16980484301) (lf 704519)) (node (lf 4228128799) (lf 663631) (lf 140754468700348) (lf 116561118134336)) (node (lf 55528894275589) (lf 68725987057749) (lf 3522845) (lf 55528894275589))) (node (node (lf 11074084997) (lf 4362575925) (lf 1062977070777794724) (lf 3539297)) (node (lf 29139004497941) (lf 56630687899719) (lf 140203773452463) (lf 123155503644696)) (node (lf 35736342732825) (lf 15101206729) (lf 17249067261) (lf 13422420040)) (node (lf 1333122667527872520) (lf 121510733455517) (lf 3457325) (lf 1333122667527872520))) (node (node (lf 79791760533807327459983364) (lf 106115557138589) (lf 57731139051561) (lf 3482023)) (node (lf 99516339626117) (lf 8560262142083443769540) (lf 1007735) (lf 126454307012636)) (node (lf 123708011454623) (lf 14832803989) (lf 3285391) (lf 15302516836)) (node (lf 11068316686594471133196) (lf 1826911) (lf 3522881) (lf 11068316686594471133196))) (node (node (lf 253959) (lf 141300197728433) (lf 16040943787) (lf 3473789)) (node (lf 972865490711117960) (lf 6241787981) (lf 25233899624) (lf 105565196386356)) (node (lf 1400995) (lf 6376104027) (lf 3162383) (lf 16912449622)) (node (lf 1450033) (lf 53332690051105) (lf 3293515) (lf 1450033)))) (node (node (node (lf 1335429) (lf 1387141674136010772) (lf 1876069) (lf 3195229)) (node (lf 11879587985) (lf 117111747322053) (lf 69826438324327) (lf 16912449543)) (node (lf 6375858207) (lf 1712335) (lf 69827243663455) (lf 126456722931776)) (node (lf 125355399856260) (lf 68725987057693) (lf 3359011) (lf 125355399856260))) (node (node (lf 11074183301) (lf 8389140541) (lf 13208400238713586335814) (lf 3506533)) (node (lf 46732801155093) (lf 15436726471) (lf 16040730801) (lf 139648178307096)) (node (lf 35736342700049) (lf 8265082710607389065360) (lf 17249067201) (lf 123158724870216)) (node (lf 1342130966160039970) (lf 123709890928797) (lf 3424565) (lf 1342130966160039970))) (node (node (lf 110511187435657) (lf 1135012671898681500) (lf 128108608659657) (lf 3408249)) (node (lf 954848893111279748) (lf 8560262142083443753096) (lf 1007667) (lf 12885426216)) (node (lf 106113677893777) (lf 188024407965783) (lf 3449251) (lf 16913129596)) (node (lf 11068532865973654683660) (lf 53332690001951) (lf 3227973) (lf 11068532865973654683660))) (node (node (lf 1433745) (lf 140750441906336) (lf 7315742821) (lf 3383707)) (node (lf 119857371906203) (lf 5167947789) (lf 8389615707) (lf 13893009460)) (node (lf 55528088969251) (lf 14832853147) (lf 3293455) (lf 138553498501216)) (node (lf 4362477609) (lf 1585320401457250336) (lf 3211601) (lf 4362477609)))) (node (node (node (lf 1409359877) (lf 12148048020) (lf 13134550210374361710628) (lf 3211615)) (node (lf 1220629) (lf 117111478853765) (lf 13503584176538181550126) (lf 98966247473176)) (node (lf 14966579355) (lf 1712209) (lf 14093884496544902398014) (lf 1695811)) (node (lf 1892527) (lf 68725718491165) (lf 3457321) (lf 1892527))) (node (node (lf 1122313) (lf 68723570810909) (lf 1908841) (lf 3309929)) (node (lf 46732801122309) (lf 44535120437257) (lf 17248886961) (lf 10469531676)) (node (lf 87045020344130017658339344) (lf 51132995510293) (lf 141304224555201) (lf 139651399532616)) (node (lf 128654538793122) (lf 139103053717709) (lf 3211583) (lf 128654538793122))) (node (node (lf 9887797112474236461060) (lf 1581121) (lf 1925227) (lf 3506553)) (node (lf 1253401) (lf 1695949) (lf 974951) (lf 1695784)) (node (lf 123705863905425) (lf 123709622493337) (lf 3383707) (lf 123159530176596)) (node (lf 4228243499) (lf 105784551419033653416149022) (lf 3342663) (lf 4228243499))) (node (node (lf 1187857) (lf 581699) (lf 7315693645) (lf 10469212167)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 1711436586065690716) (lf 125356405981236)) (node (lf 2751766533) (lf 1810525) (lf 3227925) (lf 139653278580836)) (node (lf 12953460911) (lf 123710025212065) (lf 3391829) (lf 12953460911)))) (node (node (node (lf 4630618117) (lf 12617859226) (lf 129757943210180) (lf 3408225)) (node (lf 29139004465171) (lf 954875284611965060) (lf 16040911023) (lf 10201194520)) (node (lf 35736342749213) (lf 12396644407632502292496) (lf 17181958382) (lf 15301640259)) (node (lf 57727649128457) (lf 123709890978005) (lf 3309867) (lf 57727649128457))) (node (node (lf 40133852274697) (lf 16980123837) (lf 7047274569) (lf 3244399)) (node (lf 117108525703317) (lf 12101532526851584983048) (lf 1071986469257216176) (lf 116558702215196)) (node (lf 106113677910173) (lf 186922681532436) (lf 3187075) (lf 1695830)) (node (lf 7315267621) (lf 9298167940976811344028) (lf 3350935) (lf 7315267621))) (node (node (lf 112159850864772) (lf 1441187619047702560) (lf 7449960491) (lf 3375485)) (node (lf 153933775577096) (lf 1925327) (lf 7986798679) (lf 15301640232)) (node (lf 1335331) (lf 123159866671256) (lf 3178765) (lf 139652204838996)) (node (lf 16040468655) (lf 140202833862815) (lf 3162443) (lf 16040468655))) (node (node (lf 3288473609) (lf 55531042054213) (lf 16980484331) (lf 548871)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 1711436585126035516) (lf 12885450816)) (node (lf 55528088969221) (lf 68725718605909) (lf 3490073) (lf 55528088969221)) (node (lf 3557187603) (lf 9445746397716005191840) (lf 3539285) (lf 3557187603))))) (node (node (node (node (lf 286725) (lf 1387141674136125460) (lf 7181475939) (lf 3539287)) (node (lf 10805715085) (lf 97926090784102505085681668) (lf 139104127590605) (lf 15033171975)) (node (lf 6375612447) (lf 647239) (lf 1153060608667254972) (lf 12885606464)) (node (lf 125906229436579) (lf 53332555767837) (lf 3178785) (lf 125906229436579))) (node (node (lf 13221568645) (lf 35738221977629) (lf 1892455) (lf 3391845)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 125354526933016)) (node (lf 53328528777241) (lf 123709085524113) (lf 141304359002337) (lf 13893173320)) (node (lf 10920940892388331913224) (lf 139103053766813) (lf 3522861) (lf 10920940892388331913224))) (node (node (lf 79791760605864921497911300) (lf 139101174472885) (lf 7047028777) (lf 3359091)) (node (lf 117108525670533) (lf 7969930299079227113608) (lf 974947) (lf 138548935098396)) (node (lf 88521223381137) (lf 14295802005) (lf 3326211) (lf 15435874383)) (node (lf 11068532865974057386020) (lf 53332690034775) (lf 3547567) (lf 11068532865974057386020))) (node (node (lf 385031) (lf 141300197630113) (lf 130857723322538) (lf 3506557)) (node (lf 1270064574955216914) (lf 7315529805) (lf 3080296) (lf 12080144436)) (node (lf 1351717) (lf 12765696389844770185242) (lf 3211535) (lf 17046683734)) (node (lf 3288719401) (lf 1585320401457348688) (lf 3342667) (lf 3288719401)))) (node (node (node (lf 1327236) (lf 103366241058964) (lf 59930162274341) (lf 3244381)) (node (lf 14027202705) (lf 125907840344261) (lf 69826438291503) (lf 17046683655)) (node (lf 1319071) (lf 1695943) (lf 69826438225983) (lf 138551351017536)) (node (lf 1433763) (lf 68725718556749) (lf 3424547) (lf 1433763))) (node (node (lf 13221798021) (lf 68723839311901) (lf 13208400242012188368966) (lf 3539301)) (node (lf 29139004465157) (lf 1646665) (lf 17248919785) (lf 10469310492)) (node (lf 53328528744465) (lf 1794261) (lf 141304358772929) (lf 125357748158536)) (node (lf 11745452195) (lf 139103322218701) (lf 3473717) (lf 11745452195))) (node (node (lf 83572548509828) (lf 69823350956079) (lf 15638257865) (lf 3424633)) (node (lf 954862087519248516) (lf 630851) (lf 811059) (lf 548904)) (node (lf 123705863938193) (lf 188024407908422) (lf 3482023) (lf 17046683727)) (node (lf 11068532865974057336844) (lf 69825498701855) (lf 3342661) (lf 11068532865974057336844))) (node (node (lf 1695889) (lf 1153027620096835744) (lf 8389501035) (lf 3441023)) (node (lf 1286173) (lf 7315628109) (lf 8523833451) (lf 116560312827956)) (node (lf 3557072931) (lf 1827035) (lf 3326223) (lf 139653010145376)) (node (lf 3288670225) (lf 1585320401323032608) (lf 3244369) (lf 3288670225)))) (node (node (node (lf 2483101701) (lf 103366241058964) (lf 13134568224772871192612) (lf 3318163)) (node (lf 15944596496403) (lf 125907571875973) (lf 16040943847) (lf 105563317338136)) (node (lf 1826975) (lf 53331750395977) (lf 14093884496544365527102) (lf 14227767363)) (node (lf 15436464290) (lf 105180088500219139439820828) (lf 3522857) (lf 15436464290))) (node (node (lf 22541666164741) (lf 8389107741) (lf 7047274597) (lf 3359083)) (node (lf 83418980732527781374738436) (lf 57729259970569) (lf 15638077617) (lf 109961632350236)) (node (lf 87046200935750735069642768) (lf 186923151433796) (lf 17248821441) (lf 14227767375)) (node (lf 7315267627) (lf 121510330736797) (lf 3244351) (lf 7315267627))) (node (node (lf 86321394720901) (lf 35738356260897) (lf 7449976939) (lf 3539321)) (node (lf 18143619751945) (lf 1794253) (lf 974935) (lf 14227767336)) (node (lf 123708011454617) (lf 119311307448473) (lf 3178761) (lf 125358553464916)) (node (lf 7449600047) (lf 105785658228184424664121374) (lf 3408201) (lf 7449600047))) (node (node (lf 1140957193) (lf 811075) (lf 8389501005) (lf 327687)) (node (lf 121508719730837) (lf 14832771277) (lf 1711436586065690684) (lf 126455917625396)) (node (lf 6778331173) (lf 53332555817045) (lf 3375385) (lf 138553901154406)) (node (lf 12953460881) (lf 123709622460577) (lf 3424597) (lf 12953460881)))) (node (node (node (lf 2483200005) (lf 12617859226) (lf 129757943210148) (lf 3440993)) (node (lf 46731190509587) (lf 1026932878649892996) (lf 17114718383) (lf 13892780056)) (node (lf 35736342749209) (lf 123709085556937) (lf 17181958366) (lf 15435874371)) (node (lf 1333091880732491784) (lf 139103322218715) (lf 3326251) (lf 1333091880732491784))) (node (node (lf 40134926016521) (lf 12685058205) (lf 7047274537) (lf 3285391)) (node (lf 99516071190661) (lf 12101532530700077023240) (lf 1153052362329948336) (lf 10469687324)) (node (lf 123705863954589) (lf 1531274456545656852) (lf 3195139) (lf 15033172047)) (node (lf 7315365937) (lf 9298167940976811278492) (lf 3408193) (lf 7315365937))) (node (node (lf 139271) (lf 1441187619047604256) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 1261025489527668744) (lf 1925339) (lf 25233899624) (lf 15435874344)) (node (lf 10699552943005631807523) (lf 119311240331416) (lf 3195149) (lf 15033172054)) (node (lf 1433771) (lf 1008928926708908190) (lf 3195211) (lf 1433771))) (node (node (lf 5435957257) (lf 46734143692805) (lf 139104127639781) (lf 13422362631)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 141304224522429) (lf 109964048269376)) (node (lf 3557072901) (lf 51133398294557) (lf 3522841) (lf 3557072901)) (node (lf 1482805) (lf 9445746397716005126304) (lf 3359063) (lf 1482805))))) (node (node (node (node (lf 548899) (lf 1387137825643986964) (lf 6778806307) (lf 3490139)) (node (lf 11879456909) (lf 97926681079912863791333380) (lf 1135037413930598604) (lf 15301640199)) (node (lf 4228112411) (lf 778319) (lf 139104060407996) (lf 123158187999296)) (node (lf 125906229436549) (lf 68725987057741) (lf 3211553) (lf 125906229436549))) (node (node (lf 11074117765) (lf 68723839311925) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 29138736029701) (lf 98531217821735768159698950) (lf 17248936173) (lf 126454038577176)) (node (lf 35736342732817) (lf 14027399313) (lf 141304359002305) (lf 116561655005256)) (node (lf 1400875) (lf 123709890928845) (lf 3375413) (lf 1400875))) (node (node (lf 84122371432581) (lf 139101174472861) (lf 13282128667113555558440) (lf 3252619)) (node (lf 117110136348821) (lf 8560226109437932765320) (lf 974899) (lf 139648446742556)) (node (lf 106113677893785) (lf 990910679573102740) (lf 3350935) (lf 15436734566)) (node (lf 11068532859376584917004) (lf 69825498701915) (lf 3178821) (lf 11068532859376584917004))) (node (node (lf 9961593105864873607174) (lf 106115489988768) (lf 1941613) (lf 3539325)) (node (lf 10671595675) (lf 6241755205) (lf 8523849851) (lf 109963242962996)) (node (lf 2751766563) (lf 14967087323) (lf 3244303) (lf 125359358771296)) (node (lf 4362477615) (lf 12986944728738600452128) (lf 3457357) (lf 4362477615)))) (node (node (node (lf 1089541) (lf 12617949348) (lf 13134568226422340206660) (lf 3277149)) (node (lf 7674638256168252833928) (lf 112713432342661) (lf 13503516619794991923246) (lf 85772107743256)) (node (lf 14966595743) (lf 1827023) (lf 14093884496544902529118) (lf 139650862661696)) (node (lf 15503581347) (lf 51132995575837) (lf 3408169) (lf 15503581347))) (node (node (lf 73735) (lf 4094074909) (lf 16040911047) (lf 3359079)) (node (lf 46731190509573) (lf 44535120453701) (lf 17248919761) (lf 98966515908636)) (node (lf 53330676293657) (lf 1786068) (lf 17249050849) (lf 126457259802696)) (node (lf 15772016811) (lf 123709890863261) (lf 3506485) (lf 15772016811))) (node (node (lf 1155085) (lf 69823350956063) (lf 15638241481) (lf 3449251)) (node (lf 1302681) (lf 876635) (lf 1666398940256026674) (lf 13422362664)) (node (lf 123708011454621) (lf 1540295950055694406) (lf 3514795) (lf 17047347326)) (node (lf 4228259887) (lf 69825364451415) (lf 3211591) (lf 4228259887))) (node (node (lf 1695919) (lf 140750441808032) (lf 68726792429645) (lf 3539327)) (node (lf 51129505521685) (lf 7315496973) (lf 8523833435) (lf 12080300084)) (node (lf 55528894275619) (lf 14967070875) (lf 3391763) (lf 126459138850916)) (node (lf 4362477585) (lf 123710025212121) (lf 3342673) (lf 4362477585)))) (node (node (node (lf 4630585349) (lf 1540266) (lf 13134568226422339960868) (lf 3342687)) (node (lf 29138736029715) (lf 125908377247941) (lf 17114718443) (lf 10201096216)) (node (lf 1318945) (lf 53331750363153) (lf 14093884494345342271550) (lf 704579)) (node (lf 26940786647049) (lf 105181121531399715726917660) (lf 3195179) (lf 26940786647049))) (node (node (lf 40134925950981) (lf 12953559221) (lf 57731273498697) (lf 3195245)) (node (lf 86321931657349) (lf 12101532530700077023300) (lf 1153052362330144976) (lf 10469629980)) (node (lf 87046201075363972919820304) (lf 1531274456545656852) (lf 1157564759124213952) (lf 14228774996)) (node (lf 4094042149) (lf 139103053717661) (lf 3277119) (lf 4094042149))) (node (node (lf 112710479126669) (lf 35738356162593) (lf 7315742819) (lf 3187075)) (node (lf 153933775577108) (lf 1925325) (lf 8523800679) (lf 704552)) (node (lf 123708011454609) (lf 123709622395033) (lf 3211529) (lf 126458065109076)) (node (lf 11879702699) (lf 140202833862875) (lf 3457353) (lf 11879702699))) (node (node (lf 2214731789) (lf 1613893) (lf 13429788191944845590604) (lf 12080021511)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 1711436586065559612) (lf 138550545711156)) (node (lf 29139809902597) (lf 68725987057755) (lf 3408153) (lf 139653412798566)) (node (lf 105564995960976) (lf 9445746397716005191888) (lf 3473749) (lf 105564995960976)))) (node (node (node (lf 4630683653) (lf 1392794) (lf 127558718357668) (lf 3490145)) (node (lf 46732801122323) (lf 1026937276964839556) (lf 140203773485287) (lf 116558433779736)) (node (lf 53330676293663) (lf 14027432137) (lf 140754603065566) (lf 16912449603)) (node (lf 1333122667527872548) (lf 123709890977949) (lf 3391789) (lf 1333122667527872548))) (node (node (lf 40134926082057) (lf 16980091061) (lf 7047258185) (lf 3309935)) (node (lf 117108257235077) (lf 12101532530700077006856) (lf 1153052362061512880) (lf 123155772080156)) (node (lf 106113677910169) (lf 14832836821) (lf 3227907) (lf 15034081376)) (node (lf 7315267597) (lf 9298154428528259072156) (lf 3440961) (lf 7315267597))) (node (node (lf 253969) (lf 1441187618913386528) (lf 16040960235) (lf 3416479)) (node (lf 10805780629) (lf 128657491869900) (lf 25233899624) (lf 16912449576)) (node (lf 1351843) (lf 123159866572952) (lf 3244301) (lf 15301640278)) (node (lf 16040452267) (lf 1144036915530023070) (lf 3244363) (lf 16040452267))) (node (node (lf 3288604689) (lf 55530236715013) (lf 16980484325) (lf 1695751)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 140754468831452) (lf 12885549120)) (node (lf 6778429477) (lf 68725718605853) (lf 3277083) (lf 6778429477)) (node (lf 33538661834773) (lf 9445746397715736690848) (lf 3408215) (lf 33538661834773))))) (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 7181492323) (lf 3178845)) (node (lf 11879456905) (lf 97926681115943859833552900) (lf 1957999) (lf 15435874311)) (node (lf 6375596059) (lf 909391) (lf 2089087) (lf 125357211287616)) (node (lf 98967120789636) (lf 53332555702301) (lf 3326241) (lf 98967120789636))) (node (node (lf 13221601413) (lf 4362575901) (lf 13208400242012188368994) (lf 3457381)) (node (lf 46730922074117) (lf 13826064583) (lf 17248936169) (lf 138548666662936)) (node (lf 53330676293661) (lf 15101206673) (lf 17249067233) (lf 13422477384)) (node (lf 7181000739) (lf 139103322218709) (lf 3391797) (lf 7181000739))) (node (node (lf 110511187370117) (lf 139100905971869) (lf 15638257893) (lf 3375481)) (node (lf 117110136283269) (lf 8560262142083443769480) (lf 1007715) (lf 12080021544)) (node (lf 123705863938201) (lf 1540295950055694406) (lf 3416479) (lf 16912449615)) (node (lf 11068532865974057385996) (lf 69825498701911) (lf 3195205) (lf 11068532865974057385996))) (node (node (lf 1302673) (lf 140750441906352) (lf 68726792478821) (lf 3359103)) (node (lf 14698127515) (lf 7315497029) (lf 8389615723) (lf 12080242740)) (node (lf 29139809902627) (lf 1810651) (lf 3260687) (lf 126458870415456)) (node (lf 35737416622121) (lf 1585320401457348640) (lf 3178833) (lf 35737416622121)))) (node (node (node (lf 872488965) (lf 12617949332) (lf 13134568226422340206628) (lf 3342685)) (node (lf 1234013787435204627) (lf 125908377215173) (lf 13503584176538449985582) (lf 10200875032)) (node (lf 1302683) (lf 1958095) (lf 14093884496544902529086) (lf 13422362691)) (node (lf 1892515) (lf 68725718556701) (lf 3424553) (lf 1892515))) (node (node (lf 581639) (lf 8389107765) (lf 130857454854342) (lf 3506535)) (node (lf 46732801187861) (lf 40136939708425) (lf 17248886993) (lf 105563585773596)) (node (lf 53330676293649) (lf 1744981) (lf 17249050817) (lf 138551887888456)) (node (lf 15771984035) (lf 139103322218653) (lf 3522869) (lf 15771984035))) (node (node (lf 5167620109) (lf 1432213954964602910) (lf 128108541542600) (lf 3473785)) (node (lf 1294488) (lf 12175328519692063703106) (lf 1040503) (lf 647208)) (node (lf 106113677861009) (lf 123709622493385) (lf 3547567) (lf 14227783764)) (node (lf 7449485359) (lf 69825364418591) (lf 3227975) (lf 7449485359))) (node (node (lf 113261375897744) (lf 565315) (lf 8389501029) (lf 10200743943)) (node (lf 85837127663781805736280076) (lf 100344827939109294114897932) (lf 2072701) (lf 123157382692916)) (node (lf 3557105701) (lf 1794203) (lf 3178773) (lf 138553766936676)) (node (lf 35737416572945) (lf 123710025212113) (lf 3375445) (lf 35737416572945)))) (node (node (node (lf 1409392645) (lf 1540250) (lf 130307766132901) (lf 3375457)) (node (lf 46730922074131) (lf 125908377182341) (lf 17114718439) (lf 109961363914776)) (node (lf 18144022470681) (lf 12396576851988690042896) (lf 140754603065566) (lf 15033172035)) (node (lf 57727112224777) (lf 105181121517887267174711324) (lf 3244331) (lf 57727112224777))) (node (node (lf 22541666230281) (lf 12953559197) (lf 57731273498665) (lf 3211631)) (node (lf 99516339658901) (lf 12101424440460528091144) (lf 1153052362330144944) (lf 13892812828)) (node (lf 88521357631641) (lf 186923151433748) (lf 3162371) (lf 704591)) (node (lf 3288637453) (lf 139103053652125) (lf 3309887) (lf 3288637453))) (node (node (lf 112710479093893) (lf 1441187619047702576) (lf 7315742763) (lf 3219847)) (node (lf 153933305774088) (lf 1794255) (lf 8523800663) (lf 15033172008)) (node (lf 8265006124671624773776) (lf 123159866671304) (lf 3227913) (lf 138552693194836)) (node (lf 1450159) (lf 123710025195679) (lf 3490121) (lf 1450159))) (node (node (lf 2214731785) (lf 55530505183301) (lf 15906726117) (lf 12885426183)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 14020088513050138345532) (lf 139650057355316)) (node (lf 55528894308389) (lf 53332555816989) (lf 3424537) (lf 139654889193596)) (node (lf 3557187619) (lf 8302034753247350751392) (lf 3490133) (lf 3557187619)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 129757741613220) (lf 3514795)) (node (lf 15944596496389) (lf 1630279) (lf 140203773485231) (lf 10201251864)) (node (lf 18143888220177) (lf 15101206733) (lf 17114710238) (lf 17046683715)) (node (lf 1333122667058069512) (lf 139103053766869) (lf 3440941) (lf 1333122667058069512))) (node (node (lf 79790579942186610048679940) (lf 16980091037) (lf 7047258153) (lf 3342703)) (node (lf 117110136316053) (lf 114912455614661) (lf 1153051262549885104) (lf 125354795368476)) (node (lf 123705863954585) (lf 14564368581) (lf 3252619) (lf 15301640271)) (node (lf 7315365925) (lf 9298167940976408625308) (lf 3506497) (lf 7315365925))) (node (node (lf 385041) (lf 106115557105825) (lf 15906726059) (lf 3441021)) (node (lf 14563877013) (lf 5436448837) (lf 3080310) (lf 17046683688)) (node (lf 11476967587) (lf 1794139) (lf 3326221) (lf 15435874390)) (node (lf 1958063) (lf 1843297) (lf 3260747) (lf 1958063))) (node (node (lf 5436088337) (lf 55531042086981) (lf 15906676941) (lf 14227767303)) (node (lf 8117414157133615890572) (lf 1695823) (lf 140754468831420) (lf 13893107776)) (node (lf 6778298373) (lf 53332555767885) (lf 3391773) (lf 6778298373)) (node (lf 29140480991253) (lf 9445746396616225063072) (lf 3424599) (lf 29140480991253))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de61bb83c307cd 0x169a3bdc15f0015 0x1dfe324877d8cba 0x196c3c0c65d0c91) (w 0x13cc3c2c4dd0f07 0x1e262a485a88f0f 0x13fa3c5c2db0779 0xe9c27e478d8486)) (q (w 0x14f432285dc8f1f 0x9fc3c8c007059e 0x1e5632e85f08f27 0x1e5e396843b0d99) (w 0x189a3ccc54f0b81 0x1e762d5879b8c82 0x14fc29e479f881e 0x195c2b1453d800e))) (q (q (w 0x14fe00380650a76 0x192c3d0c64d0b79 0x13843d2c2590f47 0x18b6334862c8f4f) (w 0x16ec3d4c65d0cb5 0x4b412c84f50f57 0x15362a685f68f5b 0xce23d7c7890cbd)) (q (w 0x153c32947b184ea 0x1ed60be82008f67 0xf9a3dbc16f0401 0x15142b547b98712) (w 0x15ae2e8854580ca 0x84a2e8c23b0425 0x190c26647bb818a 0x190e0a8806e899b)))) (q (q (q (w 0x16b23dec38f09e9 0x19742ba47bf8a9a 0x153c2d747c18b4e 0x1f1623284fe8f87) (w 0x1f1e335864d0bfd 0x2a3e4c3b50a09 0xf9a3e5c183030a 0x17ec1a447cd878e)) (q (w 0x18b432345518aa2 0x192a3e8c4270f9f 0xa400547d38c9a 0x15242ff83488fab) (w 0x43c10b45ff8cd6 0x344335c0cf047a 0x199e33486668faf 0x2fc3ecc23d041d))) (q (q (w 0x1f763e5820c8fb7 0x2fc3efc7cb0421 0xe0c09383e68fc3 0x1f96121820e8fc7) (w 0x8f410647e7817e 0x107a3f5c7cb0fd3 0x197430c47ed8686 0x18723f7c3e70cb6)) (q (w 0x1eac12e461d8c3e 0x1fce1da85008fe3 0xb3c2b186570bb5 0x5743ea47f580ca) (w 0x8343fbc20f0fab 0x1fee08880e88ff3 0x1bc23fec7cb0425 0x54c3b247ff889a))))) (q (q (q (q (w 0x148c38248018e0e 0x189632686249007 0x1922402c43309b9 0x195c2ca48078f2a) (w 0x20263be85ba8b2b 0x167e2d4864d0b3d 0x13722cec65d0b39 0x186a2e0c5c10f66)) (q (w 0x8323d9c3eb0a92 0x1974311480b8486 0x203e147841c901b 0x1682311c7810c45) (w 0x153c2c045a18c82 0x204630f86628b03 0x17d631386410be9 0x204e20084330821))) (q (q (w 0x198240ac7c30409 0x170412e48178c82 0x206623784f28b83 0x1e8c12e481b89ca) (w 0x207632484da8f47 0x137440fc54b0c9d 0x125c28c48218c4e 0xbdc17a84fc9047)) (q (w 0x974404820885ef 0x15fe32e857e904b 0x1372413c4d30da9 0x89435348298efe) (w 0x20b63df83389057 0x204a417c52504d1 0xd541ff48319042 0xebc0a388338642)))) (q (q (q (w 0x72c22b81a8906b 0x8fc28044578382 0x20e61e38510906f 0x137a41dc47d0e0d) (w 0x17c419c483d8f46 0x16ec420c547107f 0x176c167484384ba 0x211e1478418908b)) (q (w 0x13d2424c0e5042d 0x1224286484b8992 0x17ce32685f2909b 0x51c382484f8cbe) (w 0x14b43a84851828a 0x215622184e290a7 0x1e76208879d0401 0x215e26284c90a21))) (q (q (w 0x144e28a84c10a25 0xad228ac0a90671 0x197a42cc2b900f6 0x1394279485b8c9a) (w 0x85c1b6851e90bb 0x2186200840e90bf 0xb3a431c4d30d75 0x171229cc5390bb2)) (q (w 0x176614285d90caa 0x22604481d900dd 0xb72432c4cf09b9 0x7c403748678902) (w 0x8e4280486983e6 0x21b621d86aa90d7 0x1ba437c4770831 0x124c2174871819a)))))) (q (q (q (q (q (w 0x21d626784de90e7 0x13f243bc4790969 0x125428c487988fa 0x21f626984de90f7) (w 0x1124407487f8d76 0x220e12185009103 0x2cc29b86550add 0x1e0c279456f800e)) (q (w 0x159c31d85b4910b 0x832443c065049e 0xda40744889846a 0x223611782009117) (w 0x8222fdc6690bf5 0x1dfc100488f8152 0x103c26384f29123 0x22563bf82029127))) (q (q (w 0x103a321c13f0c85 0x189c44bc4f7098e 0x16ac2a4854b0cbe 0x1e842bb45498b52) (w 0x2266149841c8f43 0x19442bcc61f0af1 0x138c44ec0d51137 0x228644d80d6913f)) (q (w 0x177a451c03d09c6 0x18342a0c2cf0a82 0x22960b881a28bbf 0x137a453c89509c5) (w 0x10e42704895912a 0x22ae26887749153 0x48c456c03d01b5 0x22c613c8334915f)))) (q (q (q (w 0x22c2459c2790671 0x22de05788b58706 0x103245cc12d01a9 0x48412c48bb8802) (w 0x17762ee82ce917b 0x130c20885f50671 0x20fc2a3864909c2 0x20fe05188ae8a8f)) (q (w 0x106a457c7a310a9 0x7a40d148bf888e 0x163e326858e9183 0x1384461c807066d) (w 0x2182463c4d3118b 0x138a464c4db0c46 0x232e09387a38f46 0x1942f386550ac1))) (q (q (w 0x152c2c848cd862e 0x164640f85908a97 0x138240fc0c5041d 0x2fc10748919122) (w 0x23460f488ae919f 0x192469c7c101b5 0x153c2bd45638ac6 0x15ee3bf84e28a9f)) (q (w 0x19342bb48d5840a 0x189e40b86268aef 0x10a240bc12307d5 0x213c19b48d78542) (w 0xcda46cc4f7109f 0x9e445d48db8be2 0x23761c083369177 0x13dc46fc627081d))))) (q (q (q (q (w 0x36a470c4c90996 0x1ecc32548e38152 0x23963d284de8f67 0x196c3c0c78109bd) (w 0x239e18a82ba8cb7 0x23a61d4834f0689 0x23ae10f84650a09 0x1f0606d87c10405)) (q (w 0x23b606c87a104b9 0xb3a3e0c0a90f81 0x89438645e38bc6 0x23c61c484f491df) (w 0xcda479c35d0689 0x19742f888f5815e 0x1d6247bc4df0c92 0x1efc19b48f9815e))) (q (q (w 0x13f247ec20311f7 0x125c21748ff8902 0x240e40383329203 0xcca2abc6450aad) (w 0x19142e449058be2 0x195429b80068b93 0x241e26984da8a6f 0xd1a484c4e50a21)) (q (w 0x11840d8490b8786 0x131432d884a921b 0x16a442d84f4921f 0x225410184c110b7) (w 0x1e042f84911921e 0x80c26285f1866e 0xdc447d822f06e2 0x196c27a47818152)))) (q (q (q (w 0x245627284cf1227 0x1d6a42dc85b0405 0xb4c1dc491789a6 0x113420c43b9877e) (w 0x246611b8268877f 0x197c26f84c109e9 0x16a432e864d0c92 0x8bc48787b70b4e)) (q (w 0x16a63c184f88b4f 0x2412487c64909c5 0x204427c49058cba 0x8dc10b45f78bee) (w 0x246e2d386c89023 0x51448cc5291231 0x1a3c277832f0772 0xdc42d387811236))) (q (q (w 0x1e2e16a878a8773 0xff418683d900dd 0x247632d84f89237 0xff248fc5fb0c8d) (w 0x2bc34649218646 0xb7421d83ad118e 0x146424b84950d4a 0x1a6c1b883650d3e)) (q (w 0x1a3c295851b0a56 0x1e061dc87810d26 0x32c10e80090361 0x384079878b1116) (w 0xf640ec891b010e 0x146c28c83ef07da 0x14ac0a9826904da 0x32e19784ef03f6))))))) (q (q (q (q (q (q (w 0x1abc079c0af118d 0xb7438483ad0876 0x1bfc1b88495092e 0x146c28c83650e06) (w 0xee43c080cb0d92 0x1b6a065c3b90a4e 0xee63cb84430872 0xfbe0be816f0db1)) (q (w 0xbce17a82f30581 0x1b523c0c4cf1155 0x192426f478b8b4e 0x13943db86de8f2f) (w 0x197c2d7884b09ea 0x192c329864d0b86 0x1d8a2d7c22f06e2 0x222e267864b89a6))) (q (q (w 0x32c44585af09bd 0x16be48184de8197 0x9aa1dec0eb0779 0x125c25e48ab822a) (w 0xda410b491b8896 0x159e31d85669247 0x13d22ecc5d9059d 0x1e0c27a463b89ca)) (q (w 0xc3418483fc924b 0x8c4057885a924f 0x158432a858290b7 0x4c603281311253) (w 0x24ae1f182ad068d 0x21a2494c92900c9 0x1fd2424c2371092 0x85a496c3cf079a)))) (q (q (q (w 0x10f4270492f81d2 0x131447d82049263 0x236c32e864909be 0x5dc35149338152) (w 0x197446d49358d1e 0x24de3c184f091b7 0x13d249cc4e510ca 0x2bc488493b909e)) (q (w 0x24fe1b2851a927b 0xfda4a0c6670c8d 0x18da4a1c3550642 0xb3c24685db0cae) (w 0x251613a83328bb7 0x1382266c6690999 0xe3c49e49478886 0xf5428d493d8462))) (q (q (w 0x252e32d84f09293 0x103a4a6c4e5099e 0x1e6c20a494f8996 0xe044a549518c9e) (w 0x254e1e0851e9297 0x1a4aac487084d 0x5d429e453b8a76 0x216a4abc1f903ee)) (q (w 0x159c032485b871e 0x256620084268acf 0x24324adc32300dd 0xc3c25141dd83ba) (w 0xf6e18683da8947 0xca21eec30d07b9 0xc3c04443298612 0xc6618083188113))))) (q (q (q (q (w 0xa92151c02f0545 0xb401f42a5805e 0x1060168040807f 0xa0a021c02d0085) (w 0x9bc143428384de 0xf4e18283d2850f 0x12321e8c30507a1 0x9bc142448d860e)) (q (w 0xc5e1808316850b 0x1242247c307091d 0x10cc4304491860e 0x2436268880490c3) (w 0x1a2edc3070bb5 0x159403240078a86 0x15862b080648a87 0x23a032c56900c9))) (q (q (w 0x162c0ad408f8ada 0x56e2c4815a8acb 0xbba167c5e1059d 0x18141b142ef8bca) (w 0x116e319845a86c7 0x116a0adc66902b5 0x19042ea445b8cd2 0xbbe32082ee8ad3)) (q (w 0x18022b6c61f0bad 0x187c1b145898c3e 0x23e32e808e86c7 0x168a2b2c64d0ac9) (w 0x170c2c9458b8b86 0x158632a85608b27 0x171a2adc6570ab5 0x195c30445a38cae)))) (q (q (q (w 0x171e32b86348b87 0x211229dc6570a75 0x19142e745d58cae 0x15c632285708b9f) (w 0xb3a032c61300c9 0x16e42af42cf8c26 0x161e2dc85868abf 0x1a2cdc5b90b35)) (q (w 0x9c415140078b72 0xa9613882a48547 0xa92151c3030545 0xc2c15342a58606) (w 0xaa618582a8854f 0x1afa2dcc4431145 0x13322ebc6ab02ee 0xf142f18007080a))) (q (q (w 0x7dc0fc853c8bc3 0x180607388108bcb 0xf4403e85450c29 0x95c27a810306c2) (w 0x1e643d4890904b2 0x191c32986490cce 0x1b2c29f43d189ca 0x10fc36b46058d9e)) (q (w 0x1e8406d46098eca 0xc0c2b582a48c27 0x18561e0851a8ad7 0x80a30fc04d0395) (w 0x30400546338152 0xf141e587f48c6b 0x191602680fe8c83 0x150c326c5cf0545)))))) (q (q (q (q (q (w 0x195e26b88388cab 0x197618a83130c81 0x19a628687c7068d 0x14123e3c0b10f21) (w 0xe0c19b4811843e 0x17ec2b948398146 0x4b409086bc908b 0x257604880d69147)) (q (w 0xb724afc173081d 0x1e5445849618dd2 0x20342e948b18aea 0x20fa2e9c2b90822) (w 0x20fe05183831162 0x22c618b85390bcd 0x258e2008437081d 0x2596125824d0a85))) (q (q (w 0x10ba4b3c16f1049 0x1424b4c29f090e 0x6628a801905d2 0x14524b5c02d01ad) (w 0x1bfc16e496d8a9a 0x10444b6862892df 0x25c6243851892db 0x1062404c8090401)) (q (w 0xefa4b9c28b0892 0xdcc19b49758516 0x25e636882dc92ef 0x14324bdc2730999) (w 0x4d24bec307060a 0x40c28841359252 0xd8419b497f8202 0x14bc290870c9303)))) (q (q (q (w 0x261613783389307 0xce419b82e50729 0x181e4c085610c0e 0x18362a0860d0729) (w 0x260619b82e50671 0xfa24c3c03d0341 0xa124c4c301060a 0xb7c19a498b8b92)) (q (w 0x14b43b5498d85c2 0x200c386498f8a42 0x1494298876a9007 0x264610f82128a4b) (w 0x264e12182470d5d 0xf9a4cac02d01b1 0xf40cf499786e6 0xcdc4c0860c9333))) (q (q (w 0x266e09382588c1b 0x36a4cec1630339 0x25924cfc0370252 0x7dc0fc81750a7a) (w 0x5a60b4840e9343 0x1e8a4d1c5e50bb9 0x78413549a5825a 0x26a623e86be934f)) (q (w 0x1bc24d5c4d30691 0x1d0443349ad88fa 0xdc08f80da90cf 0x26c6240896e935f) (w 0x219a4d9c1eb0345 0x1cd416e486788fa 0x26de0968258936b 0x68a4dcc74905b9))))) (q (q (q (q (w 0x1424ddc03302f2 0x70c4dec1c105da 0x27062268298937f 0x22924e1c1290a85) (w 0x17ec1a548a58066 0x1c6434287f4938b 0x26143fa49c78e7e 0x10140b449c992d6)) (q (w 0x272e137833282d3 0xc06180830507c5 0x1af24e6c1830015 0x177c1c949cf8c6a) (w 0x1d9429387708bbf 0x7bc094825c93a3 0x1a2c38f87f493a7 0x275e229885c93ab))) (q (q (w 0x27663ca82810671 0x276e0f3824b04ad 0x1fd408d824d04b1 0x1ac43fa49dd93b6) (w 0x101429e49df8ce2 0x125428b49e18bba 0x2796201840c93c7 0xa124f3c1cf0bb5)) (q (w 0xe2435c45cb8b96 0x1e4e0b4879293d3 0x27724f5c40312bd 0x121c28649dd93a6) (w 0x27be1c0891293db 0x12d24f8c05901fd 0xde42f149f3857e 0x27d62a2847308d6)))) (q (q (q (w 0x13d24fbc38f1229 0xe043d647f18fe2 0x27e61e383488f5b 0x90410749fb89ae) (w 0x27fe237895e93fb 0x199c1a389690a19 0x8024b4c4d70bf6 0x14323d7c4f30f5e)) (q (w 0x13ca500c4d7078e 0x27fc237879b0cc2 0x280e13a84188cc3 0x1462502c5770c35) (w 0x149c43d449f893e 0x27ae23489ea940f 0x36a438c19110e1 0x256a04fc033013e))) (q (q (w 0x256e1fc83ff07b2 0x28261d2831f07fd 0xcdc2fc854f01a9 0x25b60bb896c9417) (w 0x25b4265882d0409 0xf406b482d82ee 0x2836150834a92db 0x9d41614a0f89b2)) (q (w 0x284e01480c89423 0x8120d8c1610361 0x76c0d84a158302 0x77e0ef85188363) (w 0x9623e0c12d0f81 0x8dc0744a17823a 0xaf250cc21d042a 0x11f427f4a1b807a)))))))) (q (q (q (q (q (q (q (w 0x287e09180d4943b 0x28861a4884501a9 0xf72505c1211415 0x2a44164a23821a) (w 0x10342fa8332905b 0xd1c3ca85fc8beb 0x16241a345fd866e 0x96a2c4c4250c5e)) (q (w 0xf1c1f1462f825a 0x289e1cf8500944b 0x258a514c02b0531 0x764251496382ee) (w 0x1092251c4bf096a 0x7444434a2b8c5a 0x28be276850c945b 0x2842518c0b7041d))) (q (q (w 0x1fd2508c4110062 0x83a519c4eb09da 0x15640284a35848e 0x28a420c4a378ac2) (w 0x28e60b781a29453 0x95a51dc1630425 0xf244434a3d8452 0x742b74a3f878e)) (q (w 0x290e31384f89483 0x131c49bc93709b5 0x236c30c4a458986 0x292609187b8948f) (w 0x13d2525c7c30401 0x255c10147ef8fde 0x9343fa49578412 0x2441044a4d8496)))) (q (q (q (w 0xa3c440834502c6 0x20b613c882c949f 0x1772528c5e50999 0x23ec3194a5388ce) (w 0x2a442780a91096 0x295626384f0909f 0x80a4a7c94f0401 0x150c29d85e5012a)) (q (w 0x2942f24a578ac6 0x296e104820114b3 0x484469c8d30411 0x131c2064a5d8142) (w 0x7bc097825c94bf 0x298e09787f494c3 0x1772532c11504c9 0x13cc1758a6786ea))) (q (q (w 0x13a427a4a6989ea 0x29b605c834494d7 0x29be04b80a70a75 0x4b4538c38107cd) (w 0x29d610f820c94e7 0xf4a53bc5fb0699 0xa841a64a798c22 0x29f63ca88dc94f7)) (q (w 0x13ca53fc12d04b9 0x295a540c4e708d6 0x1f3c2154a8382d6 0x134421d84dc950b) (w 0x1ec03b83e8950f 0x297e52f84f280f7 0x1462480c4471201 0x4e40374a898a52))))) (q (q (q (q (w 0x2a2e14f83468273 0x141209cc1490271 0x1052546c3b70902 0x111c20c4a8f82ee) (w 0x2a4e0b6853c9523 0x2a5610084cb0821 0x14ec54bc0990405 0x2a660b681810bca)) (q (w 0x132c21f81771121 0x14844114a9b8986 0x2a7e2f28a96953b 0xf9c04081090a85) (w 0x221a550c1cd07d6 0x131426f4aa380f2 0x16f43be87d30406 0xe0c47b4aa58b76))) (q (q (w 0x188e311840e954f 0x2172554c84b0401 0x17141414aab8f06 0x164427045c58a6e) (w 0xf0c4954591833a 0x2ab626484f29257 0x2abe0be846f111a 0x13cc1be839114a5)) (q (w 0x13240fb884b0a7a 0x82410080990156 0xdf45354a538462 0x2ac646f881a94d7) (w 0x2442559c4971511 0x2ad61c482310142 0xf9a4f0c40313c1 0x138255bc377078a)))) (q (q (q (w 0x131426586238c46 0x139c23384f29573 0x7e404a82049577 0x14a41334abd82ee) (w 0x2b060c1820c957f 0x29f626f8a7d0c91 0xf1c2c484c70cd1 0x2a2c4c2a109ae)) (q (w 0x2b1620c8ac38056 0x13da35bc6b705b9 0x1df43d482010992 0x2b1e27288f089ef) (w 0x2b2611882230e15 0x1a72565c3890fdd 0x20b2566c0af0142 0xe3c19b44418882))) (q (q (w 0x8e011829c905b 0x33a567c38109e9 0x4b4456410f821e 0xc3c186851695a3) (w 0x291e52383e695a7 0x81a56ac3c10691 0x8a440d48fb91f6 0x2b6611e821695af)) (q (w 0xcda56dc38f1275 0x17de051838f0bee 0x291a56ec23b041d 0x143a523c1270706) (w 0x2b7e26a824b0916 0x872570c4650831 0x13942864ae3821e 0x2b9e1e3834695cb)))))) (q (q (q (q (q (w 0x2ba613b827d0f21 0x235a575cabb14d1 0xfaa46bc4350802 0x85a18ac315025e) (w 0x2bbe11c8aed821e 0x13fa501ca030579 0x8e41344af188f6 0x2bd615089c495e7)) (q (w 0x2bde1c08225109d 0xb7257cc00d0015 0x6042084afb8e9a 0xd429f427d84fa) (w 0x119427c453f8076 0x2bfe11e850095fb 0x211a3d0c7a101a9 0x442b74b0188fa))) (q (q (w 0x9ee13d80069607 0xf72582c5930339 0xe3c5054b0786ca 0x2c261218a1c9417) (w 0x200a0b0c1610325 0x11f454845258a4a 0x15ae017856a9007 0x77a4bac47f12e9)) (q (w 0x10d445d4a918a52 0x2c2e29788829177 0x277a302c6730c09 0x1d2c4ea49df8d6a) (w 0x29761118a5c93ab 0x19022e2c26f0b89 0x135c3344641860a 0x249e493895a8cd3)))) (q (q (q (w 0x28fa496c3051259 0x135c573495b860a 0x1976182865c89af 0x2a8251fc26f15d1) (w 0xc143034aa19312 0x178618285e08c0f 0x1964574c5fb13f5 0x2c361c084e509ea)) (q (w 0x282a2d7c4d30b5d 0x25ec2f04a0b8146 0x2c3e07380fc8bc3 0x4ca588c15d0015) (w 0x20844af49299252 0x11dc4dc4b138802 0x59c29e4b1588fe 0x2dc56e4b1782ea))) (q (q (w 0x2c660c7800a95bb 0x29645754b1b8176 0x1df43d482090402 0xdd43fa4a59844a) (w 0x2aec42e84f508da 0x7a453f4aeb89ca 0x2c7e1128a5a963b 0x852590c47909fd)) (q (w 0x39c10b445f88be 0x2c9623b841a9647 0x107c20d82f51381 0x2c9e0d682149383) (w 0x2ca6095803701b1 0x2cae28881d30a19 0x3ea596c4790a05 0x20543294b2f81ce))))) (q (q (q (q (w 0x24de1c08936902b 0x23ca598c7831035 0xebc28043bf877e 0x2cce4a0865691e7) (w 0x81259ac097066d 0x2ac2f24b379572 0x8040f789651673 0x88c12e82590412)) (q (w 0x1ea442582029677 0x20c02c4b3d8efa 0x239a041c0f901fa 0x130427940fd8076) (w 0x13fc17d850091cf 0x2d0612980d4967f 0x209605081211049 0x195a5a1c37109ed))) (q (q (w 0x58c2074b4589ca 0x2d265558864968f 0x12a5a5cb050ca5 0x10fc3a9404b810e) (w 0x32c38040878da6 0x1e6c32f8892969b 0x1bca3cdc5ab0f12 0x17925a7c76d02ee)) (q (w 0x1a8a5a8c2090162 0x1b1a5a9c7530152 0x206a5aac6f1087e 0x2d5e1148a3d0f56) (w 0x14c40a683af07f5 0xedc1d182dc96b3 0x22164428a8696b7 0x51439e83890d6d)))) (q (q (q (w 0xb5c16c82d102a6 0xc3c185842e96bb 0x2d86063800a96bf 0x1ba435b87bb0e69) (w 0x87c11782330702 0xb64168885d09e2 0x1c8a3ddc4e505ae 0x10ec3684b639152)) (q (w 0x11344078735126e 0x1eec32f87d316c6 0x1eee26a84e50e7a 0xdc435b814d07f5) (w 0xb4442e84f10466 0xb5c16c8309061a 0x2a1c3c18b6389ca 0x1b44569874d0f76))) (q (q (w 0x7a40b781c28f77 0x2d9e2908ad296cb 0x1ea442e851d0e99 0x2da6186830f0c92) (w 0x23225b5c1211079 0x7b43fa4b6d8866 0x1d34480874496df 0x2dc618584cf09a2)) (q (w 0x13945b9c51f0e99 0x21725bac30d061e 0x1f743744b77844a 0x10ec3c3821f045e) (w 0x10bc3a24b7989ca 0xc2c1878b7916f7 0x1f4c26f4b7996e2 0x2dfe2948ad296fb))))))) (q (q (q (q (q (q (w 0x22125bccb790e9a 0xc2c480874516ea 0x22145bd4b818452 0x8a45c0874d09ca) (w 0x11f43a48b790dfe 0x1b44232830b061e 0x2de62938ad28617 0x232621f84d11191)) (q (w 0x2d7c3a28b7b8e82 0xc2c3a0846502e6 0xb44242430b8da2 0x25442704b5f85b2) (w 0x5cc4644b8184f2 0x19041a387389193 0x67c0f181eb055e 0x27ac20a8277033a))) (q (q (w 0x19242fd8593101a 0x1cf427086470ca6 0x1c8c26787110cfa 0x153c06c4b8382e6) (w 0x1a6c329803d170b 0xfec1a8811509c2 0x1cd45c183a707ea 0x1d1422587231702)) (q (w 0x2b4c3a684cf1192 0xc241868b5f02e6 0x12ac21886d108ca 0x1d325afc7410616) (w 0x1ce25c1c4cf16ce 0x2da426e4b8789a6 0x1d125b4cb870452 0x1d245b486ff0f76)))) (q (q (q (w 0x2d7c23e8447082e 0x119418584310956 0x105e0a282688617 0xb4410f82330d6e) (w 0x1e323ddc2d705b2 0x27f25afc30b0a5e 0x29941f34b69816e 0x2d741324a65878e)) (q (w 0x8dc35b4a6594ca 0x87c48a83891713 0x1d343a4873914ca 0xb4425885290a5e) (w 0x187439e82d705b2 0x299621884e30ca2 0x2d741c48b8904d1 0xb6416887bb122a))) (q (q (w 0x2b4c3a6873d05ae 0x2e260b7859096bb 0x7845c38b5f0dd2 0xc24185830f0976) (w 0x2d7c5ae874896bf 0x2452532c43114ca 0xdc45af87490f76 0x54c56983fb0e9a)) (q (w 0xc241868a650a66 0x97c1fd47bb8862 0x24541b8820d14cb 0x58c0b781bf0dd2) (w 0x1134391803d0346 0xc345b1846f0e82 0x2b4c3a681e10612 0x19243d486530b26))))) (q (q (q (q (w 0x10c42998b8709c2 0xc34532850295a7 0x284c1074a658612 0x2d7e1218b5d841a) (w 0x1cd405188c70e71 0x1adc5328371074e 0xb44569874916b2 0x10c416b82d9061a)) (q (w 0x14cc25d87bb0d36 0x1eee184830b061e 0x2a041ba83851345 0xbfc11785a70f6e) (w 0x140a4d1c7110cfa 0x29961048371043e 0x27f2569cb8709c1 0x2ba43234b59818a))) (q (q (w 0x2dfc3a68ad315d3 0x10c43dd873d0e72 0xe2448a47bb8dfe 0x1b425bfc23116c7) (w 0x1ea456b47bb8f76 0x2e3626e8b8b8c92 0x1ac0fa4b8f899e 0x2e4e1288b9180da)) (q (w 0xc3c28385350976 0x13bc128830b0612 0x240a5cac3df0f76 0x2e661c08b9784f2) (w 0x17425cdc12f0a89 0x2e545b945d1818a 0xfea5b9c30d061e 0x784258825d022a)))) (q (q (q (w 0x17425cac309061a 0x2dac0d186b702c6 0xd3c34d8723007a 0x97408a83f706a2) (w 0xb64184830d05a2 0x194c2c9879905ae 0xdc439e81e909ba 0x2dd432487a909ea)) (q (w 0x1a6a5cec43109ba 0x1adc54089dd15ba 0x2e7439a838f06f2 0x13d41758b790e9a) (w 0x194c32487990f52 0xb6416884dd0f0e 0x1c4433e82ff05ae 0x1b445ba873d0862))) (q (q (w 0x2dcc3dd8229170e 0x68c126853e93bb 0x7a40fb81f9147a 0x1c8c4ed816f0f6e) (w 0x1d343a0844d0da2 0x164c3d48b79155e 0x194c32487990f86 0x19f417f8b8709ba)) (q (w 0x14fe11284310e22 0x268c5b9c0350345 0x1b44391816f03d2 0x1ea45578741089a) (w 0x194c32487c30b26 0x2b4c39e82250862 0x10c44ee86e90a7e 0x7a40ce453f8f76)))))) (q (q (q (q (q (w 0xd225bcc16f13bb 0x136c32385fb1706 0x1ce41e38b830862 0x1d245b3874d0e7a) (w 0x266e111899a96cf 0x2d9a5cec52109fd 0x8fc2814b678a7e 0x2e525d0c3af173f)) (q (w 0x14b425d8503043e 0x2e56184830b061e 0x13fc11e88f70dd1 0x2e8435b8b9506e2) (w 0x194c3cc878f0e6a 0xb5c16c82d109ba 0xc2c2968b830862 0x1eec29f874916ce))) (q (q (w 0x14bc5c884b88a7f 0xc3c184830b096a 0x11bc5bd47bb8a7e 0x2b043a286d10e82) (w 0x2ec0b1800b031e 0x8223a2c20f041a 0x1d241178b6782de 0x2dc421f874096f7)) (q (w 0x19243a0c4df15a6 0x2443688b7b0efa 0x98c00689f095a7 0x1ac16881f51346) (w 0x14d2035c6d100da 0x1ac35b406d8a3e 0x1ea427a83710712 0x137c32986490f86)))) (q (q (q (w 0x1cf416b82d905a2 0x2b4c117874916ea 0x1ba2035cb870e92 0x1ae3a4806b0e8a) (w 0xc3c035826100d9 0x14fc25a84b9061a 0x1eec18783090616 0xdc408a83f680d7)) (q (w 0xc241868915107a 0x1ac2998b9080db 0xc2c29f84b50972 0x1232035c30f0612) (w 0x1c8c28683470542 0xd3c16683610e72 0x18fc1ef87350726 0x1fd42a283790c1e))) (q (q (w 0x2174540824b08e6 0x199c3cc87a9147a 0x484094811b0bf6 0x20f432386530c92) (w 0x8a426f806d122a 0x149c37f874d09ca 0x19f417f8533170e 0x12d425c81e10e22)) (q (w 0xc3c184830b0a7e 0x1ac34d87bb0e92 0x1b6119891480d7 0x27ec39c42618712) (w 0x1d343a086470bf6 0x2e4c37f85290da2 0x12d425c806b0e7a 0xc3c184830b0a7e))))) (q (q (q (q (w 0x98e2c7819c80d7 0x2c42168c2471461 0x62216bc20d0182 0xf1c52342d982ba) (w 0xc2601482d885ff 0x1772185c20d041e 0x6c410a430d962e 0x12e659c8208861f)) (q (w 0x2bb229fc0eb01d1 0x5dc59b458f81a2 0x1a6e0a282648cfb 0xb62368c39109f1) (w 0x834374c0290f96 0x1c461b889148dff 0x13fa391c381109d 0xec435b47358472))) (q (q (w 0x26e239cc3b5073e 0x1d5c36183b30742 0x1d061da867e8e7b 0x1d161f382e107d1) (w 0x9723a4c28f0689 0x292a3a6c4c51012 0x11043ae47bb82ee 0x802220c7270e9e)) (q (w 0x8fc3f94809843e 0x27c605488b89347 0x292e20982750689 0x1aba477c8ef0eed) (w 0x2b4e56486c3044a 0x2ce6110822f0e15 0x1c225b8c22f0eed 0x8025bac773044a)))) (q (q (q (w 0xcac57d479f8f3e 0x1be035806e96f7 0x21a2321c06b0c85 0x1ac424486980d6) (w 0xb7603582dc9093 0x4e2438c06b10e1 0x1ac5ad413980d6 0x2d6e26088f080d7)) (q (w 0x25e2541c17b1505 0x2844564b838656 0x25ba5c3c72d0d82 0x13643a74b918762) (w 0x2e5610f8aec9727 0x1d4a5b8c4ef16e1 0xebc35c4ba382fa 0xe8c16e4ba58ea2))) (q (q (w 0x2e560688b94974f 0x13140bb843f11a9 0x2ea6147880291ab 0xed410088eb081d) (w 0x192435d87c3101a 0x235427180a10ca6 0x2ea43ae8177087e 0x131426884d30ebe)) (q (w 0x240246ac8270986 0x148443c48eb854e 0x26c623c89b09757 0x2e1a5d6ca9d1115) (w 0x194c43c854f076a 0x1d9c09688550a42 0x222c268872d0e12 0x20225c3cbad11aa))))))))) (q (q (q (q (q (q (q (q (w 0x1b0432987f30f86 0xf452e88550a42 0x13443968709169e 0x7ec2628bad170e) (w 0x1fce41388d51116 0x211c0b184650f5d 0x130426284491102 0xa4406183448f5f)) (q (w 0x235611287609013 0x58c46a81e90e99 0x134c268875f1102 0x13443af812d11d6) (w 0x134c445870309a6 0x1d3626987f30eb6 0x1d8246ac2910689 0x296448748eb89a6))) (q (q (w 0x1c543ae8177087e 0x130447586810e6e 0x2e1432948eb89a6 0x1fcc475875a94b3) (w 0x134c381874d09a6 0x15e44f8474d904e 0x131411086330b5a 0x2a940cc825c8fe7)) (q (w 0x4b405487c1114e 0x134c26282210e9e 0x1fcc36941998e9a 0x1c0a0ccc74d0332) (w 0x1d6c0cc874d89a6 0x87c280419989a6 0x125c22584b48f83 0x246c010804a8fe7)))) (q (q (q (w 0xb2416082a91102 0xd3c1478321089a 0x24043af40218e9e 0x2a743af404b854e) (w 0x134c3b084d309a2 0x1e6c10048eb9116 0x11940bb843f0f37 0x1d7c01087f30eba)) (q (w 0x134c1908527098a 0x194a010c22509a2 0x21543ae87bb8f76 0x134426287270096) (w 0x1eec271491b89a6 0x894010891a8f77 0x66444580d111d6 0xf5424082dc8043))) (q (q (w 0xc8443b85170fe6 0x1d843af844b092e 0x23ae29384d309a2 0x110248dc88b0332) (w 0x222c48d84418096 0x8419784d309a2 0x1d7c19087f29237 0x239c23284410a4e)) (q (w 0x89431987890cbe 0x1314010832f1236 0x134c26881991116 0x134c36a84d30e06) (w 0x66623288be8043 0x1d7a220c32b0d6d 0xa5416e491b9752 0x2e1618b83e294bb))))) (q (q (q (q (w 0x1caa5c3c8d50015 0x21aa5d6c443087e 0x2acc3af4baf86e2 0x8444584d309a2) (w 0xec41cf8afa8043 0x2ece1d185009763 0x1cf25dac23f042d 0xad239ec32f0e72)) (q (w 0xec416e4bb785ca 0x2eee29085009773 0x2ef626884d30ebd 0x2efe38082250ead) (w 0x1c325e0c109110d 0x20ac3494bc38442 0x279e22989e69057 0x1ba5e2c3db0a3d))) (q (q (w 0x3340374bc78092 0x85c073832c9793 0x130c262879c9797 0x2f360bb82790f3b) (w 0x1fca5e7c0b50015 0x11f440182a7057e 0x22c25b42bf9202 0x29b25e8c4b50117)) (q (w 0x13045674a6d876a 0x2f4e0a1806e959f 0x2f560a7813d00dd 0xaea46fc8df09e5) (w 0x8434f4bd78076 0x1ebc3b04bd989a6 0x1d3c110804b1752 0x1c0c44584d309a2)))) (q (q (q (w 0x148415f4ba989a6 0x169a5eec88b17b7 0x2f743b08bdf8702 0x25125eec4d30eb6) (w 0x2f745d4494586e2 0x15ee2bd82009753 0x194c3e182210401 0x1d7421f817709c6)) (q (w 0x2ea65d484d3098a 0x1c0a5eec37107cd 0xafa5d4c4d31752 0x2ea415fc88b0a46) (w 0x10fc0bb879e97c3 0x1e3c2328be10eba 0x148c26984c3098a 0x2f865d482211116))) (q (q (w 0x1e7413c88eb0e4d 0xafc3ae843f02ee 0x222c2698be10e9e 0xafe5d4822109de) (w 0x222c26887af0095 0x1eea3cec22509a6 0x13143ce875d087e 0x249a3cec22509a6)) (q (w 0x1c9a3d7c1910a4e 0x13d41b887af10aa 0x1e243be865f0c92 0x89444584d30402) (w 0x51c0b784c1098a 0x1e743a7885b0d76 0x1d8426984c1098a 0x2ea45ec82bf09a6)))))) (q (q (q (q (q (w 0x2f3215fc4d30e06 0x12c3ae479d8886 0x1d3c39382210f3a 0x1a7c5d4835106aa) (w 0x134c26880210e06 0x138a010c2bf1116 0x2acc445404b924a 0x291a010c8270042)) (q (w 0x216401f42bf815e 0x845de403f8572 0x1e7611182088043 0x8223d7c47d117d) (w 0x139449d47bb8f7e 0x7a44b347bf815e 0xd601a85e490b3 0xcb242dc4e51595))) (q (q (w 0x176c28648eb8746 0x2c3436949259656 0xf1c15f49278daa 0xafe36a86d30d56) (w 0x2a42dc12710b5 0x8ac3f749678176 0x12942174a478712 0x2f3619783569753)) (q (w 0x22fa5ecc21f041d 0x200c23e82990056 0x2f8e27289ee97c3 0x1b725f2c2791209) (w 0x16425f3c6c7044a 0x8a437a4be983c2 0x1d0451b4beb8442 0x134176801701fe)))) (q (q (q (w 0x8540d28b650382 0x474097809112fa 0x20f410484c9022a 0x276c0f4816f0f6e) (w 0x1e64323866701d6 0x137c329858b0f86 0x12045c140178442 0x1b4c1da850508f2)) (q (w 0xcac4b04741802e 0x14145c1c4790902 0x2f343a086eb076a 0x2fb654d840e8e83) (w 0x194c2c98b790dbd 0x2fbe398844309be 0x8fc3a086f70dbe 0x19400080b28e83))) (q (q (w 0x115c2cb85990ae2 0x4bc4be80ff009a 0x7dc0fc8115023a 0x1edc12e82090992) (w 0x2e419e81e902de 0x3445f589db06ae 0x1e64323866701d6 0x137c329858b0f86)) (q (w 0x15c60f48b888167 0x2492059c0b317dd 0xe141e3859788a6 0x2ddc36a8a0106ea) (w 0x2f9c2ccc4e5122a 0x2cc36f86cb0dba 0x191c32486670f52 0x1d045e6842309be))))) (q (q (q (q (w 0xdd41c285968167 0x28045f5891510ba 0x1bb433387a9078e 0x137c27286470c92) (w 0x2cc37186f70dea 0x1d82059c7410846 0x191c2fd859793f2 0x111c4b44b8989be)) (q (w 0xf844e389250e2a 0x2abc5408375070a 0x4740978b89122a 0x7a43db825d0992) (w 0x199c10f842313b6 0x194c3e187990c8e 0x271e26f86490f52 0x271c36585990db9))) (q (q (w 0x191c333821f0846 0x166626f86490f52 0xdd41c280350bb9 0x7a40b787b70346) (w 0x1ddc22185a71502 0x1c7c3a586df0e62 0x164c3d485990d16 0x137c32986490f86)) (q (w 0x2cac3fa4035843e 0x199c235811d025e 0x23441ba838507c2 0x139448a86470f0e) (w 0x1b9437a844309be 0x1b8c37386f70d8e 0x2cc10f80350cea 0x49c46840358e82)))) (q (q (q (w 0x1b4c39286b90167 0x1d060f485908b33 0x140428284ab1751 0x8842cc82a7067a) (w 0xbd45f0433d979a 0x12ae0f488ca85eb 0x1ab42218599844e 0xd419e86c70dca)) (q (w 0x110c5b9856e867b 0x49c35986b10ce2 0x97410481f703f2 0x271e0f4816f0f6e) (w 0xfba25cc4b90401 0x259425c81630f5e 0x49c41e825903da 0x1b3c36586730d56))) (q (q (w 0x164c3e18799138e 0x1b123d7c4df0ca6 0x1ebc36f87310166 0xd410f80d1179a) (w 0x2cc35647af867a 0x87c3d786c70dca 0x176a059c035067a 0xcf61ba838508a6)) (q (w 0x24545bb86bb1402 0x1ebe35886c309ca 0x271e09388d10e5d 0x108c4ed87af16fe) (w 0x1b745b186aa8f5f 0x1e6432386670f5e 0x137c32487a90ca6 0xc540f388868f5f))))))) (q (q (q (q (q (q (w 0xe2446582590212 0x1ddc22181270f72 0x1d2c36f87310d8a 0x1e6430e87af0d16) (w 0x2b4c26f86530ca2 0x2d8e11589148f5f 0x1bdc37a86ad0712 0xd601a80b30f5e)) (q (w 0x2ce017834b0d01 0x1eda3d7c9fb0da9 0x1cdc2a1816f16a2 0x1956181865496a3) (w 0x2b9c5a8c71516a1 0x4740978b738caa 0x2ea64ed80b30556 0x9640f7824d16e5))) (q (q (w 0xaac2118ba9107a 0x191c2fd80b30f86 0x137c329879913b6 0x285e1268a1696e7) (w 0x191c2fd8b730f5d 0x8fc00b4b7389be 0x2dce1a98b730da6 0x14dc2a980410335)) (q (w 0x8240fb81f90162 0x2ea60f4816f0f6e 0x1a2c15580d1025e 0x20f25e6c7590e3e) (w 0x1b7c5e68be183d2 0xd41a9822116e6 0x137c32985930f86 0x2f364fd876096e7)))) (q (q (q (w 0x2f325f8c8ef044a 0x137c32385fb17c6 0x2ddc19e8ae497e7 0x1d5c1e389db122a) (w 0x2fcc3a787130da6 0x194c3cc86470cce 0xcf626f86490f52 0x274173830d0401)) (q (w 0x212c27c84e709d2 0xe044f789111206 0x1d2c36f87770eb2 0x2fc419e868b0e3e) (w 0xd41a9842316e6 0x194c3e186470bf6 0xcf626f86490f52 0x1b145b9c9fb0d75))) (q (q (w 0x2a9c5b94bf18446 0x2dce26f86470bf6 0x1d141f481ef1199 0x1ae41e38127107a) (w 0x2dcc3a787330cfe 0x1e6450b82bf13b6 0x137c328861d0ca6 0x1b145538758919b)) (q (w 0x17ec19e8bf1119a 0xd4c15584df0c8e 0x17ec4d54035806a 0x137c466c647067b) (w 0x1bb45f8c3c716e7 0xd601a86f717e7 0x18e25fac2210ddd 0x804246809d162e))))) (q (q (q (q (w 0x144c42b84eb112a 0x199c126810312fe 0x1e644ed87c30c8e 0x70242bc4df0ca6) (w 0x8fc10a81a502de 0x7dc0fc87c697ef 0x5bc3db8a810412 0x24541c583790f8f)) (q (w 0x7bc03a8bf70ed2 0x108c06888571252 0x1f0c34187170e76 0x276c32487a90b16) (w 0x3ac26f86530f32 0x93432a834a90af 0x215c41e825903de 0x108c1ab875b0556))) (q (q (w 0xcbc32385fb0d06 0x194c3cc86d713b6 0x2d9a1abc6ef09be 0x2fd41ab86bd015e) (w 0x137c32987c30dae 0x187a1abc76b0dde 0x3fc0f4816f08ca 0x187e11f83b50a0a)) (q (w 0x5dc13a841f0ec9 0x1fc0d182bd02c6 0x119449481ef0076 0x1da42728b7712fe) (w 0x1a0c39d81150c3e 0x164c2c586470cce 0x19442b686490f52 0x1e644ed87290886)))) (q (q (q (w 0x3ac3b584df0ca6 0x1ca436b80d111a2 0x26444a403b8172 0x2c5c25c461f83f2) (w 0x464092854290af 0x2fde0f7896497eb 0x2fe65fa883d04b2 0x2fee35e861f10ae)) (q (w 0xd4c11089db0076 0x1e643e183570ea2 0x1a0c36b84df0ca6 0x1bbc3b5873b0e2e) (w 0x27ec3814035806a 0x123201dc6470bf6 0x183c31f8397059a 0xd5e1c188f4859b))) (q (q (w 0x1c0a2a8c5510c8d 0x191c2fd860f93f2 0x1c14386863f89be 0x1d8201ac03517fb) (w 0x2b7401a4bff878e 0x8f44b3820e9803 0x30160f482569807 0x1f62603c1e904b9)) (q (w 0x2f8c4f44c0981be 0x1b0a605c597122a 0x2a044ef49c7938e 0x24541c4838506ea) (w 0x1c46058353138e 0x285c4ed819100de 0x23c24e3c20f043e 0x1b7435584e50456)))))) (q (q (q (q (q (w 0x302406680df138e 0x19242fd87990f52 0x300401a86470ca6 0x271e0938a4691e3) (w 0x301a478c8f110e9 0x37c523c20f043e 0x194c3cc86c5024e 0x23c436f876310fa)) (q (w 0x1512478cc01006a 0x301c2f18119024a 0x302e1158a6b1502 0x13d44ed8c0d85d6) (w 0x1da4272822b09e6 0x19243cc87a90fb2 0x1a0c38b873b0ca6 0x21d43b5803501be))) (q (q (w 0x23c43b586d70d7a 0x183c38648f19802 0x191c2fd88f10e0a 0x300621f84da8c1f) (w 0x300438380df0fbd 0xd447886c90c1e 0x37e1108c04806b 0x183e23e844d0835)) (q (w 0x2c4176897d146d 0x8240e0812f0992 0x7a460387b716ca 0x2582478c22102de) (w 0x37c3764c0f8902 0x304e0f6825c9823 0x5e11f80170dd5 0x1e642fd89fb1821)))) (q (q (q (w 0x305626f86470ca6 0x25845b2c22116c9 0x2ed410a80e7034a 0x14142328a8d08f2) (w 0x194c2c583b5047e 0x1aec553874e982f 0xbc1a64c198dda 0x96442b8bf69837)) (q (w 0x49c111861f1196 0x1a0439b87150d76 0x194c3e187990dda 0xa843594c1d89c6) (w 0x1b0453d86b2983f 0x308e21d8b789843 0x24a2612c3b715f5 0x9340d1807780ee))) (q (q (w 0x37c0b78c0713b6 0x2fe2613c22103d2 0x88c30f885713b6 0x6944784bf98d7a) (w 0x3054126824b042a 0x199c075823f002e 0x162c3e187990c8e 0x305c05988750ca6)) (q (w 0x5e43a86470bf6 0x10ec1e388cd09c5 0xd400b86f30dda 0xf1c4668874802f) (w 0x5e00b86d5119b 0x23c632985931845 0x1b7c3ba8c1589be 0xd400b86f7182f))))) (q (q (q (q (w 0x308e5f88c18802f 0xd4c1dc8bf11839 0x308e01a80171846 0x1b3432382a114ed) (w 0xafc1e3835310ea 0x308c36d86c70daa 0xd3215fc017006a 0x215c15085430792)) (q (w 0xd4c2fd87c30e62 0x191c32981ef03ce 0x187c26f88cb0eb2 0x1b1421d8223154e) (w 0x1d2c36f87750ec6 0xafc37b868b0e3e 0x309a00bc035002e 0x1a0c39d80d101d6))) (q (q (w 0xafe36b87670876 0x21d432985930f32 0x194c3cc87c317f2 0x1c5c34186d710ea) (w 0x5c377876b0e76 0x11f42824017806a 0x3d609b80f4869b 0x1c041a98a7b0df5)) (q (w 0x5e00b8bfc97f3 0x301a5fec22517c5 0x165a531ca8114c6 0x137c32385fb17fa) (w 0x2244173830c9847 0x13a42d784f9013a 0x2cf421d84c909ce 0x1dd43b189ef0702)))) (q (q (q (w 0x1c7c3a588ef0eee 0x191c2fd80b31846 0xc3626f86490f52 0x191c2fd89f90e9d) (w 0xf1c53d4c2989be 0xdd41c28a629857 0x1c52617c63b185b 0x2e22618c27115ce)) (q (w 0x30c432487a9185e 0x285c4ed86470bf6 0x2fac26f86530f32 0x30be15084d69713) (w 0x1c8203dc07b0345 0xc1c3a187370b12 0x30a41a983b91712 0x162601a8017061a))) (q (q (w 0x162434083c71835 0x162626f86470bf6 0x1cc2390c1d30855 0x1d8c3ac8353141a) (w 0xd418685890eea 0x5c26f86470bf6 0x1b5461586cc861b 0x1b745f186d306a6)) (q (w 0xc3436f86db17ce 0xd426f86470bf6 0x94c1f3430d802e 0x2ba437645899212) (w 0xc3618686f710ea 0x164c3cc82bf0ed5 0x2b7c5fd84df0ca6 0x194c33387990f86)))))))) (q (q (q (q (q (q (q (w 0x89427284df0c8e 0x1c5c34186d70ed2 0x1bbc3b587670e76 0xafe00b8035061a) (w 0xf8c4bf807f0261 0x2fe2186cb2b07ce 0x1c0c1e3830d0702 0x1c2433b86fd01a2)) (q (w 0x199c30e870b09ca 0x137c32386510bf6 0x1c34382870b16fe 0xd400b82bf0dc2) (w 0x5860ed8160802f 0xe042c441db842a 0x11e45d342bf961a 0xe3c3df430d967e))) (q (q (w 0x1efe11386ba8b13 0x1d82574cc09002d 0x2f8c3b04b898452 0x2ba64668ae91712) (w 0x83c05f82270d71 0x10ec2554b89843e 0x1f6c35c4bf98eaa 0x2fc5fc4bfb85a2)) (q (w 0x245450b8c2c97f3 0x2fc56f820f043e 0x1c543af874f09ca 0x1ea43b086810e6e) (w 0x194c32486670f32 0x2ba460488750c8e 0x1ae2615c035002e 0x87c3ab822b1462)))) (q (q (q (w 0x1e8a616c21f119e 0xdd43fa81ef025e 0x2b9448a8489070a 0x1d543ab87330876) (w 0xdd407e87f49867 0x24541508489070a 0x1b0435a86b315ca 0x301a61ac3c70d86)) (q (w 0x8ec61a8c37824e 0xd4c05f83b9041e 0x30b44ed8a171866 0x1e642b68c311836) (w 0x194c32885fb0cce 0x30ac1e388750c8e 0x5c01a8ae91812 0x30ce56e86aa9857))) (q (q (w 0x1aaa61ac1271595 0x8f411d86dd10b6 0x1b5410783c7043e 0x5c57486d3017e) (w 0x2b7435e485b9856 0x1af2574c7690456 0x1ea431d838f1462 0x18ec1c786bd0476)) (q (w 0x1da432487a915d2 0x1d9c21d84e31812 0x30ae1c88c0a95d3 0x83c35e821f0c76) (w 0x2ba43a880bf15ba 0x30243b484e515be 0x192433387990f52 0x10ec27186470ca6))))) (q (q (q (q (w 0x1cec01a8767002e 0x216c36b86830e2e 0x2ba63e5876490b7 0x1b2421d803b09b5) (w 0xd442d87050e12 0xcdc0488a468077 0xb4436281270706 0x291e11d81da90b7)) (q (w 0x9740e681ef12b5 0x49c11587b90f4e 0x216c3bb8a470d8a 0x1e6434580170ec6) (w 0x187432487950ca6 0x1c343b584e30ca2 0xec3ba86df0876 0x12ac3624a47806a))) (q (q (w 0x256a604c21f05a2 0x232c3dc825903ce 0x1ddc56e86c5024e 0x87c15080fd1812) (w 0x2fc10787630e62 0x1874523875906a6 0x194c32887990ada 0x1a2c00b843b09c6)) (q (w 0x1dd436f870d0ed6 0x109a00bc0350076 0x137a01ac4c70a12 0x4dc5e9403b923e) (w 0x4de1158b0c81fb 0x1fd2284c2a10571 0x92c0408a33109a 0x213661787608f73)))) (q (q (q (w 0x199c3f182bf0d85 0xafe328861d0c8e 0x1e1248fc61d0ca1 0x794494495b8866) (w 0x291e12c825700fa 0x2f4e37682230d75 0x301a3c2c78509e9 0x5bc0cd4c098442)) (q (w 0x265a61dc1e91873 0xc441f54997878a 0x30fe08a8c08987b 0x203a620c1ef0a85) (w 0x2a7c42b4c43889a 0x1a2459d896502ea 0x7bc56387470e3a 0x2a7e093825904ba))) (q (q (w 0x7dc0fc802d1605 0x5bc3db81a30412 0x1c4c1108b0383d2 0x2cee06880eb0172) (w 0x974622c08107d1 0x285c24487f5025e 0x1e6430e8adf15ca 0x19441c283750cce)) (q (w 0x21f448a86470ca6 0x1ee2572c4e5078e 0x9641f487450ef2 0x199c3cc861d142e) (w 0x20f432386530ca2 0x1de609383c710fa 0x49c3dcc227180d 0x31264a084e2988f)))))) (q (q (q (q (q (w 0x211a625c2e70b89 0x7a451c4c4d889a 0x10ec61f80e10062 0x21d432985930f32) (w 0x21d432385fb0f5e 0x1c4c3bc47af802e 0x2a9c60c87330cfe 0x28e611180eb03f6)) (q (w 0x2a1c60cc3c70aa1 0x1f6436386ed189f 0x308c61447af8f5e 0x1d845ec8be29847) (w 0x137c32385fb13f2 0x30b45724c2997e6 0x19fc389874f0eae 0x30a4628c6eb0e66))) (q (q (w 0x2d9a614c7af1846 0x1f0c0488c538442 0x1b5262ac8750ca6 0x191c2fd8c5513f2) (w 0x27e43764c5590ea 0x191c2fd8c5518af 0x30da62acc2910ea 0x1e644fc86bb0f7e)) (q (w 0x1efe32386530bf6 0x3166168843b09ba 0x316436a82ff0d55 0x30a40488c5505a2) (w 0x28e459d86b898ab 0x2fe251cc6d30876 0x1bac1688bfb1712 0x194c3e185931472)))) (q (q (q (w 0x3154369843b09c6 0x2f8a51cc4231852 0x2cee3b086bb0456 0x137459d83c7057d) (w 0x4dc3554b3b8876 0x2dc59d86d50dba 0x30a46118c5117e6 0x119454741379472)) (q (w 0xd3428282750eba 0x28e611f8a6d076a 0x1de635582230ef1 0x1d8437682251605) (w 0x1f0c21d832f01a2 0x30c407586530b26 0x27e454386470bf6 0x27e654386470bf6))) (q (q (w 0x29b636186b515c9 0x1f0c3cc8ad3153e 0x2a1c32487a90ca6 0x1ab41158ae4953f) (w 0x306c54f86f50dce 0x10ec6188c1d078e 0x27e454386470bf6 0x1d8456386ba93f3)) (q (w 0x306c61b8a6c953f 0x1ea46188a9f078e 0x194c32485fb0f32 0x29b621d84e30c8e) (w 0x199459dc799180d 0x2b7410f8a6c9713 0x2b924fcc9f9041e 0x19cc36586cf17ce))))) (q (q (q (q (w 0x30d43554a6d8dba 0x29b41078add043e 0x1b5436e83c709ca 0x1ebe09b87af13f2) (w 0x27e6147844d0581 0x29b6200843713fd 0x1aec5e9812710b1 0x138a572c6d50dda)) (q (w 0x313c57245518aa2 0x24409b80bf0172 0x1de43634bd38f5e 0x2f4c36786cb0ce6) (w 0x2fc05c809115ca 0x2a1a09bc1370f5e 0x4dc31f47798f06 0x9645fb825c826f))) (q (q (w 0x2a5a3c1c9db17ea 0x1e0c3d7c85703f2 0x164c61388578446 0x2a1c32987990f86) (w 0x1a0c38b873b01a2 0x303431d4a978876 0x2b7435e8bd90f0e 0x199c3cc87a915be)) (q (w 0x137432386530c92 0x1bbc3ec876909ca 0x1a0c38b873b152e 0x2c4a572c6d70876) (w 0xd34282876508ca 0xdc41c78769047a 0x1af43a8875b118e 0x2a5c37780b7017e)))) (q (q (q (w 0x2b9404886d70876 0x2d4209bc1370e0a 0x3024126824b025e 0x1d7254bcc110442) (w 0x28e41da843f069a 0x39407a4a39847e 0xdd41758a6281eb 0x2ddc31d8a1713b6)) (q (w 0x1a0438a8761044a 0x1ea432987990e6e 0x2a5c3a74a638c92 0x5c53186811472) (w 0x203432987c30f32 0x306435d86ed0c92 0x1c4c42b4a3989be 0x1f0c3cc87330cfe))) (q (q (w 0x194c3cc87b894c7 0x1bb2572c127152f 0x2b9426f4b1390fa 0x1aea51cca3915cb) (w 0x2a7a5a8cc1915ba 0x2f4e07587610456 0xf1c15f8c2d180d 0x2d44075812717a6)) (q (w 0x194c32487990f52 0x2e2454f42bf8fb2 0x87c43f812710fa 0x1f6415f820f15ba) (w 0x4bc41e42bf9472 0x2fc436a4a9f83de 0x8ec35542bf857e 0x2e2632984dc96a3))))))) (q (q (q (q (q (q (w 0x2c625e7c18f179d 0x21f43af4bd3817a 0x2dc3df887497e3 0x1aaa3dfc2bf1472) (w 0x1b6c15f8aa7179e 0x28e63df86c7026e 0xafc51c8bd30da5 0x28e63df81370db6)) (q (w 0x1aac36982ff0da9 0x1efc51c80b7017e 0x215a15fc2bf0122 0xcb23dfc7990f86) (w 0x57c10d8a3986de 0x86e601823d041a 0x2e4215fc2bf0c7d 0x23ac1a6463f873e))) (q (q (w 0x1a0c39d8c270c12 0x1af411f87050dae 0x1e643e1859310ae 0x1c5c39d80d10ca6) (w 0x1bbc38286d70d06 0x1822475c2bf10ea 0xed411f8c27069a 0x1f0c2c988570d7a)) (q (w 0x1cec06886530f32 0x1c1436b86830e2e 0x182458087289723 0x2e4426e84310886) (w 0xafc37786d711d6 0x1f0c3d487c691d7 0x194c32483790716 0x1cec5c8c875122a)))) (q (q (q (w 0x2f3e11286830e2e 0x110c3048a4f0e51 0x215c31d8371184e 0x1e643e185930f52) (w 0x1cec06886530c92 0x89436b86830e2e 0x2fce19582dc97a7 0x2fe6423897508ee)) (q (w 0x10c422186090e52 0x2f3c3a88bd309ba 0x5c37788eb0ed2 0x1c1436b81370ece) (w 0x8ac4fb4137857e 0x1da456e86bd11d7 0x1af25e7c7510436 0x2b744ed863b1856))) (q (q (w 0x194c32487990f52 0x87c34187170e76 0x18225e9c0bf041e 0x1da45e984dd0f96) (w 0x2f3c05f82110fb6 0xafc36b8705026e 0xafe22f82dc826f 0x86a5e7c32b12dd)) (q (w 0x131c3cf421b8fb6 0x29dc323479f8992 0x29de21c82a109b6 0xae42b4c5690c9d) (w 0x2fee57a864697a7 0x305c3864c0389be 0x110c5bc4c0d826e 0x88454f8ba896f3))))) (q (q (q (q (w 0x1a2c0688bef0556 0x194c2c987c30e3e 0x1c343b586df09be 0xb0c3984ba9826e) (w 0x7a40d04bef8622 0xa7c1568bee9823 0x38408a834b07d6 0x110c60842ad84ea)) (q (w 0x2fbe26f86530b26 0x11bc23984e90bb1 0x8a427c84f51502 0x1ea43a5871f17de) (w 0x23741c085af003a 0x194c3cc885b0eee 0xc426f86490f2a 0x23742d78091055a))) (q (q (w 0x1d8c42d87770702 0x1e5430e8ba90dee 0x192432885fb0f32 0x1b7c26f86470ca6) (w 0x4dc3b5870d002e 0x17660be8208855b 0xab609b82ad0eb1 0x216e0fb81f91481)) (q (w 0x2c0a46ec8f1150d 0xcbc38f80d11786 0x15ba478c0eb0e1a 0x9f4520c1f703f2) (w 0x110c4784b038412 0x194c2c987c30e62 0x23c609b82ad09be 0xed423284f90eed)))) (q (q (q (w 0x1124527884706e2 0x7e400e8c4a9753 0x824208840f03ee 0x10fc0bb8a9b1122) (w 0x23c41558ba90ee2 0x1f0c40687a91786 0x5c26f86530c92 0x4dc156832f0d16)) (q (w 0x49c1118be0802f 0x5c36248918ed6 0x1b7c3868c0d1122 0x5e09b86f7026e) (w 0x2dea255c21f0955 0x1dc4423897508ee 0x10c4221843f0e62 0x1dac56e86c50956))) (q (q (w 0x1b7c00b80bf041e 0x5e15681370e1a 0x104209bc2791025 0x1f462242ad8502) (w 0x224623c89788957 0x28f2478c2eb0829 0x8fc1a64b7b83d2 0xa6a5e1c70b1753)) (q (w 0x89c4684027804e 0x2e6e08e8b9a8537 0x2fbe0f4822704ad 0x2ee2606c22311c9) (w 0x5e41564bb9873e 0xdc41c08bc282f3 0x2f0e23c89b4855b 0x140459f84ff0746)))))) (q (q (q (q (q (w 0x305e04e83369823 0x297260cc3a31361 0x8ac12c4c1d873e 0x13944bd4c23824e) (w 0x8843db4c278e3a 0x30ae23c82dc9853 0x30b62f2816b0401 0x30d6093822704b1)) (q (w 0x30de18383050a25 0xfaa50ac0b11429 0x6dc0774c458102 0x12e42b3857d01c6) (w 0x38e1f58aa10102 0x158c2a18a990971 0x15f62408c2a8acf 0x1f0c12e87af1881))) (q (q (w 0x1f2c4404a998f32 0x313e0c2820a9883 0x3146560800b0176 0x3156329854f13e1) (w 0x278455e809d0d39 0x2cdc20a840f003a 0x19ba62cc43f02ee 0x23c24f8c67f13e2)) (q (w 0x145434a48f185ca 0xa1262dc26f0e26 0x17941004c5d8b46 0x2a7c4ed8543162e) (w 0x194c3cc8a170f86 0x317e058868f09be 0x8844618c170152 0x27c4328861d0602)))) (q (q (q (w 0x1e5462d86530a9e 0x305e00b84df0c92 0x2a840408a8314b5 0x26dc41e83eb0496) (w 0x1f0c60b869d025a 0xc043cc8221142e 0x153c4f886510c3a 0x19243ca8c5b0ca6)) (q (w 0x317a541c01709be 0x1f0c100820903f2 0x5c26f86990ca6 0x5c11f834d126a) (w 0x315426f493586e2 0x305c49a868c982f 0x36249ac017154e 0x4b452d896500f2))) (q (q (w 0x8fc1a68ba294b7 0x1e40098a569747 0x225406d81f70027 0x296c5d186b90142) (w 0x4b44db883d0496 0xdc449a869d0e66 0x316c1108a171506 0x1f0c2a7879513e2)) (q (w 0x137c32986490f32 0x5f43b24935802e 0x27c61b8823f069a 0x20f406d807912c9) (w 0x17944f888a304b2 0x8244618515003e 0x153c3ca8221112a 0x194c32487990f86))))) (q (q (q (q (w 0x1a0c3a880a909be 0x24d4350873b0e2e 0x153c45c4935802e 0x1da44f8c4df0ca6) (w 0x5c41582250152 0x2ff4353482b926a 0x2a042ee4a83982e 0x82428a801f0bca)) (q (w 0x19243e187950f52 0x137c1bc838b0ca6 0x2a428ac895109e 0x1cec38b86830ed2) (w 0x5c4158a830d42 0x6e452d482b926a 0x153c3d489b716ee 0x194c32487990f86))) (q (q (w 0x1d5c0968875107a 0x19fc3898733177e 0x24d4415869d0ea2 0x39c5da4733802e) (w 0x16f42bb88b89057 0x296e2fd80b2926b 0x962541c27f0669 0x24d609680a9126a)) (q (w 0x2cba5d1c8790bad 0xdc446d4b2f8746 0x21e417a880297fb 0x304611f8c1085eb) (w 0x29a2019c03301b5 0x2a045b74c179502 0x315614085e496df 0x1dea62fc16f0d91)))) (q (q (w 0x120c282477b8056 0x14f423485dc98c3 0x10fc26581f702f2 0x1c1c1028abd18b2) (w 0xdcc15687c3101a 0x24cc329864906fe 0x19dc37c86fd09be 0x1c1438086930152)) (w 0x17c2156c0170e66 0x2f8c0a90706 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(9,28134776337527139021908635167579393834130476179462),(11,1144037463540572278),(12,841880227880157965791824838669),(16,974901),(17,1026937276964839561),(19,1026932878649893005),(25,10330361346455935025157),(26,108203546882511665695088735),(29,2809974),(31,6653284013773255429744325292130308),(32,9740205143287027277828),(33,9740205152083120300036),(37,563017030610681916),(50,14942214005766452543494),(53,139103926198429),(54,69827377725469),(55,11678236816),(59,1947304454500553425822304320954374),(61,7140141072424295336047586933243921),(65,66498447197149730050310276),(67,125358553505876),(68,131403519107230),(69,9445804952208547651729),(71,1878028534149185555),(79,10330361346456203501573),(89,22952198151),(101,995364242830393397),(111,1441187619047645225),(113,1186364371467711703749784198131622418233509423187204723018672468279302),(121,3837337146331765317661),(122,6936691930377474965644),(126,95668317429913),(135,1269912),(152,1582186419313723367543556622385158),(154,1947304459941199242945950717706246),(155,13134545706773861965860),(156,106114550341789),(173,15237451985138181505059),(176,1884331),(180,13134568226422339739683),(188,107598235323386772274356229),(204,127008962281581),(216,1917099),(237,1884348),(238,16040419490),(239,17181958319),(269,16980025497),(304,69827377766429),(305,1896072620949184548),(317,1012660644502643295159494787078),(318,107598235323386771469148165),(321,11953868503918762827780),(322,11953940561512800755716),(323,11953940565911115702276),(333,328798509677674525),(337,179227241021511),(338,179227241136199),(339,1638599),(340,1884359),(342,42207532650866907828063238278021980196),(351,130306759295164),(358,8275530160971079356256599788601372),(359,14942340130748496445506),(360,139100368904345),(363,103366241001621),(364,15302172804),(366,15705260236),(375,128452353245149422426816524),(377,8560284664479895593158),(378,9445872503453977837768),(379,140754468577477),(383,38386973832974677137661972),(384,193520556802127),(388,15302172821),(389,15302361269),(390,9445872506751975653533),(391,1917116),(394,12986944727637813633041),(395,1513254010118275088),(396,1513262256791060496),(404,1008921229187940496),(414,27716730967),(422,139103590645948),(427,1531277205324603421),(433,15827855906080555753498),(476,15436677225),(478,9298154428528259072029),(479,584376917811004681323682136212),(488,4203863354136999295101946025826373445905399814),(489,12913288357932669026334),(493,123160269373598),(494,139652943790238),(503,15301255205),(523,1153027620096680089),(544,1053959424484540444),(555,742854090758614941731433758732),(557,124826092376219787239112746),(559,15906726076),(582,1648378493627318318),(583,1648386740300103726),(584,1648386740300070958),(591,140754603040943),(593,77380624464303882124443856),(597,1585320401456996369),(604,983017480915942727563134345222),(614,1860053724232958002),(619,1540300898059345990),(635,126035128867282860168880164),(644,99135754595085519187116040),(649,1720444884026638398),(650,20771580968945924578469605940329086982),(658,1157564200911634496),(667,14351864145614343290884),(668,14352044320389790793794),(669,14499438098204019703812),(670,14647012050793696116740),(671,119857371897885),(672,14794766178158820032578),(673,14610172612439680614406),(674,15089787958356128956422),(675,3837377677627759034388),(676,765084727195193116863389728804),(677,3481897),(678,3514709),(679,3547417),(680,64878166130775),(683,3252489),(685,3219725),(687,3350797),(688,14351918195407746891782),(689,14462598659850004201478),(690,15532599890317534330915),(691,419244659132234346855631746457575073382406),(692,3088713),(693,3763523139640452431888),(694,3514697),(695,1703885825068828578298268649308164),(696,531481934996873257),(699,3449113),(700,3514649),(701,468407350152544292),(702,16980484314),(703,3416349),(704,3547421),(707,3350817),(708,4686035991408918568989),(709,3547437),(711,1540121),(712,531481933855924260),(713,3547433),(714,3219755),(715,12618707923350741500001),(716,468427691922890781),(717,3350827),(718,3416365),(719,2531629),(720,3481901),(721,3219781),(723,68725651185705),(724,1697925786243924028),(727,50583374045252),(732,40134926082068),(736,4353900011494855540768),(737,3219805),(738,207996898847158477818741964804),(739,3219821),(740,3252549),(741,15052993565896005427204),(743,3252551),(744,117110136406173),(745,257522057164195006273020002312),(746,14499618272979467206722),(747,1026906480504512540),(748,1387164214594281492),(749,33551602663466231138893870),(750,14610298737421724516418),(751,2150173130585465956269840052797468),(752,37726427277001441591243411136820569280427650498564),(753,15053020595190753755202),(754,14647012061241271173124),(760,4353868497292110307353),(761,3449173),(762,32644834507279763912695876),(763,4612172453920414867481),(765,3383639),(766,35666780080896418228256788),(767,210564396335191),(768,14698422429),(770,13904122818233013486354436),(771,462804623993757532755614960456840637448198),(772,125359358812256),(774,56494705102122083274512521021310074900),(775,139103590490276),(777,1445673074249859080),(778,17181958239),(782,3514721),(783,531457744935559187),(785,4353918047336593637412),(786,3449189),(787,3121509),(790,3383655),(791,11806353092076257017881),(793,11363577188362316300313),(794,99516675235989),(797,1711437685778513980),(799,9335106465120168443968),(800,2576128492272046993798200480104454),(801,123706736386201),(802,8117414157133615890445),(805,17046683767),(806,218259903807559),(810,30830265051100522454581254),(811,14093884496543493054526),(813,3121270),(814,2576128492272047016320048250077190),(816,37783433336941040001056809),(819,3383679),(820,4686022494356213784646),(821,16980025496),(830,93091273075476257856364564),(845,869298093987963033),(859,1053962173263609884),(872,14020088505351476314141),(884,12148056213),(895,12617949333),(904,121504558719036),(912,108203214755541697383882799),(913,4612122914324513988633),(921,628941247625155847090751414325),(922,140754468831425),(924,1139539363417989148),(926,1053963823134769180),(928,531481934996774948),(930,1585320401457225760),(932,8449599696438547783828),(934,12885876800),(956,25569321001),(957,13221847205),(958,3416373),(959,3088693),(960,17047535735),(961,8032626523057476888865985815355398),(962,4612235522460093218876),(963,4612235522460361752636),(964,3449141),(965,68725651456053),(966,1153060608667033781),(967,1153060608667295957),(968,2150158270771006118228631549427716),(969,266400692757711390071611127725951829449957268344848388),(970,3416405),(971,3407990),(972,3547457),(973,309517654655852327595355291684),(974,11363487112520337170452),(975,37178453918299658996064292),(976,176473763946516),(977,468410099401359392),(978,1697892797807820832),(979,4353900011494989856800),(980,3416445),(981,3121473),(982,309521885637894506920878243865),(983,983017480915942727563469889542),(984,186930197864468),(985,1697910392007295008),(986,1387164214594281522),(987,1387141674136125481),(988,1441187617638187037),(989,1535760461839237140),(990,14020088513048594579485),(991,8782597818727640525625098340900870),(992,140754468700221),(993,3547445),(994,140754468438125),(995,4237560836367878054555796049979186963991044102),(996,1139540462392541341),(997,15369412773),(998,12987079838376689066016),(999,3088743),(1000,13909376516813151330402),(1001,3449209),(1002,1351829),(1003,16980025369),(1004,16980025492),(1005,139102516584601),(1006,15369470133),(1007,15369412756),(1008,125908377051289),(1009,12986944728738130567197),(1010,139101174407316),(1011,1139527816666587289),(1012,16980025508),(1013,16980418741),(1014,1062975420436349077),(1015,37783433305411993916112928),(1016,37783433282878050713075744),(1017,9445881513402145833161),(1018,2150158270771006118235229424582662),(1019,12617949349),(1020,1540277),(1021,122610177507483),(1022,125906699329684),(1023,1049449226176331828),(1024,8412440461270913384512),(1025,139103724937412),(1026,206716105711717),(1027,3088725),(1028,8117540287063193264261),(1029,139101174407332),(1030,3416421),(1031,1044961021927170212),(1032,139104060407869),(1033,1603338098971279396),(1034,1697886199932551188),(1035,12986944727638283100185),(1036,1711436586065633340),(1037,1711437685778587708),(1038,27918254184),(1039,117110606307485),(1040,23958831208),(1041,17181958375),(1042,19647258416743740181028889),(1043,974888),(1044,20737605736),(1045,16980336797),(1046,1531292598487195668),(1047,1148557006153941152),(1048,4353900032388328095780),(1049,9445746396615218036889),(1050,9445872500153563455641),(1051,140754468700317),(1052,1531277205324406809),(1053,1139541010738348096),(1054,531460494184546336),(1055,30528955996465789566951449),(1056,229253879201812),(1057,25692182716771858810929172),(1058,2810137),(1059,1062977070777934025),(1060,12953460893),(1061,1711436584052031539),(1062,103372455308089273361375305),(1063,4612100396326377136153),(1064,725165861937872960),(1065,1157564206682996820),(1066,25233530921),(1067,53175367128014906097874914103143931910),(1068,2398346974699693801492),(1069,1703893262381393306301675551760390),(1070,1711437685778645052),(1071,140203706245308),(1072,1603340847884836900),(1073,10469957660),(1074,25233973352),(1075,1139541013557887076),(1076,12953460894),(1077,140754468700353),(1078,85768954241052),(1079,129208187396292),(1080,15503401104),(1081,129208187412678),(1082,3080319),(1083,9445872507302671352016),(1084,140754468774108),(1085,17181958379),(1086,3080279),(1087,25234210844),(1088,1040457422299799716),(1089,1153060607593291957),(1090,4612235516962467708969),(1091,38084041293688384998473734),(1092,12953493668),(1093,2080887),(1094,1387177408264028196),(1095,11363577188362316185625),(1096,1139541012484030504),(1097,940942028867007175288410308644),(1098,531457744935731220),(1099,7708197100478522779962659396091940),(1100,1044961021121560709),(1101,3088665),(1102,207260089524244),(1103,57176752332820),(1104,207259619721224),(1105,1008892082800304153),(1106,10920940892388331823109),(1107,468407350152544276),(1108,206716105711689),(1109,1153027620096835617),(1110,10330505466592283009044),(1111,2693517401725944012832),(1112,262470492148165809933201719312),(1113,1531279404348022804),(1114,102762421346442267177754644),(1115,102762421346442267177951261),(1116,1261061226339966996),(1117,13134568225872584286281),(1118,11806208975238779346969),(1119,129757876101284),(1120,10920940901734180749320),(1121,207264116547604),(1122,531481936809074708),(1123,468424944620576788),(1124,59380540940329),(1125,3837359652233596502045),(1126,8523620439),(1127,117110606307481),(1128,328798510952816672),(1129,18135842811238431282331656),(1130,8117540287063193190533),(1131,13208400238163696214089),(1132,37783433354950489835798548),(1133,229254349103124),(1134,56629211340841),(1135,309521886043808464729033637924),(1136,309517654655852345188011106340),(1137,10330559516384881221640),(1138,531460494318862368),(1139,1711436585864364092),(1140,8301994210404001357972),(1141,572025877857574941),(1142,2398346971950310694920),(1143,9372081002112122069045),(1144,13134550210374026240036),(1145,1153060607928795293),(1146,1531274456545533981),(1147,531475339269283869),(1148,9371900821838244323349),(1149,27808430067874119698120724),(1150,3394583748519790002196),(1151,140754468700365),(1152,140203236565190),(1153,207264116547652),(1154,229254349103172),(1155,25233784919),(1156,14093884498194169839678),(1157,12618104424505784590406),(1158,25233776741),(1159,3407976),(1160,563000534983155732),(1161,563017031550206012),(1162,69827377725500),(1163,15033360480),(1164,140200685863069),(1165,9335083942723179036758),(1166,563014831855861820),(1167,3088737),(1168,77379554490087314501664913),(1169,14832853180),(1170,63473212966842433501781209536843579458),(1171,7821991513131512725544),(1172,1947304454500553425822304321011718),(1173,7140254967139149950700523096711237),(1174,2576128491667288936085706539925510),(1175,119859385188508),(1176,206716105695305),(1177,414377898519330841),(1178,29319587364915352776908825),(1179,37783433399995283477897301),(1180,572025879401398364),(1181,4612235508165166727188),(1182,68725181423645),(1183,140754602926299),(1184,3137913),(1185,8302034753246343725209),(1186,186931809394773),(1187,206716105465897),(1188,140754602959067),(1189,4612235522460361695317),(1190,69827377856604),(1191,881506399244266231986502672420),(1192,13909331477518141128740),(1193,17114710111),(1194,13208945181965146710114),(1195,983017480915942727563469815814),(1196,13208400242012188368997),(1197,209464884781157),(1198,153941627314184),(1199,13134568226422340206633),(1200,1053962173263806516),(1201,13134568225872584024105),(1202,119688341966159519812812806),(1203,99516675203221),(1204,124830151204862004619362391),(1205,153933305774087),(1206,1261048030589820948),(1207,1053962173263904832),(1208,17181958255),(1209,1062976521022054601),(1210,15369609417),(1211,1531277205727518740),(1212,128657491853352),(1213,1860053724232704050),(1214,1720444884832141391),(1215,14093884496544901898271),(1216,186922681606164),(1217,141304223744064),(1218,186922681524244),(1219,10920940906132697063449),(1220,193520556695584),(1221,14647165196274395291652),(1222,1531270607986597908),(1223,141304223744096),(1224,99516809379901),(1225,1139514621720789020),(1226,153933775577095),(1227,12987079838376621940768),(1228,10920940906132227260441),(1229,11806353092076257058845),(1230,1333156206390673449),(1231,10330469437794794242065),(1232,172876403707595627457809703618777637322758),(1233,140754468642973),(1234,3837359652233596502041),(1235,1153027620096704561),(1236,1139541008322428956),(1237,22952001623),(1238,1139541009933041716),(1239,10330361344806667583505),(1240,1139541012483932224),(1241,10920940888539705516040),(1242,1053962173800874068),(1243,11806353092076257116185),(1244,1135035763589218428),(1245,89464348029139843910148101),(1246,49851485797597188104150104043042242564),(1247,6085386435092216461833012491976708),(1248,8707894648615839498372),(1249,980472087565787576298069237766),(1250,227057070694470),(1251,4612235510914549817373),(1252,3791507817615253956627998588333557120564887568),(1253,186923151433795),(1254,125906229436548),(1255,8264956585624875040796),(1256,1157550457016320096),(1257,11806208974137992618001),(1258,628911625031406149845175746576),(1259,14020097521898861977660),(1260,1878056575655116805),(1261,11806488200064943906857),(1262,1333122668668723236),(1263,386269332112014665571836854288),(1264,2048768509300306193827614299308036),(1265,140754603040990),(1266,13134568228071808999492),(1267,33551713343930673396203569),(1268,7822122117520706740308),(1269,1603340298196131881),(1270,14094388902452215595102),(1271,4612235522459623399484),(1272,531478086705946644),(1273,77380034168492421826535621),(1274,20771398447068648404935075933347512326),(1275,572025877857533981),(1276,8449581680390435315910),(1277,188025011970135),(1278,106115020071060),(1279,13134644787616005505065),(1280,14093884496544365551703),(1281,812160000954887355151006900232),(1282,2892057),(1283,17114685665),(1284,9445746394417000456352),(1285,562996687027806233),(1286,1540295950659674185),(1287,188023401275465),(1288,59155027327946957275563899344960913417),(1289,954853841182064789),(1290,11363649259700249575429),(1291,11806488217657465602079),(1292,119859720831134),(1293,99135754491495030840434713),(1294,140754468774076),(1295,1261061223924047892),(1296,4353854987591330504724),(1297,139652943790241),(1298,12987079838376689066064),(1299,1153060607526346940),(1300,71335183677954199131848869),(1301,124825944802264998271008838),(1302,38084041293686735731032070),(1303,14093884494345342271579),(1304,103366241001625),(1305,2576170576490284032236265043787782),(1306,139100368904340),(1307,1582216129874555527191914881269764),(1308,1736859),(1309,103366240927781),(1310,1441220604597878832),(1311,2150185509078721673959301611405318),(1312,1703885830812074789711195846787076),(1313,1607853793696514108),(1314,563009334029344860),(1315,53171067135856878937267539567869886470),(1316,12987070831177568067609),(1317,7221082577807133477003678033133604),(1318,21103644591356310488466182758950109190),(1319,6247554155441985049487340235882549),(1320,8377618127575923848265120891322372),(1321,63144577091456966753701091441725644806),(1322,1711436585126092892),(1323,3434420939639543337634424304236807586849013764),(1324,207260089524232),(1325,27716927495),(1326,1053968221517553861),(1327,940942028867007175288410374204),(1328,11806353092076122742801),(1329,1072120151775430226237511245853),(1330,762648444787364987544982028308),(1331,980486293957030778804621639746),(1332,8032775075259351722838073734086716),(1333,1711436583984922653),(1334,1603350193733673001),(1335,118780098020886115820675078),(1336,12987070831177568526368),(1337,106390084249006641368277017),(1338,12148047933),(1339,531481387187494985),(1340,14462814860124271362078),(1341,12618104427804520800329),(1342,563014831117606932),(1343,11806353092076122800153),(1344,208915598762044),(1345,12544240884268099280916),(1346,13909376516813151330374),(1347,25233776681),(1348,17114710209),(1349,1540340481887289431),(1350,139101979771037),(1351,107598382910851808959569961),(1352,17114341551),(1353,982954919004746136508650536964),(1354,881506399096678750456002289700),(1355,1697892796398305309),(1356,4828217514547808713361701567580500581033418758),(1357,454917992216961065),(1358,17114833127),(1359,4353868486297463889937),(1360,980554900165229981190756499462),(1361,311984466277908769503411511302),(1362,176475643224084),(1363,531478088048353309),(1364,114859316620739711664037924),(1365,1697926886896533564),(1366,1711436585125773363),(1367,14020912673430744563765),(1368,314474552895314696800511164452),(1369,17114652865),(1370,563003283292266521),(1371,12987079838376621506589),(1372,486445941139071012),(1373,1711436585059000380),(1374,11363649242107258019859),(1375,140200686092464),(1376,125906699329699),(1377,13221798050),(1378,1062977070777540770),(1379,14020097521897922068509),(1380,1135012663307706397),(1381,37783433305411991768399901),(1382,954846687443263509),(1383,14020088511400132649020),(1384,84628386370172851560062996),(1385,1135012669683114037),(1386,188031454593111),(1387,1711437685778587713),(1388,16980025498),(1389,4612235504315198054420),(1390,12147990681),(1391,14093884496543895527471),(1392,127558718357613),(1393,1392792),(1394,531478086706077725),(1395,12618144968447705669702),(1396,1008905833407086688),(1397,4237314471934450431324449309025285611068719110),(1398,1540248),(1399,16980123800),(1400,1153060608600219836),(1401,140754468479136),(1402,1860051524202979401),(1403,4612122914324849532953),(1404,1327109),(1405,1144042962843959422),(1406,1711498158918041660),(1407,140754468700341),(1408,1139538264443232457),(1409,2182504132656113232056916187480965852777586568394388471814),(1410,1950115816477630500),(1411,139652943814814),(1412,1153060608197271733),(1413,139102986444981),(1414,4686035998007800537148),(1415,8117553784115227164812),(1416,1351812),(1417,25234407476),(1418,1135037413594972284),(1419,119988322805682997972582406),(1420,1892484),(1421,127005740966037),(1422,11806353092076122742809),(1423,8052879221495280078494403244793862),(1424,140754468823228),(1425,14698381469),(1426,129208187396260),(1427,15772123311),(1428,1261061224729354257),(1429,14093884496544902397999),(1430,1153060608600146108),(1431,9335038892980258971788),(1432,1697926886896476220),(1433,13909417055806397538366),(1434,1531274456545304595),(1435,93091273075476257856323604),(1436,138551350501429),(1437,1950094376806195232),(1438,15385147558008749203476),(1439,140754468577468),(1440,10330469449891838107668),(1441,126038670718715002161111076),(1442,14093884498192760496190),(1443,13134824933800324931682),(1444,572025879401398332),(1445,1697914237344882724),(1446,8154415749262129758261),(1447,8486529193584326156325),(1448,103915995856924),(1449,8412670144302153113621),(1450,125356406022196),(1451,4686036000205347209264),(1452,117110941851805),(1453,14020088511400132444189),(1454,954866487243538584),(1455,9335007370533055725720),(1456,117110136389781),(1457,572025878327336989),(1458,11068532868723171999785),(1459,1387141674136051732),(1460,106115020071065),(1461,4353724368359803559961),(1462,531484136570658852),(1463,4237311743859676034839742205316217551051800582),(1464,1143983582973763637),(1465,7919616087),(1466,9298194946623871098933),(1467,14020097521898660306997),(1468,1333105626238591017),(1469,1441220604597878825),(1470,3448950),(1471,572025878662783005),(1472,35667296643781374205567012),(1473,1139541012148289588),(1474,871611341004847081626920353808),(1475,8117540287063193305236),(1476,28991996008),(1477,1697926886896476225),(1478,4686036009553813610561),(1479,572025879132938305),(1480,2576175530366135145066958659330054),(1481,116556219342932),(1482,499737),(1483,1697912591030591561),(1484,13909408037062270689353),(1485,123616244075262640916799494),(1486,140204713017532),(1487,1153060608667254941),(1488,1153060608667295901),(1489,77380587498715247699861532),(1490,9335047913369357680668),(1491,1139539363417915549),(1492,139103590645917),(1493,140204712960220),(1494,125357748199465),(1495,140754468479069),(1496,9372085528807870210174),(1497,1153060607526142109),(1498,16979828890),(1499,99135754550045674891190342),(1500,139103926198485),(1501,140204712886460),(1502,1884279),(1503,9298113881829370470453),(1504,38084668550550232456364038),(1505,9335119974269716103252),(1506,1148548761897353374),(1507,905319193217540233),(1508,11678195856),(1509,14228619421),(1510,1540369619549651041),(1511,1053959424484835392),(1512,1153052362330144913),(1513,13909313446075121041416),(1514,106114550341785),(1515,99135754491495030974652433),(1516,12147916861),(1517,140204712976613),(1518,1585388571379613728),(1519,563003285439946793),(1520,531460494184488992),(1521,4686036009553343717436),(1522,1878056576125411401),(1523,1135006066506440744),(1524,797202012210274340),(1525,138550545227837),(1526,881445952805698014598750609444),(1527,1441187619047546909),(1528,25234817126),(1529,15705219276),(1530,119686534126683053747314694),(1531,980486897386778786308777385990),(1532,127558718496969),(1533,1697921937617641545),(1534,229263006146580),(1535,1134976933408022623),(1536,206716105695273),(1537,64878098964553),(1538,1441187619047702569),(1539,1441187618913329184),(1540,1441187618443567136),(1541,517282369375152203173858713549940847779846),(1542,4353724369459650756637),(1543,9335119983066211582004),(1544,1153060607056126036),(1545,1441187618913255441),(1546,531481385241059369),(1547,980563363679120078405179555900),(1548,9335119975917640982592),(1549,1540295950055694343),(1550,9335106469518751998149),(1551,7379400247656378327068),(1552,846820507485228205111732002844),(1553,11806479210458210877469),(1554,76776124651994073097543806),(1555,15238145581817094758450),(1556,1387144422915194921),(1557,139104127500492),(1558,983017480915942727563067047940),(1559,12618144960201368461385),(1560,1540300899468714051),(1561,99516070297628),(1562,1441205211435089949),(1563,210015244378174),(1564,1333094629981364232),(1565,1333101227386675208),(1566,1585381974309830688),(1567,1441240395807105065),(1568,1040457422299799733),(1569,125908377215140),(1570,12986944727636202749969),(1571,1441205211434917917),(1572,3137640),(1573,269896318663066720822047588356),(1574,129757741752521),(1575,1031427680908771461),(1576,125906699329689),(1577,1387144422915121172),(1578,982954919705794484848919207942),(1579,12618383664177167999028),(1581,1531340431739609141),(1582,14499591243684718878724),(1583,105557411668005),(1584,1139536614571745468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c2f882ad0d5d 0x1ccc00b87050e02 0x1ccc62f87330d92 0x19042f68b84855b) (w 0xda415f45f18a8a 0x2b6427f8501167e 0xf1c34f42bf847a 0x8f437f87d886d3)) (q (w 0x5c15686910c83 0x1cce0ae820c8dff 0xc3a56cc3c70dd9 0x5c576430f88be) (w 0x28c17f86ec970b 0x1bbc5c2823f0d5a 0x1aaa17fc6ff055a 0x28c06a46ff83d2))) (q (q (w 0xaf421c82a4970b 0x3c51b42b7856e 0x317e07580c898b3 0xbfc11e87f905fd) (w 0x318e2a78b8485ff 0x3182632c6530242 0x284c1064c61876e 0x2d7611e8b5c9427)) (q (w 0x1eb261ecc3d0975 0x68a633c4e50452 0x1a7a634c03d0886 0x2b645394c6b961a) (w 0x17ec62b4c6d8dea 0x5c3488c6d0c2e 0x8ec16b820e98af 0x1a9c1148c6a98db)))) (q (q (q (w 0xca635c2ff002e 0x319c6354033814e 0x319e2838251065e 0x18ec5ec80911171) (w 0x188430c854f0f52 0x69c0e446218702 0xc4c32e8c5908d6 0x28c0538a6f0086)) (q (w 0x158c2ab88b901b2 0x26544e581e912ca 0x153c2c585f314fe 0x13d4332865f0f32) (w 0x93412584e50452 0xe0409683eb1312 0x1eac4e941a794e6 0x69c36a822909ea))) (q (q (w 0x315c3108a73078e 0xe0427282ad05fe 0x141c128832f18ce 0x141c128832f18d6) (w 0x18865608634834f 0x2ffc1f3465d841e 0xe0c45c8a05025a 0x1a9c63686c30146)) (q (w 0xbfc62b81a7002e 0x141c128832f055a 0x24410f893a834f 0xe042728211041a) (w 0x3623d5c1a702c6 0x153c53f8195832a 0xe0431d86650f32 0x1b1c2778beb025a))))) (q (q (q (q (w 0xab43d58691034e 0x9442838017065e 0x3c40db825c8f57 0x15d42bb857f0b7a) (w 0x228c36183831172 0x87c11e823b0d4e 0x58c108820d0122 0x69c2838251002e)) (q (w 0x18d4361457f8f56 0x25940b2853c8f57 0x69c4f880971652 0xcc37386e30cea) (w 0x137c329812d0a9e 0xab42bf80170d22 0x27c62838251065e 0x69c4f8819504b5))) (q (q (w 0x194c2a78799025a 0xab42bf869109be 0x9442838017065e 0x94419782ad0d8e) (w 0x1fc20cac57f0a0e 0x1af445181e9071e 0x13943fc821f0476 0x5c35082ff0ed2)) (q (w 0xcbc15681950dde 0x106a0d3c50704a2 0x4a42b1425b8306 0x6540d386d685ff) (w 0x100421b895e832b 0x11bc3138860834f 0x8f436e457f9036 0x259c0af82148c4f)))) (q (q (q (w 0x6c416d892e8fe3 0x142c54284da925f 0x142e53b84390542 0x29d24f8c37909e9) (w 0x8ac3de4a058f96 0x29ce11e84fe8f7b 0xe3453ac27f0665 0x1f2c58d8210950b)) (q (w 0x24861aa89209637 0xa72594c3ab09f9 0x934494429d85ee 0x315e11d87dc97ff) (w 0x274c31989a1111d 0x7c2f249a18f86 0x274c01b861298cf 0x1e644d046138252))) (q (q (w 0x270e08d89c29343 0xc0c18383050cd1 0x116022808c860f 0x20da046c3070e6d) (w 0x89c35b4307875e 0x140459f847b0736 0xe6c35b4c6b89fe 0x11e41cd82dc98db)) (q (w 0x8f427f8501167e 0x87c1838c6a98df 0xbfe08d82fe98d7 0x68403bc02d00ed) (w 0x31ce3e5841a98e3 0x164263ac0a3113d 0x194c26f4c7782e6 0x13ac276860c98f3)))))) (q (q (q (q (q (w 0xf3c0e78b6e89d7 0x1e64484850f04ae 0x137c32386530cce 0x18ec1bc838b09ca) (w 0x95c0e783d08c1b 0x1e640ca83df0c1a 0x143c32487a90ca6 0xf4627286470cce)) (q (w 0x3032306c1211709 0x1fc41064b858242 0x49412e47f1841e 0x6841578040981b) (w 0x2b407685af0696 0x194c2c986470bf6 0x1812157c55709ba 0x934125816f02f6))) (q (q (w 0x80c0fc81f70412 0x31ee11180af0f86 0x27463ec1f90405 0x9e17c802698ff) (w 0x2a9a58ac47d1629 0x8ac5ad4c818042 0x235e26c88d696b7 0x29ea32ac02f0ca9)) (q (w 0x8fc5974c8389b2 0x24860a88920965f 0xd25b6c4d116d9 0x133c5f140358982) (w 0x30464d18c1097c7 0x2bd244ac0211129 0x88c4124c8589b2 0x21661108858904b)))) (q (q (q (w 0x1622139c27313c1 0x8430f49e18462 0x1ce0398c588c3f 0x23da62cc52d18dd) (w 0x134c5b548f78042 0x2e160108b8496d7 0x2a62275c4e509d5 0x8a45b74a998446)) (q (w 0xc0618085f096df 0x2c22071c1cd01c5 0xb403945f18a5e 0x2abe1178aae80e7) (w 0x23d2584c43d1701 0x7945b74c87871e 0x1f1e11787c696df 0x16ba644c2d10d55))) (q (q (w 0x2f1c1614c8b84fe 0x319663284de991b 0x94647c1590015 0x45408d80ff0c0a) (w 0x227644e84de9923 0x8ec536865d0d45 0x1ea43de868d101a 0x1a3c54384e50c92)) (q (w 0x250c3974c938d4e 0x325e0178428992b 0x139464ccadd0d85 0xf041508c949937) (w 0x101c244850d084a 0xcdc1b8837b0fea 0x4943b082af1302 0x2fbc3dc824d022a))))) (q (q (q (q (w 0x18b421d819503d2 0x25f43ca86530f32 0x1a2438e86470cce 0x2a1c32487a90f7a) (w 0x1ef43448783099e 0x1ea4323866712fa 0x194c3cc89db0c92 0xcda64ac4cf150e)) (q (w 0x28cc3b0838d055e 0x2fbc3dc824d024a 0x325c3a3878303d2 0x132426384e5184e) (w 0x191c316843b192a 0x1e644ed86490f2a 0x309e2678a870ca6 0x2dec603824d18e1))) (q (q (w 0xf7c56e86c303d2 0x31c626789db032a 0x31c264ac0770345 0x164c323866712fa) (w 0x326c26786530f32 0x309e543843b184e 0x83a638c2291931 0x87c56082290f56)) (q (w 0x309c1138c709933 0x31c647586dc984f 0x30ca64dcad70db1 0x309e6498c2718e2) (w 0x30ce21c84330e55 0x2e36267843f1719 0x1a345c68c570d45 0x31c6353868f11d6)))) (q (q (q (w 0x934649c0770335 0x7a45bd8c0713b6 0x32762c987990452 0x82c0b18c9f98f2) (w 0x1cfc35f80b70476 0x133c0ca83df171a 0x21725c6cc7111d6 0x32743d481630332)) (q (w 0x1b0443f86530c92 0x2e3464c8add0d6a 0x133c0ca83df11d6 0x5cc4ee419998e2) (w 0x32663298593171b 0x328621f8c9d89ba 0x328e05d81850421 0x133c58d8ca10edd))) (q (q (w 0x66663881990ee6 0x2d44355865d1935 0x2c6e11d881e8cbb 0x2d5a51ac0c51469) (w 0x18b446b4b5783d2 0x32960b5879098e3 0x164c3df8c9504b9 0x3256125824d0f32)) (q (w 0x22fc20c818f1585 0x2f41a24ca7888e 0x30360f78c0c9953 0x21e2654c2971951) (w 0x2f446a4cab8a5a 0x2356654800a817b 0xd1a558c46f1561 0x2d4440f4cad86c2))))))) (q (q (q (q (q (q (w 0x31c588481f8d56 0x255a063c20f041a 0x255e58f8b17012a 0x255a588c0210559) (w 0x11fc20c4957844a 0x32be1958b14962f 0x15862b085e70631 0x2ac2658c229180d)) (q (w 0x8ec3fe4cb382fa 0x11cc23585e2996b 0x32e604b8006996f 0x18ec54082eb0bbd) (w 0xdd465b4cbb90ba 0xbac1b089e6997b 0x2ed24f3c85d0c76 0xe7c4b0410f821e))) (q (q (w 0x2cfc27f850108f2 0x330624089b4997f 0xc1a661c16f0de5 0xf045ee4cc58a5a) (w 0x27e462082a897bb 0x28c3d08258998f 0x332611e85048f43 0x332e1f48745062d)) (q (w 0x191a209c4cb0825 0x23ac3534a2b9456 0x333e11d86ba999b 0x1394237843d0f0d) (w 0x1ea456b86dc99a3 0x309c0cc84df0c92 0x66436e4cd3899e 0x1b3266ac757184e)))) (q (q (q (w 0xd2a66bc43f087a 0x2c0c1004cd98546 0x196c40d4b039536 0x11bc3c34cdb899e) (w 0x133c669808719bb 0x33541148cd509ca 0x325664a8b8899a7 0x5f436e81e9087e)) (q (w 0x1d1c38e86890dea 0x337e26783df19b6 0x216e104885b0401 0x334c5f58cd319bd) (w 0x666613819899a7 0x2e42613c4cf1929 0x1b6439f87190d0a 0x1b640cc86f1044a))) (q (q (w 0x2e46669876f0ea6 0x94400b81950d39 0x2e4464ac4cf0a0e 0x137442086489723) (w 0x1a3a420c43d04f2 0x1a6434a866f0f7e 0x33143468c7919a7 0x2e4464a8c590d22)) (q (w 0x2bc4204cdf899e 0x338e2678c9c99c3 0x1b32672ccd70d8e 0x2bc420820902ee) (w 0x137432987c319ca 0x210611384cf19ae 0x2e845918b2d181d 0x1ab429683af047e))))) (q (q (q (q (w 0x11945d086b299cb 0x80454a8ab904f2 0x1f0c64a852d02fa 0x1374324880d0ca6) (w 0x339411084cf19ae 0x338a420cc951082 0x338e10d86c716aa 0x8243cbc77d0f2d)) (q (w 0x338c057822307de 0x17945fb4ce3899e 0x2e843558671184e 0x9bc55c897d08ca) (w 0x80454a80b10992 0x199c3e1880d0412 0x137432386530c92 0x20d25fbc4cf07be))) (q (q (w 0x8845fb48358a5a 0xfbc41a86ab087e 0x21046718ce50a5a 0x32545c88cdf0436) (w 0x2e8459688669083 0x14b41d7823f1646 0x1b643df8c7897ef 0x1cfc3788bf70d7e)) (q (w 0x133c42086850e32 0x32545c88cdf0436 0x1b4c53186529083 0x1bac267808709ba) (w 0x21045c8869d0436 0x2cb46608ba094c7 0x1ae411f8b2310a6 0x2e444208a63174a)))) (q (q (q (w 0xf42420cc9507be 0x298e26f83d1899e 0x326c36e4b2d844a 0x2e46267865b0332) (w 0xf425fbcb5509b9 0x19d43718bf717d6 0x21045c886f50dce 0x89466d43d1899e)) (q (w 0x194c3cc80df0dba 0x133c42083d109be 0x1dbc59683d09723 0x2e4434287190e7e) (w 0x4da1e8c4cf1082 0x25fa39fc8bb0372 0x291c12c82010992 0x1f0c669822102fa))) (q (q (w 0x191c32986670f32 0x1a8c62c869109be 0x32541ef866f0d32 0x22ee1e884cf1082) (w 0x9e445980ed0b5d 0x2e463cc8bee965b 0x11e46364bf78ca6 0x309e27f8b3f0a02)) (q (w 0x14b41688c05043e 0x10542328ba098db 0x20d4372827902e6 0x10fc5fb8c6d0d5a) (w 0x192440686530f32 0x2b44c64c6d8a5a 0x155c15a803f0ac2 0x1cfc0f28bf50ad6)))))) (q (q (q (q (q (w 0x4640928279087a 0x1e541ef8b2d0ce6 0x28ca2b5cc37101a 0x19cc36586d51916) (w 0xdc41fe83c10a22 0x20cc1aa832103ca 0x49408c856b0d9a 0x89c12b8259022a)) (q (w 0x19242968c37099e 0x194c3cc86470cce 0x15ae63686510ada 0x31b42b58c890d8d) (w 0x1cfe057879c8ad7 0x13240fb897f0c09 0x79410482010162 0x96403e8c7f02fa))) (q (q (w 0x37c11084cf04ae 0x199c3cc87c30ad6 0x325426f86470ca6 0x22ec1e884cf1082) (w 0xb4406f86f08ad7 0x194c3cc8b910d7e 0x15ac36c84cf09be 0xf4642083d11176)) (q (w 0x13722b5c2230de9 0x2104267843f17ee 0xf4436983d10ea6 0x21045ab87568c0b) (w 0x1baa3cec3d10ea6 0x1a7442080df05a2 0x194c3cc86050d72 0x1d4c267843f09ba)))) (q (q (q (w 0xf44369879d07a2 0x2443d8841e8c0b 0x1e760d181630426 0x25cc07f818500b1) (w 0x1a5c3528635117e 0x10c4221843b04b6 0x11941b880710f3a 0x18ec08a80771252)) (q (w 0x1e543d48c0710ba 0x194c32487990b26 0x32541ef823b09be 0x1a6433784cf0c0a) (w 0x934666868d0d4e 0x327a02cc1e90496 0xf7c02c869102de 0x1a9c34c84cf192a))) (q (q (w 0x5ac4464059999a 0x115a31ac53d0bca 0x1d431a800302f6 0x32dc3fa85dd0b36) (w 0x31fc42e8a8104ba 0x1f0c2c587a916de 0x19241bc838b0f32 0x133c26f89150ca6)) (q (w 0x166e0bd820880eb 0x210631a879d8162 0x1a9c53180590d1d 0x1a6434a866f099e) (w 0x1a341b888f680b3 0xafc34883071956 0x1643028c950a5a 0xafe1cd8caa80b3))))) (q (q (q (q (w 0x13fa45dc2290d4d 0x87c45d847d0a5a 0x1663028c9500b2 0x161433cc6790ba9) (w 0x7944bf81331252 0x95c12c8a8103da 0xe2c33387990f52 0x191c329864906f2)) (q (w 0x133c26f88eb122a 0x324c604458589ca 0x1b2c4c281ff03d2 0x93464a83df12f6) (w 0x194c2c987990496 0x199c4be86490f2a 0x24a626784df0c8e 0x19cc2c381331811))) (q (q (w 0x24a403a8cb700b6 0x92c1268c9507be 0x1e6448a837911d6 0x191c333897d0ca6) (w 0x19243d4885d09ca 0x68202dc4cf09be 0x250c1e089250876 0x7a4603814700ee)) (q (w 0xf7c36386e30d5a 0x164c3cc824b049a 0x191c333897d0ca6 0x19722c3c4cf09be) (w 0xdc447585870332 0x139448a838b06f2 0x137c32487a91502 0x16464a805b099e)))) (q (q (q (w 0x191c333897c80b7 0x139426784df0b0a 0x32541ef805b0b0f 0x1d432e86c680b7) (w 0x1924126824b0f52 0x19cc36584df0b0a 0x1d626783df0d9e 0x2cc3e384430e1d)) (q (w 0x1f0c2c987a90346 0xde41c580770bf6 0x20f432386530c92 0x133c04684df122a) (w 0x92c12681e909ca 0x110c0d0458582de 0x1dc2c981990dca 0x23426f883d0ca6))) (q (q (w 0x9340f484e5099e 0x16c03a85850496 0xf7c2c38c9507be 0x1bd202dc8eb192a) (w 0x93466a80771872 0x1e642c989db04ae 0xf7c26f883d0ca6 0x7a43a384cf192a)) (q (w 0x1bd203ac05b0dba 0x1d432987bf19aa 0x1c743a384cf09be 0x16e02d86dd0d12) (w 0x325429683070d55 0x276c5ff407580b6 0x1e646038071180a 0x21fc0ec865303ea)))))))) (q (q (q (q (q (q (q (w 0x12d425f86b50ce2 0x14b41908835089a 0x32541ef825108fa 0x1d402d80590c0a) (w 0x181423e8ba080e3 0x23602d8c950a5a 0x86c0d1816f19c9 0x276c12b824d00ee)) (q (w 0x234432987990b26 0x1ad4359887f0886 0x32541ef81e9011a 0x1c403a805b00b2) (w 0x8f447b86c680e3 0x11f465584ff06e2 0x16c3028c950a5a 0xf74490407580e2))) (q (q (w 0x12d40ec81f500ce 0xafc190844d097e 0x16402d847d0a5a 0x9442838c950c0a) (w 0x236514841a80ef 0x1e0c37682af118d 0x1b9c33a81e90536 0x1e6460688f70dca)) (q (w 0xee411e84dd0ca6 0x32ac17a84ff06e2 0x1dc03a8071099e 0x181402d852d08fa) (w 0x8a436e405b992a 0x6542968c6a80e3 0x1eac3fe4075899e 0x2c5203bc44d04b6)))) (q (q (q (w 0x1de36180771646 0x1dc3978443130d 0x194c2c9822903d2 0x133c03a821f09be) (w 0x137c329854f0c1a 0x2fac03a8071099e 0x8ac2b5407580ea 0x76659189608333)) (q (w 0x137c329854f1681 0x133c21f8740855f 0x10fc63b42bf82e6 0xafe15f86dc8ad7) (w 0x1d411485858ede 0x133c662819480eb 0x14b4613458780ea 0x133c0ca80750b0e))) (q (q (w 0x194c2a7860d043e 0x65203ac4cf09be 0x2cea2c3c4cf18b2 0x137c329812100ea) (w 0x31ec363465d899e 0x97406d80790cba 0x1e6409080a304b2 0x133c26f86530a9e)) (q (w 0x223a32ec58700ea 0x2684356474182de 0xc1c35a86b10ce2 0x1d42c3852d0cba) (w 0x133c0ca84df0ca6 0x137c3298799180a 0xfba3c1c075099e 0x1b1c1d7888f1956))))) (q (q (q (q (w 0x161c32e87830d56 0x137c32987c3032a 0x304a2c3c075099e 0x319232ec9651386) (w 0x9cc2084783899e 0x35c00a82848f8f 0x25ac4e185c90b72 0x21723fec24b0a9e)) (q (w 0x1b3c365891513ea 0x265460381ed0dba 0x194c2a7879904ba 0x133c26f86490f52) (w 0x92c126858700ea 0x59422c81a8906b 0x11d20d4c1cb038e 0x6a60d484530ad6))) (q (q (w 0x26040d4807301ad 0x199c27586070a1a 0x194c2c5854f0c8e 0x133c26f86490f2a) (w 0x1dba039c5950b8e 0x31a421f872f00ee 0x34c53781650342 0x1b7417f823b00e6)) (q (w 0xf7c34486c30e3a 0x137c3298593032a 0x1e0c267858700ea 0x954094824b049a) (w 0x66c6484073906a 0x29c069821302c6 0x272411d8091012e 0xdc41bc838b13be)))) (q (q (q (w 0x153c03989151502 0x1ea43ca86530b26 0x1d426784df0c92 0x4a4125824d0f06) (w 0x1d1a039c83504aa 0x1cc03bc97d09ca 0x137c32386670b0e 0x319c4474073899e)) (q (w 0x97403c88e28353 0x7c0d48a571386 0x223c319833903ee 0x1a2437a871d0152) (w 0x194c2a787c30f32 0x1dc03a86490f2a 0x137c32386670b0e 0x1ff436341c7899e))) (q (q (w 0x115419c84cd0352 0x25ac4e489c31576 0x194c2a787c3130a 0x199c2c380770f2a) (w 0x1ea442e84e50c8e 0xde426784df0c92 0x71c03a89150716 0x72e094824d0496)) (q (w 0x19d43718545196d 0x20d409481cb0152 0x191c333858700ee 0x137c32487a910ba) (w 0x1d448a8379099e 0x9341258073038e 0x7a4648821280e7 0x24404b80a70476)))))) (q (q (q (q (q (w 0x73c22989c913be 0x143c1b883790716 0x153c272891510ba 0x1dc32487a90f2a) (w 0x1f432386670b0e 0x96408d812104ae 0x137c329879900e6 0x1b720e5c075099e)) (q (w 0x161c0e5825583d2 0x194c3cc807304ae 0x72e03a84cf09be 0x2a433a86e316dd) (w 0xe2c0e784531392 0x245442e850f06f2 0x1ea43ca854f09ca 0x199c2c380770c92))) (q (q (w 0x46c12b807d0c8e 0x194c3cc807304b2 0x72c03a84cf09be 0x1dc0f281c680ef) (w 0x95c12c811b0396 0x1d4329879900e6 0x27c2039c4cf09be 0x2654443407589d2)) (q (w 0xb9c2a040778a9e 0x13e448289cb09ce 0x1ea403a879509ea 0x212c0ad879080fb) (w 0xde41b141c780ea 0x34406741cb89d2 0xe3c05188da819f 0x221c33c85b086c7)))) (q (q (q (w 0x28ec0e44453849e 0x1440e4c215034a 0x116629c855908ab 0x1b7c36b85270a31) (w 0x177429e815903ba 0x2a0466782150e2a 0x13362698b7288eb 0x1d404b80a708e9)) (q (w 0x111223ac38b0702 0x11bc0dc815b04f6 0x1344473808f0672 0x194426f84c50986) (w 0x15cc2ba85790f2a 0x18c423a80d5113e 0x85416785e3034a 0x2a0403a8ccf0e2a))) (q (q (w 0x41408484cd0716 0x1d41c5845300c2 0x440e3408f9502 0x9bc06c80d5166a) (w 0x240c030854f0f2a 0x114c32386530c92 0x11cc0dc81b309be 0x13d427c84c1098e)) (q (w 0x23e03a8a81011e 0x124431b855b08a9 0x8540d2845908b6 0x6ce2b2879082b7) (w 0x6940ad846b0372 0xba40e4415b842a 0x56c1c584730666 0x4404880970e2a))))) (q (q (q (q (w 0x4240e580d901aa 0x130c26884d3020a 0x221c11d84c50982 0x1f4c4ca887f09be) (w 0x198c2a7858b0be6 0x23c32c86650cbe 0x23e03981ed03d2 0x4164ca847501a9)) (q (w 0x85438a81a50365 0x23b406a8197012e 0x11cc11d81050066 0x1d4540899510fe) (w 0x15dc3e984f309ea 0x130426184d30f52 0x1e8c2dd85bd098a 0x1cc047825d107a))) (q (q (w 0x54159898a811f 0x1c5406d83390bba 0x25e540807508ea 0x70442181651971) (w 0x157c2e48051050a 0x1d42ce8cb70bba 0x13cc23784731502 0x16ec3d4883d0982)) (q (w 0x16f42bb803311a2 0x11bc04b871504ba 0x15dc27984f508e6 0x130426987950f52) (w 0x20f43d185bb0b7a 0x17c0e681d104ba 0xce039808f00c6 0x29c2047c47309f1)))) (q (q (q (w 0x153c30e89951782 0x146a04bc6650cc6 0x282c019410595aa 0x56e23081b08067) (w 0x313a047c38b011d 0x333c2c741978182 0x13320d9c0330242 0x1ac42ea861107a6)) (q (w 0x2a04047858f0476 0x137c32487a900ea 0x48403981b309a6 0x8a4019812d0236) (w 0x6ce1b687fa8067 0x85a0e3c2170a36 0x72e11d81c99472 0xee269803b068d))) (q (q (w 0x13042fe427b8e6e 0x8ac051838f15b6 0xcbc39b81cb0d6a 0xce01983050606) (w 0x72e28d83c10999 0x16ec30c8c4514fd 0x221c12785b500fa 0x1f61c0812d00e6)) (q (w 0x20f42dd87a9159d 0x186a159c12d14fe 0x25c5388acf16fa 0x73403e805d0212) (w 0x17609680730566 0x1f618183470e6d 0x29b40b98b050c55 0x4045104097886e))))))) (q (q (q (q (q (q (w 0xba64a4832c8567 0x1bb21e9c0750f21 0xf6406744378066 0x352067c5270a36) (w 0x42415944458202 0x2cc422896a8567 0x1f6182807c8167 0x1b9c2778beb00b9)) (q (w 0xcc06786ef0cea 0x2a4010851480bb 0x1a0c38b873b044a 0x167c447445395ee) (w 0x1d6a22ac16f16ca 0x10de067843715ee 0x115408d81291459 0x1156054807310b2))) (q (q (w 0x15342d080190381 0x223c2af85ad0b56 0x184c0b78455196e 0x213c1c783790152) (w 0x221c0e681d1044a 0x89403980198c26 0xacc34187170e76 0x10dc36b80210152)) (q (w 0x176067805d15ee 0x10de088836d07b5 0x2c8c57d4455843a 0x116e039876288b3) (w 0x1a2c00c446180ba 0x13bc477871f0e96 0x94436f80210566 0x17401986f70152)))) (q (q (q (w 0x85200cc46100e6 0x19ac3b0403382b6 0x176376801901a2 0x118636183ad0ed1) (w 0x146449f849505b9 0x91c2908a8d1776 0x12462408b2888eb 0x1dcc36e843b0aa1)) (q (w 0x146c28c83c1092e 0xca262c4d30a4e 0x64361851f0476 0x153c30684cd0782) (w 0x6437a887d0ca6 0x91c479403380ba 0x14561b5832c89d7 0x2cfc27f845d05b9))) (q (q (w 0x150628c8501127e 0x148c27e845d181d 0x153628c8949075e 0x17401985210395) (w 0x17600c87608067 0x146a2acc48712a5 0xe0c463456597ba 0x2a8c471456b8146)) (q (w 0x7342a784450ae7 0x8415745758ca6 0xe541b084cc855f 0x73412e812d072b) (w 0x6a42d9860b049e 0x1f0c3ca83391302 0x2a9432986491186 0x1a2403984df112a))))) (q (q (q (q (w 0x6401082b30e3a 0xabc02e80330152 0xabe01980a901d6 0x194c0e6854f0ae5) (w 0x1a2403984df16d6 0xacc09080190e8e 0x1b0c02e80a90042 0xcc12882af15a6)) (q (w 0x15d412e405d8032 0x8403984df154a 0x8444e42af8152 0x15ce01980a90567) (w 0x15cc090810f0d75 0xea02ec05d01a2 0x2cc1578303060a 0x15ea087c0210152))) (q (q (w 0x182c1ca45759572 0x316c19c89810352 0x192446187c30f2a 0x94c44a84df0ca6) (w 0x2cc2b98121025a 0x6419780d100ba 0xce01980a90042 0x17617b84830831)) (q (w 0x1d2c345812d055d 0x116a059c0730066 0x2cc4c741a98066 0x1cc01980190eee) (w 0x643eb87768167 0x21f2129c03300e6 0xdc419b87950c92 0xcc3bb81a90a02)))) (q (q (q (w 0x2cc11f80730032 0x2a400c87770d8a 0xcc03982530dee 0x64090810e8033) (w 0x1cc01982530dee 0x8fc27f40198352 0x665ca80188067 0x2ce047807516dd)) (q (w 0x43e3cc87a904ae 0x13040d4cb7d0b79 0x6409687ad04b2 0x95c08d80b284a7) (w 0x19243cc87a904b2 0x19c435a887f0ca6 0x2ce00c823b0d62 0x163c059823b0d85))) (q (q (w 0x17ec50786ec8167 0xbde293851a855f 0x33c12984530ddd 0x13143b040cf8166) (w 0x94c49a876884a7 0x6405980cf0dea 0x2cc2918c6e8167 0x94e23a80b2819f)) (q (w 0x21fa1cac47910cd 0x94c229c8a30f4a 0x2ca067c019019e 0x94e06786ad0a9a) (w 0x33c35688370165 0x9642df861d0aca 0x6412986ef025a 0x33e0598521019e)))))) (q (q (q (q (q (w 0x2ca129c37f1505 0x2e8c447445b860e 0x194c46187c306e2 0x33c05480b310fe) (w 0x8fc2a040cf88b6 0x33c22980b308b7 0x2ce05985210032 0x1e82067c01911c9)) (q (w 0x2ce05981210032 0x20b2229c43b0dad 0x1f3c27044c58146 0x15960ef806e8a9b) (w 0x2a2a2b9c12d019d 0xdac1ee45778bf6 0x192408d810e8b0f 0x6426f80cf0ca6))) (q (q (w 0x2cc38f874b0d16 0x43e059888b00e6 0x263c09084eb0d89 0x1cc2b980cf0ed6) (w 0x43c3bb864b0166 0xc1a067c0730166 0x645c286c5131e 0x15cc3b5810f0eee)) (q (w 0x2cc06786f70042 0x1f1a00ccb9500e6 0x1ce1bf83730662 0x1ab2059c30d09fd) (w 0x2a4a067c2270442 0x25431a410f8302 0xdd43f7430d8406 0x223458f84c90bba)))) (q (q (q (w 0xc321b9c12d0452 0x13a4534430d8bca 0x18541a344eb8bba 0x297458b45738bf6) (w 0x167600c86d28b1f 0x1aea2cfc3a1161d 0xdd465245ad9842 0xf9c1b980a5012a)) (q (w 0x4b408484450e8a 0x18744db8a81110e 0x1e643e1854f0f52 0x192432881ed03ca) (w 0x8426f883d0ca6 0x2c7a1b9c12d0452 0x235a222c30d02f6 0x3622a6c4d10a9a))) (q (q (w 0x10e421445b38202 0x1b222dac4d30542 0x224a2dfc70702e6 0x1cc5f245c788de) (w 0x192404e80b1101a 0x9e421e84e10a8e 0x2d6c26f45f38042 0x16ec2de87a90fa6)) (q (w 0x29244c48bc08bfb 0x19442a7861d132a 0x7341c489150ca6 0x17f453f81ed025a) (w 0x42403b46078456 0x2d6c4e38665060a 0x7b430384df0982 0x7341c48915025a))))) (q (q (q (q (w 0x1de11585fd14fe 0x1e12303c43d0af5 0x734519460d8712 0x1372289c50d0a26) (w 0x1dfc104461191ce 0x211c23b8bce8c27 0x234a30ac6fb12ea 0x1f0c5574619807a)) (q (w 0x186e32487a90ca6 0x18c632487a91031 0x1f0c31284130401 0x11bc40d86650cbe) (w 0x18ce21988308827 0x18de093822704b9 0x2a0427c83850bb9 0x19ae0b1880a8cc7))) (q (q (w 0x1a3233cc16f0d22 0x194c3cc86370ba2 0x1a4c64a885503d2 0x1a3c0b786910cf2) (w 0x19e6353816307be 0x259202cc0590d39 0x20f433c81ed0972 0x88c0938b7f1336)) (q (w 0x1f0c3cc8697099e 0x19bc34c88750ca6 0x802373c6a10d2a 0x119433c843d1572) (w 0x8fc1a685050d46 0x194c3e186970d4e 0x21d4373868d0442 0xf8412e46798d42)))) (q (q (q (w 0x133c5408b6f124a 0xdd41c284e5142e 0x199c33c89150e6f 0x1ea432987990c8e) (w 0x1a6443a82210c92 0x19e635086950cde 0xdc41da89150d4d 0x1b9c34682210cf2)) (q (w 0x2344347467980b2 0x1cda373c227024e 0x192433387990f52 0x133c26f86470ca6) (w 0x19bc1148737922a 0x108c35086990d2a 0x28d4373868c8e8f 0x1a4434b86a100b2))) (q (q (w 0x1d1c35384230cf2 0x1b9e23c8bf28cf3 0x1e0e282874b8902 0xda41f347a180b2) (w 0xdc41da868d024e 0x21d4328861d0f42 0x211a1b4c6a100b2 0x13cc35184650892)) (q (w 0x8a432487a90c62 0xda435384e509be 0xda602c8679099e 0xda43a3823d0d4d) (w 0x1954573869e86d3 0x88450b8a6113b6 0x191c32985fb0f32 0x1a8421184cf10ea))))))))) (q (q (q (q (q (q (q (q (w 0xda434886790556 0x4342c343698d1e 0x143c4f382568c63 0x199c3cc87a91212) (w 0x133c32386530c92 0x132c525467989ca 0x1d1e10482010122 0x17aa3d0c42303b5)) (q (w 0x119c27847a58b92 0x8ec357446789ce 0x1f3e588870c8f5b 0x1aba30cc16f0c31) (w 0xc5c1f247d79832 0xa5c1a243e58bd2 0x132c46f40c38186 0x1aba2f4c79b0f3e))) (q (q (w 0x87c10480a1047e 0x1e3c24886e68f37 0x1c2446487068923 0x148c57f46e78d92) (w 0x1e7e11085d88f1f 0x1fbe26e86530f86 0x1fee01084d30dd9 0x1e42144c28905b9)) (q (w 0x13820b2c16502e2 0x1d42ee41718042 0x196c3feca81011e 0x82463f80b10c6a) (w 0x8433b86fd0df2 0x1c0232dc4ef1672 0x103a405c0cb0752 0x186c26e4819948a)))) (q (q (q (w 0x10fc010870b105b 0x132c4b884249063 0x1f0c323862d0402 0x2ce401084e10ca6) (w 0xa9c48087090542 0x149c41986fb0e06 0xf7c428870b1016 0xd844f68462884b)) (q (w 0x2c52e81af0c76 0x11941a880c3068a 0x2174380835f0122 0x2ce432d8cbb0412) (w 0x192433387c30f52 0x139426e86470ca6 0x1bf437c84250e1a 0x1c2c405802101d6))) (q (q (w 0x30e418870707be 0x1096527865b0e01 0x249442383790e01 0x217454082eb08ca) (w 0x1e24333865f0c76 0x8437c84250b4a 0x250c1e0870906aa 0x20cc293870d09ca)) (q (w 0x1c2c1ef88511016 0x10c4221843b0df6 0x2ce441887070186 0xf4e63f83d28187) (w 0x30e349816f0185 0x2662212c09518f9 0xa3c474465b82de 0x194c2c9865a9017))))) (q (q (q (q (w 0x202c37d844302e2 0x2ce40b782090122 0x1c0406188310e0e 0x10c422186148cb7) (w 0x196c3be864902e2 0x196e41887070e02 0x194c3e18b390e81 0x84061865b09be)) (q (w 0x1bec221819e8187 0x1e442328011189a 0x13240fb81f909e6 0x1ea410082091502) (w 0xe141ba87c30b26 0x137c2d386530c92 0x8433b86fd0df2 0x1c145ef870102de))) (q (q (w 0x20c4383870b1672 0x2c6c37040c38186 0x124c25b465b8186 0x2040d1480b8896) (w 0x206095803707d6 0x4ae0dd81bf18d1 0x11bc0dfcc570e0d 0x20c638580c30dc2)) (q (w 0x1e4a41ac74d1295 0x29c65a8707087e 0x236c59a83330122 0x137c3248795101a) (w 0x20d426084e709d2 0x19dc37e86f90d26 0x1c041c080c30dc2 0x29e418870b0cb6)))) (q (q (q (w 0x3004324880d13fd 0x1bf621f8a450982 0x197c3128b470415 0x2dc11d86fd09e2) (w 0x291406186e1014e 0x1c041c08831087e 0x1b840df870b0cb6 0x1ea444b40a78186)) (q (w 0x159c16640c3901a 0x12ac2898aeb0a8a 0x20f43a287cd0496 0xf1c50b812d136e) (w 0x191c33380190042 0x1ea432987c30f32 0x21d4328861d0c92 0xb362968c10837f))) (q (q (w 0x159c06d80791079 0x144e01080a10242 0x1c6c3a181bf0ebd 0x43c58f41bf8d0e) (w 0xd84286848d0c72 0x245455d846d0bbe 0xb343b984e516ee 0x144c36081bf0ece)) (q (w 0x843a1871b0d0e 0x153c32386670032 0x1f0c21286490f52 0x92c12688750ca6) (w 0x1a1c4ab86da821f 0x6e441e41bf8e36 0x1d0c34381bf1386 0x7b441e41bf8042)))))) (q (q (q (q (q (w 0x1a1c58f89651386 0x92c01087430e36 0xb3643a86530f86 0xb32289c3490ebd) (w 0x1f0c3d48b77037e 0x92c43a86530c92 0x6fc33c84de837f 0x36a0dfc0210e36)) (q (w 0x1f0c2a782090026 0x194c126824b03ee 0x21d45c28895107a 0x4e09080a10042) (w 0x2dd4166c46f0bd1 0x13bc12886f3169e 0x171a32dc76d087e 0x1ee42dd880d0f52))) (q (q (w 0x1bf6115843f02e6 0x197c3e98bbd09b9 0x224a3c9c76d087e 0x11bc0b988e71042) (w 0x1db421f822b0f26 0x20340b985c68f27 0x32f427948318f52 0x11fc16e483589ea)) (q (w 0x132c101484388ee 0x213e1178772908b 0x2dc3aa80190d49 0x1e4c36d4851818a) (w 0x49c111825c90b3 0x1bcc0b786da90cf 0x145628a851a9117 0x1dca449cb0d0ebd)))) (q (q (q (w 0x1b6c56085210f26 0x28c4014800b0d82 0x1a94384820d041e 0x243a44bc7090032) (w 0x1db244ec43f1062 0x311a468c89d0f96 0x214446d86c10b76 0xe0446882110122)) (q (w 0x1c2436d85210ee6 0x308a2ddc897043e 0x26da44bc0770bfa 0x14843b980770bfa) (w 0x84410f80bf0d4a 0x1de58d86c1041a 0x14843b987cb0f25 0x2c6c36086db00ee))) (q (q (w 0x1de38485bb0eaa 0x1d5453e84c11275 0x1f2c1088091017e 0x1b6c1c4822b0f26) (w 0x23422ddc7730e12 0x2dc36d82110452 0x1dcc38485bb0d82 0x225c58d86c08b77)) (q (w 0x1a9400c87550f27 0x16ee38487730b76 0xee421f8b010ed9 0x87c0f488cb0862) (w 0x2c6c36086db0a82 0x1dd435280190eaa 0x16f43e98bf08a83 0x7a45de883c91af))))) (q (q (q (q (w 0xb4436082270db6 0x150416886c1024e 0x1c243ba80770b76 0x232c30783b880ef) (w 0x834360821f03d2 0x15063e586db146a 0x16ee3b68a971801 0x5c352812d0a82)) (q (w 0x141c36d81950eaa 0x1dc267870907be 0x150451a86c08a83 0xf7c26781950eaa) (w 0x1dca2a0c70900ee 0x1d5435285410f26 0x141c2678195002e 0x1de38483df00ee))) (q (q (w 0x1dca2a0c80f0771 0x137432488310fb2 0x1f2c36d876d087e 0x1e041078211043e) (w 0x1e043e585ba8f27 0x237e54b84dc8fb3 0x16ee09087810b75 0x15023c0c1210f71)) (q (w 0x1f4c2a0c4e30862 0x1f642dd87810b7a 0x214436081210db6 0x1c243c980bf0d4a) (w 0xf44502805a8b77 0x1c242dd87550032 0x16c3aa43d18eea 0x15063e585408b77)))) (q (q (q (w 0x1b0405f87810d49 0x1e6438486db1636 0x15063ef85410ca6 0x1dc3b383a70f1d) (w 0x21643b9478f87a2 0x1b042a0878f0f27 0x21622a0c7091636 0xf0417b478f8f96)) (q (w 0xbde2f785fb0692 0xcdc048878f0421 0xe3c3af8bbd05ee 0xf4403b87670d82) (w 0x1c243b985410eaa 0x84446886da85ef 0x1dcc11482f7016e 0x15043aa80190d4a))) (q (q (w 0x148c17442f78e12 0x1dc3b383d105ee 0xa7416140778a82 0x11bc52f40bb8176) (w 0x8d40ed429d8452 0x7c4133407780ee 0xba6084834883b7 0xbde190834f13f1)) (q (w 0xc4425988ab07d1 0x150608883da87a3 0x12ec28e83c107a1 0x9ac09c849b096e) (w 0x11bc0b9881887a3 0x13a41ba84f08977 0x1f6629084fc8f1f 0x167c07380250105))))))) (q (q (q (q (q (q (w 0x7a436d402585a6 0x235c03b86f310ce 0x1dc44540838d82 0x1b6c1dc88c08b3f) (w 0x1194557876d189a 0x15bc00884c909e6 0x34438d868703f2 0xcbc10081f701d6)) (q (w 0x1dc379859f0412 0x1dcc290845a8b3f 0x15022cfc59f08b7 0x8fc5da851b1646) (w 0x5ac1e945418a42 0x13e4100801b05ce 0x132427383371206 0x15043b989ef0702))) (q (q (w 0x1a1c041859f0eaa 0xf7c01087430e36 0x164c3e180770de6 0x19243d487950ca6) (w 0xdcc22d408397e2 0x1bcc3a1871b0d0e 0x1b04352877500ee 0x20c35288b90142)) (q (w 0x153c03b86f30eea 0x1cda041cbf10ca6 0x20c343871b0e86 0x1dcc1da8ba882d7) (w 0x43c360876d02d6 0xab43528013136e 0x235c0418507002e 0x843a1871b0d0e)))) (q (q (q (w 0x1dc379825107be 0x1dc11086f28107 0x5ae1ef83da821f 0x1cd2041c10f0105) (w 0xab63b9810f88fa 0x1c2401084c90c1a 0x1edc03b86f30106 0xee427086530f86)) (q (w 0xaac03b86f30042 0x1dcc5bf877487a7 0x1dc379852f0a52 0x1b6a1edc0830e12) (w 0x330a1e9c3db07a6 0x197c57e445b80ee 0x24410487890832 0x11fc19583ba8a83))) (q (q (w 0xe242a08c4d068a 0xf7c03b86f30ee6 0xa3c22d835301d6 0xf4c396844d0db6) (w 0xf4c396844d1602 0xeec55387548777 0xeee03b86f30042 0xeec3528ab50559)) (q (w 0x1c2403b86f307b6 0x137a156c76d0106 0x91428143bb8042 0xf4e1da847d0a5e) (w 0x8dc1e8c84907a1 0x13e43ba84650a52 0xf6e0418709122a 0x1b0404183d10e11))))) (q (q (q (q (w 0x116e052859a87a3 0x150660b830d861a 0x15022cdc02114a1 0xf442cfc77509ca) (w 0x1f0c3a1871b0d0e 0x187403b86f30ca6 0x2fc432487a90ca2 0x1b041e987730d4a)) (q (w 0x20c384876d055a 0xf44294859e87a3 0x8dc3a1871b0d0e 0x194c3e186490f52) (w 0x1a9403b86f317e2 0x1b043b683d30ee6 0xf460418709055a 0xf44232830d0cc5))) (q (q (w 0x1ea430e83db06ea 0x194c32486510f86 0x1d0c38d868717e2 0xf4c3b980770de6) (w 0x1c243b682ad0d82 0x176a186c6a50106 0xe141ba87a913ae 0x280448a864903a6)) (q (w 0xf4627284df0cae 0xf441edc9190ee9 0x1bcc010871b0ebe 0x191c333814500ee) (w 0x1c241e9877317e2 0x1b043b6830d0106 0x91427f430d855a 0xf4e23e852f07a3)))) (q (q (q (w 0x1dcc0a2889307b5 0xf6e041870907a6 0x1dcc1ed87230d49 0x1b04186875507a6) (w 0x1c2403b86f3055a 0x1bca156c76d0106 0x1cd2186c077045e 0x167e23e83db8a5e)) (q (w 0x20c384830d0ee6 0x1a6e11b869a8bb7 0xab63b685db0559 0x176e21e8ab90c0d) (w 0x181e04182670e11 0x42e434810b04d1 0x181e30380830e12 0x13dc391c6491801))) (q (q (w 0xab436d81770042 0x11bc1c480770de6 0x87c11c8773055a 0x20c38486c10c0e) (w 0x181e0728bb489ef 0x9a220bc237082d 0x1c2427b82370272 0x13dc11b81db0106)) (q (w 0x4e227bc0830e12 0x76e11b826903b6 0x14bc3b9843f1059 0x1c2415686db09ee) (w 0x1dc37980210106 0xab63e087728107 0x82227bc6350ff9 0x1cb60588339003e)))))) (q (q (q (q (q (w 0x227a39bc17d0829 0x23123efc0a10246 0x206605783830042 0x852416c30d0ee5) (w 0x1b02424c00b0356 0x87c27f4851845a 0x2a45d788c290b3 0x6438480770de6)) (q (w 0xc1c360488b8d4a 0x1dc0b886f2860f 0x82405083069127 0x1a94041876702de) (w 0x14b43e080770de6 0xc1e0418767074e 0x20c3b383a71955 0x227c600876c913f))) (q (q (w 0x84183877d0c92 0xc1e36d80770de6 0x82405081db0d81 0x14cc44986530f86) (w 0x196c5a7843f0e12 0x1dcc36d86a50eda 0x20c3b38307109e 0x76a32dc0770de6)) (q (w 0x227e04187670a66 0x227c36080a116cd 0xc1c42786db0d4a 0x1d7a455c0770de6) (w 0x191c2fd8021020a 0x1a940df87750a4e 0x1f0c45587090ee6 0x1d9c183884f0ca6)))) (q (q (q (w 0x6fe03b86f30106 0x224c1dc82a905ed 0x196c0418767037e 0xbde1c788da837f) (w 0x20c3b385311115 0x6fc3aa80190e12 0x227c36043078d4a 0x1924183877305ee)) (q (w 0x1c2403b86f30152 0x1a940df87550032 0x1dc379802109be 0x148c0e5875e837f) (w 0x6fc068805b0eea 0x1dc37982210eaa 0x1d9a0e5c0830ece 0x14b40e580830922))) (q (q (w 0x1d520e5c0830ece 0x1dcc03b86f3127a 0xd4446a43078396 0x12460df80830ece) (w 0x18ec33287bf0db5 0x1c6c3438a070eea 0x2dd404187670e86 0x1dcc03b86f304a2)) (q (w 0xe941cc82dd0396 0x148e041876706e2 0x106a32dc1cb0f25 0xfdc256c4af095a) (w 0x6ac0d9864307f2 0x124410a821702be 0x20c3b383510cb6 0xc1c3608523037e))))) (q (q (q (q (w 0x72c03b82490d82 0x9d42d741ab84a2 0xaa43af87550582 0xc8441983710752) (w 0x164421883b906aa 0x6fc0d581470042 0x7a404187670a4e 0x1b6c03b86f302de)) (q (w 0x14341e68cba8367 0x192424386670f52 0x6bc26f84630c8e 0x1d7c19582dd08ee) (w 0x1d0c38d8491052a 0x1dcc27280eb0042 0xea41a88345065e 0x6cc3ba85bb0172))) (q (q (w 0x1bcc0e58b7501a2 0x1d9c0df825100ee 0x104a124c1ab0106 0x9d4124876d02fa) (w 0xd441d480b9068a 0x6ac0d987750b76 0x6fc06880830ece 0x72c3b9825116ea)) (q (w 0x13da0d5c0770de6 0x2c404e87c30f52 0x137c44a86530c92 0x72e63f84f68367) (w 0x1ea43a1871b0d0e 0x1d5432987c30e5a 0xd4426f86490f2a 0x840df80830ece)))) (q (q (q (w 0x2bca124c0770de6 0xc1e29881bf02a6 0x20c3b381ab0e12 0x20b2124c2490ee6) (w 0x1d9c0d587090a62 0xab2209c2490106 0x3cc36042ad861a 0x1dcc1568371075e)) (q (w 0x9241dc8413061a 0xd541a8875f0eaa 0x20c3b380770de6 0xebc4284249837e) (w 0x20c3b380770de6 0x6ac38485310f82 0x1bcc42780830ece 0x44c43442ad80ee))) (q (q (w 0x54c29983f9061b 0x9240df81ab0e12 0x14cc13680830ece 0x1d9c0df870902a6) (w 0x1dc37980cb0106 0x3132209c7730356 0xee421f876d08ee 0x1ea442587b68923)) (q (w 0x137432986490f86 0x1dcc15680210922 0xb741b880770de6 0x9242998a090732) (w 0x1c240a984130eaa 0x20c3b381bf0356 0xf0428942ad8db6 0x191c2fd824907f2)))))))) (q (q (q (q (q (q (w 0xab441983b909ba 0x6ac38481530a66 0x840df80830ece 0x1d9a03bc0770de6) (w 0x1c2403b8083060e 0x8bc2a040778356 0x4e11180128107 0x1d2202dc01900b5)) (q (w 0x7c20641ab86e2 0x11dc25a41bf96da 0xab622380768493 0x1da154c4230551) (w 0x10bc03b4307892e 0x64e21181928827 0x1da217c44b00ed 0x108c22744478892))) (q (q (w 0x112e24980768893 0x1da227c49d00ed 0x126403b44918942 0x63e0c780768927) (w 0x1da216c42d00ed 0x63403b41918322 0x125e4408076831b 0x1da1dcc4230771)) (q (w 0x21c403b449992e6 0x12864b48076893b 0x1da27bc90100ed 0x208c03b4513953a) (w 0x14c640180768a47 0x128a2a0c8bf00ed 0x2acc03b44a38846 0x58621181608b5f)))) (q (q (q (w 0x1da2ddcbdb00ed 0x1fcc03b46439632 0x1a1e2118bbc8cb7 0x1da17ac2f500ed) (w 0x329c03b46a59882 0x1b6e43980768d83 0x1b9a2d6c4230b59 0xda403b44238846)) (q (w 0x1de405807686d3 0x23ec373c4c911b1 0x1bce1c780af0462 0x2252041c4e50105) (w 0x28450f4709844a 0xf2c4bf83e68e37 0x1d0e1168b668797 0x24723aac3891239))) (q (q (w 0x5f45b6475f8702 0x67c0da81a08ecf 0x42e08582668edb 0x2c123b9c231158d) (w 0x6544c7477582de 0x1e4e3a880210ed2 0x1da43c9852f0e09 0x31845d385008f27)) (q (w 0x1442ad85548f83 0x2bc3a145558082 0x1e422adc6530f86 0x9fc201809d06be) (w 0x103c59b82dd003a 0x11e42408169082a 0x156c35e83d108ca 0x5bc34187170e76))))) (q (q (q (q (w 0x192440686530f86 0x43c30487650ea2 0x156e232873487a3 0x43c30483d109c1) (w 0x43e3c987690042 0x1b5a1e8c22d0bb1 0x299446d410f821e 0x176632987c30c92)) (q (w 0x138421d85bb0c11 0x8438281950ed6 0x88410445bb8ea2 0x1da42dd86530f86) (w 0x16ee0b7810f0e0a 0xcc23282210ae9 0x1c143b2860902ee 0x1fcc57887c08fe7))) (q (q (w 0x16ec05786bd047e 0x1da43c9810f0ea2 0x20343a3410f8dae 0x10cc3f745bb8f86) (w 0x8fc3e447478042 0x1a8441286bd0f27 0x9440108507002e 0x2ee23e0c16f03d2)) (q (w 0x1dac4c787d910f6 0x1da43a586d70f82 0x14bc47f47c1821e 0x1fce22584628fdf) (w 0x1cd4280845f1771 0x43c297823908bf 0x43e3e087050ed2 0x13fc59f839f1855)))) (q (q (q (w 0x1da43b5898f1776 0x145e18385168f83 0x200e35e88a30f71 0x3282405c4d30b21) (w 0x2b02411c6d7122e 0x1a84651800b047a 0x208c3b287510032 0x209608786ef0ed2)) (q (w 0x1f02416c47d0a81 0x1da408786ef047a 0x1ca23e0c8250a0e 0x16f43e98c4d10aa) (w 0xed45dc880308f6 0x43c377823d069a 0x208c3b286d70ed2 0x1d4412880170d42))) (q (q (w 0x1f043b584cf032a 0x1c142978768832b 0xd0428047c1832a 0x65438282430f82) (w 0x83c3b4810f0dde 0x1bbc0ca87050486 0x1bba1a0c769021e 0x1da4297810f1106)) (q (w 0x2d7a3e0c1950e0a 0x376121820f01ba 0x4f6133813d10d1 0x37612180dd04d1) (w 0x14bc1a0810f0dde 0x2cc0ca87050ed2 0x1c14121852f0f82 0x1da408786ef032a)))))) (q (q (q (q (w 0x83418487e48167 0x8d4063410f8486 0x81e2a48206832b 0x297423f83b3077d) (w 0x6b4037430985ba 0x8bc01081b2835b 0x824069819a8367 0x20f432987c30b26)) (q (w 0x8bc01081e909be 0x2a1a0c16f0166 0x85414b83b3835e 0x180411b83bf0612) (w 0x13cc1b886bd08ca 0x212c3a880910142 0x1edc44782090992 0x194c32487c30f52))) (q (q (w 0x8444e84df0eca 0x1c140b780b3045e 0x2462184c6a10682 0xc2436b41398272) (w 0x1ea455687b68613 0x146c0ad84548683 0x61a1dfc5290a32 0x305436b445582ba)) (q (w 0xefe1df87050042 0x1e543d4872d0395 0x1d4432986490f86 0x1c5c341835309be) (w 0x2cc11780210e76 0x5f421985e88397 0xb222a4c22f08de 0x64403783250396)))) (q (q (q (w 0x2c023842f0526 0xb320c8c0cd031e 0x8bc0c887650c12 0x64605986d702de) (w 0x110c27b82cd0ec9 0x5bc0c88729054e 0x2cc11783bf0dae 0x343c841918612)) (q (w 0x63c250800b079a 0x7dc0fc846b08e6 0x15ec3c38647055a 0x1b5c0b7844310ca) (w 0x1a0c3948cd10eca 0x8bc010873b0e2e 0x363ad80b309ca 0x1d441a5864d0ff9))) (q (w 0x1ea442e8465108e 0x1c5c32386490bf6 0xaac3ad80b30e76 0x8bc01084df088e) (w 0x6c00d0166 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(6,8449617661901339885621),(9,314460346467232055937728716806),(11,1144037463540572278),(12,5704785945),(16,974901),(17,1026937276964839561),(18,66499000712078975189622932),(19,125357748953229),(25,140754468831389),(26,13208440781555660283999),(29,6308945990),(31,6653284013773255429744325292130308),(32,9740205143287027277828),(33,9740205152083120300036),(34,62870636594534725597626501),(37,563017030610681916),(44,954846692409614360),(45,954832945695694908),(46,1153060608398893261),(50,14942214005766452543494),(53,139103926198429),(54,69827377725469),(55,11678236816),(56,138542827675688),(57,3969674219586561100392815582411545615609675780),(58,1711436583985127484),(59,9445795944457456451686),(61,7140141072424295336047586933243921),(62,22952198223),(64,7140141072424295327036539052171281),(65,63144577096415981166790625460828184582),(67,125358553505876),(68,131403519107230),(69,9445804952208547651729),(70,8707908163812768448712),(71,1711436583582408764),(75,563006585048530985),(79,10330361346456203501573),(83,9298023790596242014249),(89,15033401440),(93,2854839789054623157135536228675912194306777224),(94,8117540287063193231493),(97,1032479775680835256241600561188),(99,14295728309),(101,995364242830393397),(103,98966516015165),(110,9445872493006201200796),(111,1441187619047645225),(113,144819869563929651336643578873489064725770193260093775046003277830),(121,3837337146331765317661),(122,6936691930377474965644),(126,95668317429913),(130,1540371827162792023),(133,17181450428),(135,139103523315893),(149,10920963424131706331161),(152,1582186419313723367543556622385158),(154,1947304459941199242945950717706246),(155,13134545706773861965860),(156,140200685977757),(158,1153027620096712857),(173,1958059),(176,1400935),(178,2150158270771006118232481115291654),(180,13134568226422339739683),(181,122610177523809),(184,25233784885),(188,107598235323386772274356229),(198,11745386598),(199,1335398),(200,140202765713461),(201,11678269543),(202,14295769269),(203,1031427680908845189),(204,1135006066506440733),(211,1603340847884836905),(212,2629750),(213,8449581680389965119581),(214,129204093173904),(216,1917099),(217,37782068160766750709137414),(223,107598382910852910686158853),(227,140754602655900),(228,1736892),(236,8633995064186227630132),(237,17181450397),(238,16040419490),(239,17181958319),(259,20771378191898561837303292866312044564),(269,16980025497),(292,9445804951658792001744),(297,12544240887016878350356),(298,138546787131441),(301,1062977070777671843),(304,69827377766429),(305,1896072620949184548),(313,250093812170447533423001124868),(317,6308880454),(318,107598235323386771469148165),(321,11953868503918762827780),(322,11953940561512800755716),(323,11953940565911115702276),(324,1053962173867958469),(333,328798509677674525),(334,114861087508177387602346049),(337,179227241021511),(338,179227241136199),(339,1638599),(340,1630311),(342,15638241382),(343,1860085609063325748),(345,29139205824532),(347,99143944872889204272037896),(351,1134976933408055361),(359,14942340130748496445506),(360,139100368904345),(363,103366241001621),(364,15302172804),(366,15705260236),(372,1540295949585735711),(375,128452353245149422426816524),(377,8560284664479895593158),(378,9445872502353325260902),(379,1878069769794723860),(383,118477608307068424572575750),(384,3925104035998024075335354814004311411514277894),(387,17114718310),(388,123155503644725),(389,15302361269),(390,14966857905),(391,1941692),(394,12986944727637813633041),(395,1513254010118275088),(396,1513262256791060496),(404,1008921229187940496),(414,27716730967),(416,126041880452183827623092265),(422,139103590645948),(427,1531277205324603421),(433,1878069769794723865),(436,8264825961991073439768),(441,2555893124389260933489647711100934),(458,139104127500388),(473,15771984004),(476,13422633063),(477,3080245),(478,9298154428528259072029),(485,945892580172179116144766713887),(488,1387164214124322836),(489,139103590424733),(493,16980476097),(494,139652943790238),(498,7951576103739031241814418361942032),(503,15301255205),(521,130857454583910),(523,140750441652377),(529,1026926275405340736),(530,1387141674135920659),(534,16040648806),(535,15638012006),(539,15034212507),(544,1053959424484540444),(546,8052879221495280078498252676341766),(547,128108474212454),(548,128108407095399),(549,16040943718),(551,140203773485158),(553,123152349585504),(554,12080947332),(555,742854090758614941731433758732),(556,9371999943920060702846),(557,1387141674135920645),(559,1153060607123529916),(560,9298154421375527026716),(563,1711436585059000412),(570,140204712566941),(582,1648378493627318318),(583,1648386740300103726),(584,140203772993638),(585,16040452198),(587,1031441426146426982),(588,1062975419899781222),(590,10268835942),(591,140754603040943),(592,124830150736484893251584087),(593,77380624464303882124263527),(597,1585320401456996369),(598,141302613811364),(604,983017480915942727563134345222),(605,13134644787616005455913),(610,1531292598487195673),(614,770135),(619,1540300898059345990),(629,8032775075258761386484872887418940),(635,140203102093414),(644,99135754595085519187116040),(645,4686004476108943728703),(649,17114832998),(650,17181958356),(651,140754602934374),(657,17181958246),(658,1157564200911634496),(664,139103590449254),(667,14351864145614343290884),(668,14352044320389790793794),(669,14499438098204019703812),(670,14647012050793696116740),(671,119857371897885),(672,129757741351014),(673,14610172612439680614406),(674,15089787958356128956422),(675,3837377677627759034388),(676,68726389776437),(677,3481897),(678,468430992874070089),(679,3547417),(680,64878166130775),(682,188188647669256628425568886788),(683,3252489),(684,17113669727),(685,140754468479085),(687,3350797),(688,237708971168674583382570696710),(689,14462598659850004201478),(690,140754602410128),(691,419244659132234346855631746457575073382406),(692,3088713),(693,3837359664329901973529),(694,3514697),(695,1703885825068828578298268649308164),(696,531481934996873257),(697,15238163666584348581958),(698,3984965149811873849380),(699,1860096055430594647),(700,3514649),(701,468407350152544292),(702,16980484314),(703,4686036001307274739748),(704,3547421),(706,1135032458946773057),(707,17047478430),(708,4686035991408918568989),(709,3547437),(711,8634121187518332969165),(712,531481933855924260),(713,3547433),(714,3219755),(715,12618707923350741500001),(716,468427691922890781),(717,1022658462838767802048319635460),(718,116552594948121),(719,16980418753),(720,3481901),(721,3219781),(723,68725651185705),(724,1697925786243924028),(726,103370536977306698226843676),(727,17114341478),(729,1261042532360593416),(730,1612345298024849481),(732,40134926082068),(733,71952923581422201506111273761897881636),(735,125357210992677),(736,4353900011494855540768),(737,3219805),(738,207996898847158477818741964804),(739,114861087508177387602280484),(740,3252549),(741,15052993565896005427204),(743,3252551),(744,117110136406173),(745,257522057164195006273020002312),(746,14499618272979467206722),(747,1026906480504512540),(748,933484170208747461083014660116),(749,3984951623619828949028),(750,14610298737421724516418),(751,2150173130585465956269840052797468),(752,37726427277001441591243411136820569280427650498564),(753,15053020595190753755202),(754,14647012061241271173124),(756,37782916828106973583417380),(760,139103590424757),(761,250093207523070283724399869958),(762,32644834507279763912695876),(763,4612172453920414867481),(765,3383639),(766,1445724206372757533),(767,210564396335191),(768,14698422429),(770,1026937271796375576),(771,16979845277),(772,125359358812256),(774,37783433399993083984576541),(775,139103590490276),(776,14021218918205875879996),(777,1697890048424574996),(778,8560320691626773643328),(780,22065110055969149971275796),(781,207266331271221),(782,3514721),(783,32988905840659),(784,1031427680908845205),(785,4353918047336593637412),(786,3449189),(787,103915996545064),(790,3383655),(791,11806353092076257017881),(792,17047478433),(793,531481387657101348),(794,983017483092685549857417510916),(795,1441205211434975261),(797,1711437685778513980),(799,9335106465120168443968),(800,2072757),(801,1081446),(802,8117414157133615890445),(805,17046683767),(810,3763460089245669244944),(811,14093884496543493054526),(813,9445881513400602271846),(814,65803276476886850673603677044775002118),(816,37783433336941040001056809),(817,8032775075258835173467764929609788),(819,3383679),(820,4686022494356213784646),(821,139101174407205),(828,933445177628094913627862581308),(830,93091273075476257856364564),(835,974951),(845,106114684526745),(850,1031441426146566246),(859,1053962173263609884),(864,15839567974),(872,14020088505351476314141),(877,129208187142246),(883,37782916774054981961932820),(884,12148056213),(889,4612172453919945162781),(894,4612140917726631952413),(895,85766269444124),(900,562985691106394132),(904,121504558719036),(909,1261061225534693401),(912,108203214755541697383882799),(913,228706338250793),(918,12545173125540996358149),(921,12617949347),(922,140754468831425),(923,13134568226422339960885),(924,1139539363417989148),(926,1053963823134769180),(927,11363577191111095255069),(928,11363577188362316226585),(929,1387137825039949844),(930,1585320401457225760),(931,463926291318874132),(932,8449599696438547783828),(933,16980484309),(934,12885876800),(938,4612217502563555573789),(943,4612217502563555778620),(947,59380540940341),(950,1333122668400287752),(953,14020097521897922011165),(954,1950115816813232169),(956,25569321001),(957,13221847205),(958,3416373),(959,3088693),(960,1441187617638162457),(961,139102986608828),(962,4612235522460093218876),(963,4612235522460361752636),(964,3449141),(965,68725651456053),(966,1153060608667033781),(967,1711436585126076507),(968,2150158270771006118228631549427716),(969,139104060350621),(970,3416405),(971,2531446),(972,3547457),(973,762647535842285814455130685465),(974,1387155418501259269),(975,1387164214929825812),(976,1540199),(977,468410099401359392),(978,2761029),(979,4353900011494989856800),(980,3416445),(981,9297974253752610160668),(982,864795044451188764),(983,983017480915942727563469889542),(984,186930197864468),(985,1697910392007295008),(986,1387164214594281522),(987,1387141674136125481),(988,1441187617638187037),(989,1535760461839237140),(990,14020088513048594620445),(991,8782597818727640525625098340900870),(993,3547445),(994,140754468438125),(995,484579372508107798630940965591815636959236),(996,1139540462392541341),(997,15369412773),(998,12987079838376689066016),(999,9371954912322101182517),(1000,13909376516813151330402),(1001,3449209),(1002,1351829),(1003,9335119975917640220700),(1004,140204713017564),(1005,139102516584601),(1006,15369470133),(1007,468427691117486105),(1008,125908377051289),(1009,12986944728738130567197),(1010,139101174407316),(1011,1139527816666587289),(1012,16980025508),(1013,16980418741),(1014,1062975420436349077),(1015,139102986543297),(1016,12617949337),(1017,129758144053350),(1018,2150158270771006118235229424582662),(1019,12617949349),(1020,1540277),(1021,1474679),(1022,119697676230340995455664188),(1023,1049449226176331828),(1024,8412440461270913384512),(1025,96722330413129678645960729),(1026,206716105711717),(1027,3088725),(1028,8117540287063193264261),(1029,468422193223901220),(1030,3416421),(1031,1044961021927170212),(1032,139104060407869),(1033,1603338098971279396),(1034,1697886199932551188),(1035,12986944727638283100185),(1036,468427693265166365),(1037,1711437685778587708),(1038,27918254184),(1039,117110135390236),(1040,23958831208),(1043,974888),(1044,20737605736),(1045,16980336797),(1046,139103590187110),(1047,1148557006153941152),(1048,15385147564608570490921),(1050,1010273924621969205002758537276),(1051,140754468700317),(1052,1531277205324406809),(1053,1139541010738348096),(1054,531460494184546336),(1055,30528955996465789566951449),(1056,8052879221495981059276653266616326),(1057,15906676954),(1058,1387163115082653716),(1059,1062977070777934025),(1060,12617900164),(1061,1711436584052031539),(1062,103372455308089273361375305),(1065,1157564206682996820),(1066,25233530921),(1067,53175367128014906097874914103143931910),(1068,140754468831293),(1069,51176981730981642758366302125848461318),(1070,1711437685778645052),(1071,140203706245308),(1072,1603340847884836900),(1073,10469957660),(1074,25233973352),(1075,11806353092075653038109),(1076,12953460894),(1077,140754468700353),(1078,85768954241052),(1079,129208187396292),(1082,3080319),(1083,9445872507302671352016),(1084,140754468774108),(1085,17181958379),(1086,3080279),(1087,25234210844),(1089,1153060607593291957),(1090,4612235516962467708969),(1091,38084041293688384998473734),(1092,12953493668),(1094,1387177408264028196),(1095,11363577188362316185625),(1096,1139541012484030504),(1098,32988906012692),(1099,563003284097572889),(1100,1044961021121560709),(1101,3088665),(1102,68726255222825),(1104,207259619721224),(1105,1008892082800304153),(1106,10920940892388331823109),(1107,468407350152544276),(1108,206716105711689),(1110,10330505466592283009044),(1111,2693517401725944012832),(1112,262470492148165809933201719312),(1113,1531279404348022804),(1114,102762421346442267177754644),(1115,102762421346442267177951261),(1116,1261061226339966996),(1117,1134990673343651864),(1118,11806208975238779346969),(1121,207264116547604),(1122,531481936809074708),(1123,468424944620576788),(1124,59380540940329),(1125,3837359652233596502045),(1126,8523620439),(1127,117110606307481),(1129,18135842811238431282331656),(1133,229254349103124),(1134,56629211340841),(1135,4353900011493580341277),(1136,309517654655852345188011106340),(1144,13134550210374026240036),(1146,1531274456545533981),(1147,50583239565341),(1148,9371900821838244323349),(1150,3394583748519790002196),(1151,140754468700365),(1153,207264116547652),(1154,229254349103172),(1155,25233784919),(1156,14093884498194169839678),(1157,12618104424505784590406),(1158,25233776741),(1160,563000534983155732),(1161,563017031550206012),(1162,69827377725500),(1163,15033360480),(1165,9335083942723179036758),(1167,3088737),(1169,14832853180),(1170,63473212966842433501781209536843579458),(1171,7821991513131512725544),(1173,7140254967139149950700523096711237),(1174,2576128491667288936085706539925510),(1175,103365569921180),(1176,206716105695305),(1177,414377898519330841),(1179,37783433399995283477897301),(1180,572025879401398364),(1182,68725181423645),(1184,3137913),(1186,186931809394773),(1187,206716105465897),(1189,4612235522460361695317),(1190,69827377856604),(1191,881506399244266231986502672420),(1192,13909331477518141128740),(1194,13208945181965146710114),(1195,8052879221495280078494403580338182),(1196,13208400242012188368997),(1197,209464884781157),(1198,153941627314184),(1199,13134568226422340206633),(1200,1053962173263806516),(1201,13134568225872584024105),(1202,119688341966159519812812806),(1203,99516675203221),(1206,1261048030589820948),(1207,1053962173263904832),(1210,15369609417),(1211,1531277205727518740),(1212,128657491853352),(1216,186922681606164),(1217,141304223744064),(1218,186922681524244),(1220,193520556695584),(1223,141304223744096),(1224,99516809379901),(1225,1139514621720789020),(1226,153933775577095),(1227,12987079838376621940768),(1228,10920940906132227260441),(1229,11806353092076257058845),(1230,1333156206390673449),(1231,10330469437794794242065),(1233,140754468642973),(1234,3837359652233596502041),(1235,1153027620096704561),(1236,1139541008322428956),(1237,22952001623),(1238,1139541009933041716),(1239,10330361344806667583505),(1240,1139541012483932224),(1241,10920940888539705516040),(1242,1053962173800874068),(1243,11806353092076257116185),(1244,1135035763589218428),(1245,89464348029139843910148101),(1246,49851485797597188104150104043042242564),(1247,6085386435092216461833012491976708),(1248,8707894648615839498372),(1249,119686534126683053747281926),(1250,227057070694470),(1253,186923151433795),(1254,125906229436548),(1255,8264956585624875040796),(1256,1157550457016320096),(1257,11806208974137992618001),(1258,628911625031406149845175746576),(1260,1878056575655116805),(1261,11806488200064943906857),(1262,1333122668668723236),(1264,572025877857476637),(1265,140754603040990),(1266,13134568228071808999492),(1268,7822122117520706740308),(1269,1603340298196131881),(1271,4612235522459623399484),(1273,77380034168492421826535621),(1275,572025877857533981),(1276,8449581680390435315910),(1277,188025011970135),(1278,106115020071060),(1279,13134644787616005505065),(1280,14093884496544365551703),(1281,812160000954887355151006900232),(1286,1540295950659674185),(1288,59155027327946957275563899344960913417),(1289,7822266263499068080277),(1290,11363649259700249575429),(1291,11806488217657465602079),(1292,119859720831134),(1293,99135754491495030840434713),(1294,140754468774076),(1297,139652943790241),(1298,12987079838376689066064),(1299,1153060607526346940),(1301,113945612425733335698653254),(1303,14093884494345342271579),(1304,103366241001625),(1305,2576170576490284032236265043787782),(1307,1582216129874555527191914881269764),(1308,1736859),(1310,1441220604597878832),(1311,2150185509078721673959301611405318),(1312,1703885830812074789711195846787076),(1313,1607853793696514108),(1315,53171067135856878937267539567869886470),(1316,12987070831177568067609),(1318,21103644591356310488466182758950109190),(1321,63144577091456966753701091441725644806),(1322,1711436585126092892),(1323,3434420939639543337634424304236807586849013764),(1324,207260089524232),(1325,27716927495),(1326,1053968221517553861),(1328,11806353092076122742801),(1331,980486293957030778804621639746),(1332,8032775075259351722838073734086716),(1333,1711436583984922653),(1334,1603350193733673001),(1337,140754468831413),(1338,1531279404817883213),(1339,531481387187494985),(1340,14462814860124271362078),(1341,12618104427804520800329),(1343,11806353092076122800153),(1344,208915598762044),(1346,1531279404348055581),(1347,25233776681),(1348,17114710209),(1350,139101979771037),(1351,107598382910851808959569961),(1352,17114341551),(1354,881506399096678750456002289700),(1356,589382020818824303714407374620712511971334),(1357,454917992216961065),(1359,4353868486297463889937),(1360,980554900165229981190756499462),(1364,114859316620739711664037924),(1365,1697926886896533564),(1367,1711537191580901429),(1368,38388006927212796845719588),(1370,563003283292266521),(1371,12987079838376621506589),(1372,486445941139071012),(1373,1711436585059000380),(1374,11363649242107258019859),(1375,140200686092464),(1376,125906699329699),(1377,13221798050),(1378,1062977070777540770),(1379,14020097521897922068509),(1380,1135012663307706397),(1381,37783433305411991768399901),(1382,954846687443263509),(1384,84628386370172851560062996),(1385,1135012669683114037),(1387,1711437685778587713),(1388,810717758425391156),(1390,12147990681),(1391,14093884496543895527471),(1392,127558718357613),(1393,1392792),(1394,531478086706077725),(1396,1008905833407086688),(1398,1540248),(1399,16980123800),(1402,1860051524202979401),(1404,1327109),(1405,1144042962843959422),(1407,140754468700341),(1408,1139538264443232457),(1409,266418961505873194946200660329892946460848943458877446),(1410,1950115816477630500),(1411,139652943814814),(1412,4353918045686252249124),(1413,139102986444981),(1414,4686035998007800537148),(1417,25234407476),(1418,130307497607292),(1421,14295670941),(1422,11806353092076122742809),(1424,140754468823228),(1425,14698381469),(1426,129208187396260),(1427,15772123311),(1429,14093884496544902397999),(1431,1139531112986681484),(1432,1697926886896476220),(1433,13909417055806397538366),(1434,1531274456545304595),(1435,93091273075476257856323604),(1436,138551350501429),(1438,15385147558008749203476),(1439,140754468577468),(1441,126038670718715002161111076),(1442,14093884498192760496190),(1444,572025879401398332),(1445,1697914237344882724),(1446,8154415749262129758261),(1448,103915995856924),(1449,8412670144302153113621),(1450,125356406022196),(1452,117110941851805),(1454,1139527266105262232),(1456,117110136389781),(1457,572025878327336989),(1458,11068532868723171999785),(1459,1387141674136051732),(1460,106115020071065),(1461,3210026235789811359769),(1462,59380540940324),(1463,63140865323836744350787136037151031302),(1464,1143983582973763637),(1467,14020097521898660306997),(1468,1333105626238591017),(1469,1441220604597878825),(1471,572025878662783005),(1472,35667296643781374205567012),(1473,1139541012148289588),(1475,8117540287063193305236),(1476,28991996008),(1477,1697926886896476225),(1478,1333122671084838953),(1479,572025879132938305),(1481,116556219342932),(1483,1697912591030591561),(1484,13909408037062270689353),(1485,123616244075262640916799494),(1486,140204713017532),(1487,1153060608667254941),(1490,9335047913369357680668),(1493,140204712960220),(1494,125357748199465),(1496,9372085528807870210174),(1497,1153060607526142109),(1498,16979828890),(1499,99135754550045674891190342),(1500,139103926198485),(1503,9298113881829370470453),(1505,9335119974269716103252),(1506,1148548761897353374),(1507,905319193217540233),(1508,11678195856),(1509,14228619421),(1510,1540369619549651041),(1512,1153052362330144913),(1513,13909313446075121041416),(1514,106114550341785),(1515,99135754491495030974652433),(1516,12147916861),(1519,563003285439946793),(1520,531460494184488992),(1521,572025878663045180),(1522,1878056576125411401),(1523,1135006066506440744),(1524,797202012210274340),(1525,138550545227837),(1526,881445952805698014598750609444),(1527,1441187619047546909),(1529,15705219276),(1530,119686534126683053747314694),(1532,127558718496969),(1533,1697921937617641545),(1534,229263006146580),(1536,206716105695273),(1537,64878098964553),(1539,1441187618913329184),(1540,1441187618443567136),(1541,517282369375152203173858713549940847779846),(1542,11806208974137992650769),(1543,9335119983066211582004),(1544,140754468184148),(1549,1540295950055694343),(1550,9335106469518751998149),(1551,7379400247656378327068),(1554,76776124651994073097543806),(1556,1387144422915194921),(1558,983017480915942727563067047940),(1559,12618144960201368461385),(1560,1540300899468714051),(1561,125357748199527),(1562,1441205211435089949),(1565,1333101227386675208),(1566,871587167691076175157504213024),(1567,1441240395807105065),(1569,125908377215140),(1571,1441205211434917917),(1572,3137640),(1573,269896318663066720822047588356),(1574,129757741752521),(1576,125906699329689),(1577,1387144422915121172),(1578,982954919705794484848919207942),(1579,15369412765),(1581,1531340431739609141),(1582,14499591243684718878724),(1583,954846693886558237),(1584,1139536613564973213),(1585,1950105370043326489),(1588,10920801280799883427865),(1592,1860043277731553353),(1593,129757943210165),(1594,468421092638433305),(1599,1387155418501259283),(1600,53332018634781),(1601,1540287703718486089),(1602,227056064061513),(1603,1531292598487392285),(1606,534852968530387177594783252633),(1607,1081379),(1610,1008922873286893592),(1611,13208400238713586335751),(1612,1697914240901849129),(1614,531481937412890665),(1616,64877964566569),(1617,125906229338245),(1620,8449599696438547390597),(1622,12618104422306761334854),(1623,130307497566332),(1624,1441220604597706784),(1625,38388006927212796845719605),(1627,15053106174029839581250),(1629,63140905975317195086882775011005267996),(1631,9445872493555621462068),(1635,8449581680390435315893),(1636,139104060407989),(1637,106397868775005745926373392),(1640,4686036009553612054588),(1643,13422633061),(1644,12619041184773887942728),(1645,69827377799228),(1646,4612235522460093292604),(1648,4353886511691962163229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18240e5ca9b0cc1 0x1d94059822f0dae 0x3605984e5001a 0x8bc21984011965) (w 0x1d4464386bc859b 0x21a43ca88470d36 0x2a1c3c3864908ca 0x2cc11780210dae)) (q (w 0x1ca2192c44d08a6 0xb343b283251806 0x84066875b001a 0x1dac00b80b309ca) (w 0x3601083090322 0x30040c8c8310c91 0x345b486ee859b 0x8d449782148613))) (q (q (w 0x3437780cd0612 0x56c16d8bc48613 0x96c3b2415b8362 0x2cc0f48193012e) (w 0xc1c36b800d0dde 0x147c25284a70936 0x56c10e84370a36 0x25e1848705019a)) (q (w 0x25c3b584cf002d 0x182466e40978612 0x56e05984e50eca 0x2ca0d8c235041d) (w 0x8d413342db89f2 0xc9644e86d68613 0xefe324865f0c21 0x10de26084c70c45)))) (q (q (q (w 0x343778b610361 0x1b5c46485228363 0x56a229c7650a52 0x8cc229876b099e) (w 0x13943c3415b8166 0x153c4ae821088a7 0x1b5c01e89470ca6 0x310c39489170d42)) (q (w 0x1bbc0ad81b10306 0x2ba20adc097001a 0x1bbc0ad80b308de 0x22844a341b1801a) (w 0x310c39484a5807a 0x245c0d882110122 0x1b5c059846f0eca 0x1bbc04b86a102b6))) (q (q (w 0x2d6435e415b801a 0x56e00686ef02b6 0x6c600682350ddd 0x14a45488139038d) (w 0x1bbc0d8820e8273 0xe3c16d41b1801a 0x2cc10f82410d7a 0xbdc56089ce85b7)) (q (w 0x1ea40d8809105b6 0x19244068a6d0eca 0x56c3a8843b09c2 0x3437780b309a2) (w 0x9d40c1841e85b7 0x2cc2628339139e 0x56c3a880970d42 0x3437781b10122))))) (q (q (q (q (w 0x29b43b282db08ca 0x13843248795101a 0x134436b843b0166 0xe3c48a876a85b7) (w 0x63c4e781390466 0x56c3a880b3046a 0xb6c0d8800d0dde 0x64352875082b7)) (q (w 0x25c350815b0e0a 0x228a0d8c00d0dde 0x6c439488af1636 0x1bbc059822903d2) (w 0x1c1400c8751001a 0x1b5c04b86a102b6 0x6c419287648363 0x2cc0ad87050452))) (q (q (w 0x1d4458d88028167 0x137c32987990032 0x25c35080b309a2 0x56c382800d0dde) (w 0x2384103400d8dae 0x1f0c0bb8a52812f 0x2ce32487a90ca6 0x56e55a8ac70d51)) (q (w 0x1a3435a86710105 0x1f0c35887a9001a 0x19243d4815b0d8a 0x8400b800d0ca6) (w 0x8426f84ef15a6 0x3405386c882b7 0xdca0adc15b09de 0x2624329854f132a)))) (q (q (q (w 0x8426f86510c3a 0x20c006815b025a 0x26543e186490f52 0x18744c486530a9e) (w 0x4b401084df0ca2 0x1c7a0d8c00d02b6 0x191c2fd81b11862 0x6c6006802109be)) (q (w 0x1e643d48a1716dd 0x194c3248375070a 0x1a3a103c4df122a 0x2a0452642db83d2) (w 0x4bc33387a91212 0x19241ba838507c2 0x137c48a883d0c8e 0x894006802105b6))) (q (q (w 0x1aa434c866f0d2a 0x8400b815b0362 0x12e40bd859a82b7 0x1fd42a18a33080e) (w 0x38c0e6838703da 0x187c4cd8867142e 0xda41118127156e 0x16043e187990c8e)) (q (w 0x137c328861d0ca6 0x1a5433786990d52 0x38e0108017001a 0xd3423287670d45) (w 0x1a341da823f0a0a 0x1aa41b48c9501c6 0x56c01080170d4e 0x2946168a5681c7)))))) (q (q (q (q (q (w 0x153c4ca87c31172 0x194430e89890ca6 0x88441e81ed09be 0x30c40d8c021025a) (w 0x26dc41e81cd0cba 0x191c2fd8221142e 0x194c2a789950f32 0x137c328861d1312)) (q (w 0x34071812d0042 0x2a3423c84588447 0x1d641da823f0a0a 0xb6e07180190446) (w 0x191c2fd85970019 0xb6c3bb802109be 0x6c432e42db82b6 0x18744c4854f132a))) (q (q (w 0x26dc0e68a170ca2 0x20f426f86530f32 0x22e20d8c021025a 0xb6c11186c50142) (w 0x38c26f86530a9e 0x1c6a071c021001a 0x88e43a86530a9e 0x8fc1a6817d0e0d)) (q (w 0x194c3e1820905b7 0x88c35783b510ea 0x8400b86930e1a 0x38c38587cf001a) (w 0xcac4d8432582b6 0x7fc3cd87c906d3 0x1abc43a86530f86 0x5c349870d0446)))) (q (q (q (w 0x1c2c3e7800d0042 0x7fe192815b01c6 0x88c35783b505b5 0x8040ad870b0f9e) (w 0x21d432987c303fe 0x3407186930e1a 0x14120ffc021002e 0x1f3c0ff821f06d2)) (q (w 0x7fe071815b0e16 0x7fc1da871b0d5d 0x1f3c43a86530a9e 0x38c38586930e1a) (w 0x8400b800d02b6 0x38e0f486de802f 0x2624550838514cd 0x7fe11687b482b7))) (q (q (w 0x1f216dc55b10c1 0x15a4270407d8bf6 0xc96221803d0576 0x110c270807d0c8d) (w 0x126203ec6cf0042 0x11945f643698906 0xdce28084fd043e 0x5e290852d002d)) (q (w 0x1924406817706e5 0xdce010843f09ba 0x321f0c44b10ed 0x534006434f869e) (w 0x101e295800c829b 0x3222cc52d0019 0xd4400643a7874e 0x129e299800c86a3))))) (q (q (q (q (w 0x321f6c3ed0019 0x52c00643af875e 0x51e0a3800c8297 0x321d4c3a90019) (w 0xc6c00644c18a4e 0xeae1d5800c8637 0x321d6c3ad0019 0xc7c00643a5874a)) (q (w 0xf561ea800c863f 0x321ebc3d70019 0xfc400643d987b2 0xc86190800c87e3) (w 0x32191c3230019 0xfcc0064327864e 0xd561aa800c87e7 0x320a9c1530019))) (q (q (w 0xe6c00643998732 0xe761ce800c8737 0x320a0c1410019 0x4ec006413f827e) (w 0x5560aa800c8277 0x320a8c1510019 0xfd400643ff87fe 0xfe61fc800c87eb)) (q (w 0x321fdc3fb0019 0xff400643f787ee 0xca61ef8328801b 0x55a1aec3df06b9) (w 0xf7c1ac415787be 0xf7e1ef853486b3 0x2e9200bc52f002d 0xd4c05e43fd874e)))) (q (q (q (w 0x149e1148b1c817b 0x22a221ac4350a99 0xb4c2c7452b89b2 0x961d080248a5b) (w 0x17ca1d0c4d914ed 0x139466e407d80fa 0x14d626a8a768a67 0x142a0e3cbcb038d)) (q (w 0x54c1ff450b89aa 0xc0c13d454d86aa 0x124c25e427b860a 0x1402181c06f10d2) (w 0x90c5904305874e 0x15a61cd82dc8927 0x99a2c7c23d0609 0x165e134814110d2))) (q (q (w 0x211a2cdc5fb1905 0x134c49845f3888e 0x18461cc82dc8c13 0x9b2311c64709c1) (w 0xa9c27b464d82a6 0x19861eb83f68cbb 0x9a2161c3230585 0xc7c1ff413d827a)) (q (w 0x1a660ae81928d07 0x1a86054881509c1 0x150a35ac27b110d 0x9ec2ee454384f6) (w 0x19613d80648bbb 0x15122b1c27b0ac5 0x9ec2f1454584f6 0x175613d85d48bc7))))))) (q (q (q (q (q (q (w 0xb3a29cc27b0a71 0x9ec2ef42cf84f6 0x1af613d87f48bbf 0x4d2367c27b12c9) (w 0x9ec51b413584f6 0x1bbe13d8a688daf 0x28fa382c27b14a5 0x9ec5fa471784f6)) (q (w 0x4c613d81308e37 0x9ca394c27b1735 0x9ec3df427384f6 0x1d4613d88568e77) (w 0x291a3adc27b1815 0x9ec54c476584f6 0x1dae13d8b6e8ed3 0x270a2b3c27b0acd))) (q (q (w 0x9ec17f479b84f6 0x1efe13d8a4c85ff 0x15823e0c27b0f8d 0x9ec65d456184f6) (w 0x1e4613d87908f8f 0x1ca3e7c27b196d 0x9ec0b2407384f6 0x1fd613d88b082cb)) (q (w 0x198a3fec27b0ff9 0x9ec041466384f6 0x4e13d80128107 0x6ca401c27b1069) (w 0x9ec05941b384f6 0x81e13d82068167 0xcd213dc27b09d5 0x106c13a81630f76)))) (q (q (q (w 0x17242ee43358832 0x9223ddc28309d7 0x328c4e642498896 0xdc410f8334902b) (w 0x1dc423e8879143a 0x1dc2411c431087e 0x2034232847d12be 0x1a8432485d90996)) (q (w 0x2a40b7802109c2 0x2bea411c0a91046 0x13fc59f847906ce 0x208c37b82431106) (w 0x644c180190e1a 0x209605087429047 0x10c421f8b010ee1 0x19244a384e10e62))) (q (q (w 0x208c3ac88250efa 0x304436248338042 0x20ce41180171066 0x1f2423c802515f5) (w 0x91c0628213151a 0x20cc37b88230eb2 0x7a411387a2804b 0x13fc12186f68f93)) (q (w 0x1c344c1847d1066 0x5540a083029067 0x192c26f4303894e 0x9040a68268906b) (w 0x214643a8834909f 0x215e21f89070ec5 0x118a438cca30c85 0x2c9443784770ef6))))) (q (q (q (q (w 0x161c1fb48738896 0x21cc4da839d0cc2 0x10c439d86b9028e 0x21c380867f0e26) (w 0x1baa2c3c6650876 0xc844ba858710e2 0x161e21d808706aa 0x19864e989570d9d)) (q (w 0x93453085451005 0x19e43cc87a90496 0x21c627286530c92 0x1c4c283822910a2) (w 0x10ec43bc7010cfe 0x183c0fd84549103 0x1bac12d8ac288ab 0x183c20c829308aa))) (q (q (w 0x10c4440875708fa 0x115604384430e4a 0xf84440c39b1369 0xe4a443c45910f2) (w 0x170c32a82eb195a 0x93417f812910ba 0x20f42fd87a90496 0x2dac32386490cf2)) (q (w 0xe4e267850710a2 0x10ec043843110e5 0xdbc3bd821c8b87 0x2174232841b0832) (w 0x1d5c11485070b0e 0x10c422a8321110e 0x25d42e189b50e02 0x10ec04384430e4a)))) (q (q (q (w 0x21742a287ce8b0f 0x1ea4125824d13a6 0x194c32486790f32 0xd7c2c3805910a2) (w 0x1d5c11485c3136a 0x25d422a8321110e 0x10ec22180870e4a 0x19fc38985070862)) (q (w 0xe4c3a744558e02 0x19243d4863b03d2 0x1c4c26784dd0452 0x221a1c9c2ab0cfe) (w 0x161e3ab845900ba 0xe4e15683210726 0x280a2e1c45905e9 0x274c17584650ac2))) (q (q (w 0x1394114804b10ba 0x1ea42b685c30eae 0x194c32486510f32 0xe4c392803d10aa) (w 0xab433f824b049a 0xe4e11486788097 0x1c942e188550eae 0xe4c26e45c38e26)) (q (w 0xc842c38713099e 0x12e156804b0b86 0xe4e1cd83ab05b9 0x19fc3898bbf0cc1) (w 0x1d4a2c3c4ef0e02 0x133c02c804b193a 0x15a2025c4550e02 0x116443c805d10e6)))))) (q (q (q (q (q (w 0x58c2a04569855a 0x11940f48b050b87 0x137411486530f0e 0x133c2b4875709ca) (w 0x1c0402580d10c0a 0x91c35c404b88aa 0x1e64232863709fe 0x198631c848c8cab)) (q (w 0x1dee23b847f1369 0x26d2443c2a117ad 0x76c35c488b93c6 0xfce1f9826c9127) (w 0x9aa44fc0cd10d1 0x26d2450c237029a 0x304435c48a38766 0x22be11a8c509157))) (q (q (w 0x2db2458c2391641 0x11e444048bf88de 0x214c27f8501167e 0x1f3c39485de90a7) (w 0x11ac239867f0e26 0x1dd456e86ea9103 0xada460c1e90d3a 0xade392803d0742)) (q (w 0x1134468c25b0015 0x65c14382b711ab 0x1bac2d185cf0476 0x161c17f879b0ac2) (w 0x12c46089d3114a 0x934440837506c2 0x15b45bd8c0713b6 0x1d4c3cc87c30b26)))) (q (q (q (w 0x194c328846508e6 0x19fc26e84530a66 0x11540f480eb099e 0x1cec5c442b784a2) (w 0x161e2408bc285ff 0x5560a0815500dd 0x1402440c22b1179 0xf6428d48bd86ce)) (q (w 0x235e15384129183 0x14d2088c11102d5 0x7a4634416b878e 0x1d3c21a875291b3) (w 0x1d6410f8ab091c3 0xc2443483d904d2 0x1b4c0b984330802 0xd541908153001a))) (q (q (w 0xc263a988e10e4a 0xc243ab824310a5 0x203450881a28613 0x238e32986490b26) (w 0x127c5e380bb01c1 0xd943ab83ab136a 0x3415483d907fe 0x2384392832106aa)) (q (w 0xc2438086050eb2 0x29b436940bb81a2 0x11bc27c865f0c4a 0xffc1b880bb0452) (w 0x1c9419083550ea6 0x2ee184870111c2 0x23963ab823d10a5 0x51c35c86d30dfa))))) (q (q (q (q (w 0xc2438080bb022a 0x91c3e240bb8ea6 0x55e128815716da 0x1c044348243157d) (w 0x5cc05d875702ae 0x208453641578ea6 0x20ba184c43309a2 0x195432946fd8486)) (q (w 0x19560f484dd16da 0x1d5c0ab86fd0e02 0x10cc26880690612 0x55e3a981730176) (w 0x5cc21984d10ca9 0x1bf438043098ea6 0x22fc05d87570612 0x1ae205dc75302e6))) (q (q (w 0x53c0a1870111be 0x55c03780bb022a 0x1b4c3a9843309a2 0x2ac43ab40bb819a) (w 0x5cc09e821f0486 0x1c043a984330802 0x1d6436980d10c0a 0x2b5c47240bb8176)) (q (w 0x134426e86490f52 0x22aa0a1c7530866 0x1cd43ab414f844e 0x1d4c464846508de) (w 0xeac44541578da6 0x1d5c27e83ed0736 0x1384232846f11c6 0x50c3ac82a91192)))) (q (q (q (w 0x10cc20084d10642 0x1d4c0b988e10e4a 0x1b4c0ab870103d2 0x11bc0a787568287) (w 0x50c09688c90f46 0x1b4c0ab870103d2 0x1d4c21980bb0d3a 0x12c28987588177)) (q (w 0x9440f4814f134a 0x1d4c21f87570176 0x53e3fa83ea8287 0x1c04121858709fd) (w 0x1fd20abc7570286 0x105404083eb05be 0x203430e8c6913d6 0x194c32486510b26))) (q (q (w 0x1ae43ac812310ea 0xd941d184650a2e 0xd7c44184ff06e2 0x10fc05d871302ae) (w 0x90c429875302e6 0x2063ab81430e02 0x10541f582df0d79 0x203430e83cb13d6)) (q (w 0x191c32486510cce 0x48c2678875086e 0x119428b86b90eb2 0x13fc1b883650746) (w 0x19fc389835f1106 0x1d4c0b9843f0176 0x50c380824310a6 0x2040f581e30eae)))))))) (q (q (q (q (q (q (q (w 0x2042c387348103 0x1b4c3ab81430e02 0x50e29187588103 0x2ee3ab80bb0a25) (w 0x181438082430279 0x1a743ab80bb0eb2 0x8d409e40818102 0x55e26785328177)) (q (w 0x4e2184c2331125 0xc2404043ed846a 0x197c3e988748cab 0x1d6432a8cda8dfb) (w 0x1956040875307da 0xefa299c0870a65 0x5cc0f4883104c6 0x8a43a9846f0da6))) (q (q (w 0x21c04086550e02 0x20c42c6819c8103 0x98e114817303d2 0x1d6442888710095) (w 0x1c4c12882290a46 0x119463943bf8cfe 0x139404082ad09e6 0x214432487a90eb2)) (q (w 0x1b4c1df87010612 0xab44f984188613 0xc221dfc30709ee 0x11544d243098a46) (w 0x7a41df87590096 0x287438082f5043e 0xc243ab847d0be2 0x145a184c0810da6)))) (q (q (q (w 0x22bc04043bf87aa 0x12a184c3090d3a 0x20b43ab814310ee 0x1f2c04086d30612) (w 0x221436941438102 0x11f43ab822909ca 0x1c040a1808108ca 0x1d6c15b86b88613)) (q (w 0x139427a867f0e26 0x1ea456f86d30452 0x194c32486670f32 0x114c43284730c8e) (w 0x1c04114814309aa 0xc24539875709ca 0xc2621d86d2856f 0x42a15bc143056e))) (q (q (w 0xade15b8517846a 0xbc620c82f10969 0x126c12d81930285 0x20415b87590a32) (w 0x13742b986468327 0x10c422687250542 0xadc3ac80810326 0x64e0a18b930e9e)) (q (w 0x146c11d89e907a9 0x19243d481c709f2 0x2e4c15b875909ba 0x8a43bd84650286) (w 0x2040c9847d0eae 0x50c18485170e02 0x50e31089fc8103 0x241c3a741938482))))) (q (q (q (q (w 0xade1cd8afe838f 0x28aa184c14b00dd 0x15ce21c852b0542 0x13f22c6c3a709f9) (w 0x2a52310c3a70e96 0x6ca32ac17d0442 0x137c32487a91096 0x31fc42041b38042)) (q (w 0x7c00e82088ef7 0xdec1c685e2803f 0x6c04d8333000e 0x22cc20a89e5080a) (w 0xdee21e8279081a 0x13e21c6c3a90d89 0x129c1f9482188de 0x1f0c3d4870487e7))) (q (q (w 0x1e12382c6530c92 0xe8c612482f887a 0xd541ff4837906e 0x13f2420c321028e) (w 0x11e4019487188f2 0xb443544033906e 0x5c37b86df004a 0x5f42f440258066)) (q (w 0x17a65ea80e08067 0x1e4241bc2311551 0x131c206817904fe 0x5e6233816909e2) (w 0x2b605682810675 0x176a14cc31f0531 0xca19dc17d08de 0xf1c255403388de)))) (q (q (q (w 0x176e253864c8957 0x1b62326c07f07c5 0x2ee243bc6c90be2 0x14bc22f488588f2) (w 0xf1c255807a88bf 0x193632683e680f7 0x140439a89230729 0x8d43d6488b8472)) (q (w 0x29e05386ae8f5b 0x362449c3210969 0xf40f181eb026a 0xc0c1fd413598d2) (w 0x22be19083fe9157 0xc841ad48b3869e 0x150a1adc3fb07f2 0x15ea46fc1ed03ca))) (q (q (w 0x238e0b788e18886 0x8419a84311189 0xcbc110805a866b 0x23961c081b2918b) (w 0x1f0c3d4877b0ff9 0x137c3bdc6530c92 0x1372474c22511cf 0x4fc03748eb8166)) (q (w 0x5ec3c8413f82a2 0x19220a8c2091502 0xfd22ddc6530b76 0xb4c18d83ff1446) (w 0x13444e2862291db 0x1f42311c2a10872 0x2c32477c4db098e 0x16c3a748f3845e)))))) (q (q (q (q (q (w 0x1bac02d86f691f7 0x24262ea8a789203 0x1b7c3b184d31941 0xe3c3f48776921f) (w 0x844048843b118e 0x2dc362818f0ec6 0x328c40a82110016 0x1fa636f890f0ee2)) (q (w 0x10ec3b886a50e61 0x2772487c43f0886 0x20d448bc6530b26 0x2fc108890f02c6) (w 0x1fa636f87e90eb2 0x842487c43f0b21 0x5541364815902a 0xf1c2504155894e))) (q (q (w 0x19341e581309233 0xf1427689971656 0x247626085228263 0x62e5e3818b0015) (w 0x2486190834f198d 0xd3c22c832107e9 0x24a61e083c7074e 0x312a0d5c0910355)) (q (w 0x253c0fb81f9003e 0x95a497c201152a 0x73e24781d3039e 0x2b8a49ac0171821) (w 0xea4459493b82c2 0x4f249fc4a7029a 0x1f2c44449438472 0x254e44f85da9293)))) (q (q (q (w 0x26622cbc4a70b2d 0x11942ec495d8886 0x25a6434826a92cb 0x136a4b5c4a704d1) (w 0x67a4b8c43d172e 0x177200dc0110036 0xa124b9c4e709d2 0xc1c28f497b89d6)) (q (w 0x25fe00b887892fb 0x18124c3c3891225 0x2fc1a249898032 0x7400a80da9317) (w 0xdd448940158506 0xdb408840db89d2 0x2fc02485e886db 0x17a61c488168093))) (q (q (w 0x1bda40bc30f0f25 0x8fc40b498d96b2 0x265e2978080902f 0x1c044cb89350dd5) (w 0x23243634817902e 0x25064a08a00932f 0x266600b823d0dc1 0xa62045c08b0651)) (q (w 0x844a342998642 0x10ec32d88508653 0x1bec190802109c2 0x4ec184465b8652) (w 0x268601088e68613 0x13244dbc17b0401 0x198e33184f30c6a 0x21824e1c1d3084d))))) (q (q (q (q (w 0x191a0dac1bb036a 0x4bc2b149c598e2 0x1b3c24749c7823a 0x10d436a448f8c72) (w 0x136c3298593171a 0x28ba21ac43d09a2 0xa8436a49c9878a 0x275e26884dc939f)) (q (w 0x1b524efc23d0f41 0x275c3298799180e 0x271449849d7887a 0x3624e2c4d113ae) (w 0x153c01c82bb00fe 0xe6328856d0ca6 0xaee13784eb050d 0x1a275c0a107a1))) (q (q (w 0x5e20acc5e302b2 0x20343d48b350f1e 0xc020bcc3810f2a 0x1b1a4ebc64d1656) (w 0x11e460749e382e6 0x279e00c869093cb 0x203453649e98dd6 0x27c61d6896093db)) (q (w 0x158a4f9c38109e1 0x1b924facb2b0c9a 0x27a2500c6f1087a 0x178a4f4c355069e) (w 0x151453587cf0da2 0x7b41148a810eca 0xf241a446d1947a 0x133c4ad881a8793)))) (q (q (q (w 0x1f3e26888ee8ecb 0x23be4dc83af0d6d 0x118647783ab08c1 0x1d3a2fbc2330bed) (w 0x1552477c69f0032 0x7040e1800f05da 0x16ac2d0845685db 0xc008800f0412)) (q (w 0x1b5c22b4003844a 0x158c2ca80050596 0x1043278854800b 0x5bc2b185950006) (w 0x47401685430aae 0x29840f48a7f04ba 0x1794470400f844a 0x155c0018041000a))) (q (q (w 0x158c2a185a10b2a 0x298431b816f001e 0x89412e811d14fe 0xbb2001c02d03d2) (w 0x152c2d0819d0886 0x193c26f400582de 0x18dc01081d1000a 0x89453f8a6104ae)) (q (w 0x66c001c00303d2 0x7a43cc859302de 0x3e00c86a2800b 0xcac0cdc2fb05b9) (w 0xf1c56542cb8e92 0x1532176c4e50246 0xf1c33444578642 0x1eb4107454d89ca))))))) (q (q (q (q (q (q (w 0x21e460e82f48aab 0x2bc19a45958a62 0x91437686bb0b43 0xdc447d87030be2) (w 0x11f450e8879043e 0xd9400645ab8e9e 0xc841aa830308ae 0x1b5e1ce84608cd3)) (q (w 0x222a42ac989010d 0x10ec363488b8a5e 0x256e22c858c91c3 0x139c173801d12f5) (w 0x244c27c890511b6 0x14124bdc7a900ea 0x8cc4184a03874e 0x110c2f98696940b))) (q (q (w 0x1a3c0f488cb0876 0xa6c34b4a0780b2 0x1a3423d8127189a 0x1aa402c83b51772) (w 0x281c346429b8d1e 0x25fc23e8691048e 0x1aa414d834d043e 0xdc427d8c3c8537)) (q (w 0x281e0b9863289f7 0x164310c4590c41 0x1b0464186969413 0x1f1c1b08c4d0d3e) (w 0x1a5434789db0eb6 0x133c489832f0cde 0x1e6432385fb09ca 0x217423984650ca6)))) (q (q (q (w 0x19243d4881b0d46 0x2824353822910ea 0x92c33c46c180b2 0x191c33384e515be) (w 0x200c394825c93b7 0x1e6427284cf040e 0x276c32487a90ca6 0x19bc34a820790ea)) (q (w 0x162394c2290d82 0x1d2e39486a70e96 0xa6c3e4843f0d45 0x1ca435385070d1e) (w 0x1e4c34686c1024e 0x1d2c39486a700b2 0xa6e3ca8a7480b3 0x2262394c4d30d3d))) (q (q (w 0xbc23a5c185088e 0xeac3f742f188fe 0xdac16e43ab85ba 0x1fbe5fd869e8f93) (w 0x10d40be8221125d 0x203432987c30866 0x13ea401c90d0c92 0x1e6430e825d03c2)) (q (w 0x13ee10f86530ca2 0x21ee1c9845910f5 0x21ec1ea88ff05b9 0x21c422c851b08b2) (w 0x1cd2438c45910f6 0x1aa4360869308b2 0x14041c9847910e2 0x10bc181487b88b2))))) (q (q (q (q (w 0x8e443d43038642 0x21c435486c10d26 0x11d43468ae50d83 0x1a3c39480590d52) (w 0x10cc20087d088eb 0x121c2918729121a 0x1f4602c86a90a32 0x2ee43468c810d39)) (q (w 0x1f44351887900d6 0x1b042908519092a 0x16435484750d22 0x11d611c87a080d7) (w 0x1ae0358aef0d25 0x320a058c0b113b1 0x16434947d18782 0x217c088851e90f7))) (q (q (w 0x147e2a285ec8223 0x1bec385883b1899 0x20437545458812 0x217e23e858c8bdb) (w 0x32c35788410df5 0xc8422684be9133 0x1abc119863a91ff 0x8bc3bd490d8e1a)) (q (w 0xa3c570885c8ef7 0x1f0c3d4815093b3 0x18d44b9415183ee 0x6e4279497388e6) (w 0xf44ae81a10eda 0x26ce01b89b28edb 0x68a504c2291139 0xfac4e3804103ce)))) (q (q (q (w 0x102c14085d50aae 0x298403a827b0fea 0x1e645cc84f91206 0x194430e86530b26) (w 0x19243d484670536 0x1fdc44442818702 0x3c383440b846a 0x1ac353400f8ea6)) (q (w 0x26e04d833688cf 0x1c923fbc0211261 0x1d5a505c6970032 0x68a507c6a70032) (w 0x21a42ed40038006 0x111611484449423 0x9145d9839509fd 0xbb611982ec943b))) (q (q (w 0x20a50fc21f0b2d 0x1262510c7c30f52 0x21bc57d82a908fe 0x113414789f90656) (w 0x234a24cc34f0642 0xe341a248d382fa 0xc446980910142 0x1dc41a783210592)) (q (w 0xa44321438d8932 0xc452c4291871a 0xaa421982c709c2 0x1dc41a783210042) (w 0x24ba148c2910932 0x5dc1c6c7c3101a 0x138436f86530c92 0xaac010868b0862)))))) (q (q (q (q (q (w 0xcbc24c87710522 0x8e42328a028523 0x5f419d85750eee 0x38c41e433b887a) (w 0x186436f40e38042 0x2282148c2910e62 0x3e4072861990d2 0x1b141d4814d046e)) (q (w 0x129c14880910142 0x1d02071c0e30e1a 0x1b7c42886530f86 0x1bba071c0e30eb2) (w 0x198c540863512e6 0x2d9c331c0a50523 0x1bbe212871f0d16 0x192406d87c30f52))) (q (q (w 0x1d0601084df0ca6 0x3002450c02117c1 0x20cc3b881770c26 0x9436280a11142) (w 0x38c01087410eee 0x2a0431a815a81c7 0x38e07186de82b7 0x1ddc012822d0d89)) (q (w 0x194a071c0e316e2 0x1b12309c85118c6 0x1c342538613109e 0x38c37b87590032) (w 0x184c22c858e8c27 0x145a2c7c0e30dee 0x1d063868613894e 0x214432987991962)))) (q (q (q (w 0x1bdc36f858f0eee 0xaac1ae458f81c6 0x17741a285c9002a 0x3141b8838504ea) (w 0x1d644f584150f1e 0x20343d486c509e2 0x281421b81790a9e 0x34442886530c92)) (q (w 0x5cc21f871f0d16 0x5cc4ae435d8dbe 0xb7c1f5478f8dbe 0xd241e187bb070e) (w 0x1b142c7871f0ec6 0x1e3c36f8823004a 0x153c2c9861d013e 0x191c32986510bf6))) (q (q (w 0x257c20a84c309c2 0x1b140b9843f13d6 0x163c1ae8777004a 0xd7607186f70dbe) (w 0xd74406864910ad 0x10fc271435d8dbe 0xf0c1f248a18dbe 0x543dd85a306ee)) (q (w 0x35604980d487cb 0xf943e083c30691 0x1d8c06a85931366 0x17ec406861d0c96) (w 0x191c32986490ca2 0x10fc38f868b1142 0x1b7c04f882302e6 0x1b142c7846908e2))))) (q (q (q (q (w 0xd742378777004a 0x152c32788a086bb 0x215a1aec35d0f1e 0x1b7c1ae85790ca2) (w 0x15e4328883486bb 0x110c2f987308787 0x7a446583e58876 0x11f43628759044e)) (q (w 0x1b7c01288231066 0x152e1ae87710b1e 0x17cc0b18c690e61 0x24c0b245798a82) (w 0x10820b2c8ad18d2 0x113414789b302c6 0x10ec0b28731062e 0xd743b8868b0af2))) (q (q (w 0x119432985930786 0x1c7c53585390bce 0x18742f482e31502 0x20e43ac84f90ca2) (w 0x1e541c487a90466 0x1ddc36f88510c92 0x3ba0b2c58f0a96 0x78c0de89d5020e)) (q (w 0x13e4171816503d6 0x17a45248a6b1502 0x16042c783890466 0x187432487a90ca6) (w 0x152c3bb88510ca2 0x64c36240ef8dbe 0x1e64658870d01de 0x152c3bb88510ca6)))) (q (q (q (w 0x1bdc36f835d0ee2 0xcec37b40e381c6 0x220c3b88731043e 0xe9c42f88b3060a) (w 0x484292870d022a 0x38c01286c50246 0x1d6441186de81df 0x192441a40ef81de)) (q (w 0xc620b2c77d020f 0x68436f407f80fe 0x129c42741bd8b26 0x1b7a0f5c0190e1a) (w 0x2a40b28b7116ce 0x3bc3bb81eb0dee 0x1e5408341658d8a 0x5940778777098a))) (q (q (w 0x1d8c1508642820f 0xae414b84990e62 0x1264398844304ea 0x107c0b188d882cb) (w 0x15b40b2832b1086 0xf432986510b26 0x126439886df10a2 0xd220b2c1070eb2)) (q (w 0x1bdc0b781350206 0x17ec34580eb0326 0x194c2c9854f0c8e 0x1c34428876309a6) (w 0x1d6424c873102ca 0x1bda081c0e3020e 0x78c2a187af0a2e 0x1c34253871f0d16))))))))) (q (q (q (q (q (q (q (q (w 0x24c06b41358466 0x1f0c09a81bc8127 0x40c362811f022e 0x194c07181650886) (w 0xf4077877710a2 0x41c3ac84990e62 0x28243b841038dbe 0x11bc11980c2820f)) (q (w 0x41c3a040c382e6 0x3bc3bb81030dbe 0x5dc237894e820f 0x203408386f716e2) (w 0x214432986490f86 0x40c3b886df087e 0x1bba081c0ef0eee 0x1f0c0108b7101b6))) (q (q (w 0x214432487a90ca6 0x5e45ac8758820f 0x10fc38f868b08de 0x214432481070dee) (w 0x4b409186c50e1a 0x3bc3bb810301c6 0x64c37b41178dbe 0x45c3b886df020e)) (q (w 0x4b4091870d0d8a 0x38c07787770206 0x3be114883081c7 0x2cfc23c89230d6d) (w 0x8e42978aff0e6a 0x192440682da8207 0x1afc2eb852f10fe 0x1cd2081c1030d5a)))) (q (q (q (w 0x40c20480171352 0x41e4ef86ac8207 0x5bc35541038206 0x19c43bd887e822f) (w 0x47e08186c30d62 0x1b1408f83ed0d59 0x59612887ac826b 0x1ab4628846f0d7d)) (q (w 0x5e608186c3023e 0x47c356832f1425 0x47c3568179041e 0x47c35682510f5a) (w 0x10cc49b859682f3 0x1b0c09a84e509a2 0x3220c9c1790206 0x83c10680c9830a))) (q (q (w 0xcbc3d681930d7e 0x61608f86ad04a2 0x54c3b2821f12d5 0x13942688433126e) (w 0x5e408186c3026a 0x5946284103830a 0x1ab40c281030d7e 0x129c22b4103823e)) (q (w 0xe042608514823f 0x1abc197805b0d8a 0x24440a41358206 0x134426f864911b6) (w 0x40c35780190d1a 0x5e609a846f0d7e 0x4d40bc81b30d59 0x1abc11486b10ce2))))) (q (q (q (q (w 0x15644d541358206 0x17ec3d484f30f9e 0x134426d86470c92 0xcbc02d86c5026a) (w 0x8a443681030d5e 0x4d635d81030d5e 0xffa0bcc1df027d 0xf5423086b70636)) (q (w 0x1b0c290849f0a36 0xb0c4a283fe830b 0x6140378bc70646 0x1a341aa82a902f2) (w 0x1b1429088c10032 0x4d4361832f00b6 0xd2a0bcc1030d5e 0x5e435d8185983e))) (q (q (w 0x1e5432385fb09a2 0x6120bcc87f0c92 0x21fc32385fb09a2 0x59c0fb857a8327) (w 0x64e0c986ba82cf 0x332a0d9c1e70341 0x271c2b187a70212 0x17ac2a980410366)) (q (w 0x59c29e85370a76 0x64268843b153e 0x6ce1e485628083 0x64c15580410d55) (w 0x187463f81790e5a 0x19443e185930f2a 0x19c443f86530c92 0x41c08186af0d62)))) (q (q (q (w 0x33a083c1350d86 0x1abc09a86c313be 0x2d72081c1070206 0x1ab2083c32f0436) (w 0x722083c107118a 0x144c3624135865e 0x4d2083c103020e 0x41e08386af0472)) (q (w 0x1b0c35886710ef5 0x242209ac87f020e 0x134c1a3897b0702 0x191c2fd86b10d76) (w 0x1ea408386c300ea 0xa9a0bcc87f0c92 0x13dc14f81790556 0x23c02d81010d8a))) (q (q (w 0x8a45408b7b1962 0x1e64081832f0812 0x21fc32487a90ca6 0xa02081c1070d86) (w 0x3ba0bcc43f0032 0x1b0c43f8649087e 0x1abc08186bf020e 0x1b0c1c084ba8207)) (q (w 0x21fc324880d020e 0x11bc52a4193887e 0x6f63d4880d13fe 0x21fc3248a1f1061) (w 0x64c08386c3087e 0x314406441078206 0xcbc3d68889041e 0x40c08386bf04a2)))))) (q (q (q (q (q (w 0x32635581350d5a 0xab420e83430421 0x20c40ce86bf02c6 0x164c32480c90d72) (w 0x2a081c87f0ca6 0x110c35f86b30e96 0x1b0c0c78103087e 0x31c0f4821f047a)) (q (w 0x1aac35780c90d72 0x18f4246850c818f 0x9343df806506c2 0x139426789db0c76) (w 0x19243d486470cce 0x7e4069856e80cb 0x30a460481a30022 0x1502069c16f18a6))) (q (q (w 0x1afc23282ad158a 0x19243d48aaf09e6 0x194c3e182010992 0x11e4220410390fe) (w 0x41e06486b90902 0x16340d88af90add 0x5c29186c5020e 0x7dc0fc81030d86)) (q (w 0x1ac433882010412 0x194c3e180c90d72 0x45c35680cf10fe 0x1abc06386ad031e) (w 0x40e0b380d2818f 0x79446f84450da1 0x45e37f86ae820f 0x1aaa09ac4450a85)))) (q (q (q (w 0x45c43f86530eea 0x64e43680c6822f 0x67611081e90205 0x2eda08bc193022d) (w 0x64e65685df05c2 0x1ae435d89210309 0x191c2fd84d10192 0x1ab4063818590fe)) (q (w 0x164c4ce41b1822e 0x31c21d887f0ca6 0x84435786ab03d2 0x1a320f5c1170d5a) (w 0x7ac04880bf1172 0x153c0d880c90d72 0x45c356887f0ca6 0xe8435d41178d5e))) (q (q (w 0x1ae445985ac8363 0x7ae26084d10192 0x17ec1b083490d75 0x1b0a140c0c709a2) (w 0x1afc232846f0fb2 0x191c43f42c3822e 0x8a454042818502 0x1eec2e4860b072e)) (q (w 0x10a2141c2e50506 0xa0c15586bb183e 0x20343d4840d037e 0x21fc32386490c5a) (w 0x134435780c90d62 0x1afc06384010866 0xdc414082c3022e 0xa061148820837f))))) (q (q (q (q (w 0x31c141c1a70d55 0x1afc43f8649101a 0x8f435642c3822e 0x13fc06386711006) (w 0x32416184650a42 0x19243d482810d86 0x45c35f81bf10fe 0x1f6c36141bf8d5e)) (q (w 0x21fc32487a915ae 0x1ab435c81bf0d8a 0x1abc33880c91006 0xb0e08b86bf018e) (w 0x11c400a85c90d9d 0x7a4503862f1366 0x10cc268817312be 0x1aac09684350802))) (q (q (w 0x192440682c30d1a 0x194c3cc854f0b26 0x31c0df86c510fe 0x1afc33880c90d5e) (w 0x11941414015822e 0xff440680c71992 0x2b5c36180c9002a 0x1b1443f86490f52)) (q (w 0x1abc08b86bf037e 0x1d9c232895a8507 0x32435c82830d5a 0x1ea456b86c3018e) (w 0x6fc362887f0c92 0x5435781170d7e 0x1260348048802b 0x822034c43f0599)))) (q (q (q (w 0x31e2d3816f0356 0x1aac06387e10d59 0x21fc32987c306a6 0x2b02063c0c90d72) (w 0x2d8435c41178f5a 0x45c2aa81ab8192 0xa420dfc01504a2 0x1ab4141c42508b6)) (q (w 0x19c4063868d037e 0x1ea432987c30d62 0x31e06d887f0c92 0x10ac24387d10a39) (w 0x14a427b8439183e 0x18b42fd80150d8a 0xa9c359887f0c8e 0xf1c29a8924837f))) (q (q (w 0x1ac423981bf09ca 0x2a0406d86470cce 0x1acc43f86490f52 0x16d427b41bf818e) (w 0x13cc36284c70523 0x1acc15381bf10ba 0x1ea4323862d018e 0x31e35d887f0c92)) (q (w 0x1ab41078ac10355 0x6aa0dfc21f045e 0x8bc356820f022e 0x5412880c7043e) (w 0x45e2d78014818f 0xab420c887314b9 0x21743e3846506be 0x1ac4356822f0587))))))) (q (q (q (q (q (q (w 0x1ae443f86490f52 0x1b1443180c70192 0xb0a166c7dd022e 0x45c36282cd043e) (w 0x21fc32487a90d62 0x218c06380c90d72 0xb0e22689d8822f 0x1f1c1b083a10d66)) (q (w 0x1ea4358863b0d76 0x32435c887f0c92 0x87c08b8863018e 0x97c47f86b2859b) (w 0x177c1b081eb0742 0x17ec06486b106e2 0x54203887f0c8e 0x97e3db86aa83d7))) (q (q (w 0x119423981eb1096 0x1ab408b86530f86 0x21fc32487a91502 0xb3436286bb043e) (w 0x97a0f5c863018e 0x1f0c0f584f30992 0x21fc32487a90ca6 0x9443d686ad043e)) (q (w 0x31c0c241eb802a 0x97a0c2c863022e 0x21fc32987c303f2 0xb3609c801484bf) (w 0x1b1416181b10d65 0x1ea42ef8361059a 0x7ac08b86b90c92 0x31c239846b037e)))) (q (q (q (w 0x1ac4064887f10c6 0x212c4db8972818f 0x1ab412f80c709ea 0x1ac433881bf030a) (w 0x19243d486530f86 0x4e436240c790fe 0x7ac00a81bf10ba 0x21fc32487a9018e)) (q (w 0x11ec1ed8014818f 0x110208bc0c70d86 0x5411c85050906 0x45c06386c30e72) (w 0x52063c0c90d72 0x134c4ac41179512 0x191c31684870d76 0x45c183843310fe))) (q (q (w 0x1cf208bc0c70d7e 0x1ae427f850108f2 0x54361852f0192 0x8e440d86c28193) (w 0x19243d48015043e 0x1b1406386bf10fe 0xc2c3564015822e 0x1ea432987c3155e)) (q (w 0x31c35f887f0c92 0x1c3200ac0150192 0x1c32063c7e90fce 0xe9c23c8735188e) (w 0x194c1b987991762 0x1bdc010801709ba 0x10fc0128015018e 0x1c32063c0e30d52))))) (q (q (q (q (w 0x3bc5578015131a 0x19243e187a9140a 0x31c3bb88350ca6 0xe0450f40c7887e) (w 0x10fc32481bd1062 0x6aa064c777106a 0x83c0a1809105ee 0x3243b882351582)) (q (w 0x3263bb88350c92 0x5208bcadd0029 0x90416b813993fa 0x38c3544143802a) (w 0x520d5c7e9030b 0x94064414d829a 0x1c3436f8b590eb2 0x43c06441b18356))) (q (q (w 0x3260d5870d0dbe 0x61406488cf0eb1 0x3260d5870d0486 0x6161a78303115d) (w 0x1ddc41a82330321 0x10fc0d880150192 0x52064c6df0ee2 0x48c63a41918ba2)) (q (w 0x3264a480c88363 0x32606481ab0e19 0x1f0c3d7871b1811 0x194c3cc871f0d16) (w 0x32437b8231106a 0x1f0c07687428357 0x32437b88350ca6 0x7ae0b78836837f)))) (q (q (q (w 0x6ac0f3825d037e 0x1ea432987c30f32 0x1bdc11888350c92 0x7ac37b41ab8192) (w 0x1ea432987c30192 0x254a0dfc8350c92 0x6ac38681bf0712 0x21ca0d5c0e30d52)) (q (w 0x2bd43b141bf855a 0x2ec46268731037e 0x191c01088f70eb2 0x1bdc23e897f06e2) (w 0x6ac3bb88350192 0x82406388f883d7 0x32437b8177043e 0x90641a86530f86))) (q (q (w 0x1c3439f80c70eb1 0x1dc40bb8241027a 0x20d432987c303d6 0x1ddc07180170d52) (w 0x31e06486f70356 0x8c41c780af012d 0x6ae44f869a812f 0x38c35481eb802a)) (q (w 0x1dd2071c0c70e1a 0x9400a424183d2 0x11941f24025818e 0x7dc3b884f301a6) (w 0x1d646148aaf0992 0x1e643e185930f52 0x20d432986490ef6 0x8840f480250eee)))))) (q (q (q (q (q (w 0x38c063871f0d16 0x1ad2012c0c90dee 0x28400a40c79386 0x34e1d480148193) (w 0x52012c0250dbd 0x88411680e3902e 0x2e605c801484bf 0x32161c3130d79)) (q (w 0x52166c3ff160e 0x51c00a42d78466 0xb6e20b8014828f 0x1c2a170c0af07a1) (w 0x1f0c3d48aaf0356 0x10fc26e86530c92 0x102419789890042 0x23cc36e41ab802e))) (q (q (w 0x6ac00b84a70daa 0x26240d586c9004a 0x6ae2048025065e 0x1b22171cc81094d) (w 0x11bc04b82e5887e 0x6ac00a82e30e16 0x941978989002e 0x1b2204bc17d0812)) (q (w 0x843858b3900d2 0x6ae204832f1312 0x1b22171cb2b0cc1 0x132c281821f0f6e) (w 0x203439b841108ca 0x9e421e817d0c92 0xbdc19486c885ef 0x6ac1d788410df6)))) (q (q (q (w 0x54204832f1312 0x20343e2840e85ef 0x10fc6008649047e 0x1b2400a817d0042) (w 0xcbc4c480970356 0x9ca0d5c409004a 0x4c4199830b84fe 0x1e54406861d00e6)) (q (w 0x1924328809d0cce 0x300450a82050c8e 0x6ac26586c9087e 0x5f401080d105ee) (w 0xcbc4c48677012e 0x300204bc409004a 0x192436481318042 0xcbc4c480970efa))) (q (q (w 0x1b2204bc409004a 0x6ae204832f1312 0x6ac098877f07a1 0x25e0128097015e) (w 0x920d5c5130049 0xefc01242f78a46 0xc8e22c82f68637 0xd3c47687c907e9)) (q (w 0xc8c28388550726 0x10c4204845907c2 0x10f436683210866 0x2b0c02382c88647) (w 0x2fc108818f0312 0xb2637e8ad68313 0x92191c3230dba 0x10cc191833b923a))))) (q (q (q (q (w 0xd0e290851a8647 0xa421aec2350d91 0x1b644bd82ab054e 0xe3c3de8281098e) (w 0x18b4197805b004a 0x19243d486cb0c8e 0x87c5a884d309be 0xa4636a862706ba)) (q (w 0x19243d48ad70675 0xe5e21e889709c6 0x1b5426984370f0d 0x87c05f821102c6) (w 0x1b7423782910da6 0xe5a1dfc43d047a 0xefc3478121138a 0x8f436e8b51043e))) (q (q (w 0x1efc2398452872f 0x42453d86d4877f 0x2a0453583bf0d6a 0x7b40f285fb0f52) (w 0x20f43d386470c92 0x1b2c26883b91152 0xefe09086cd0ce6 0x192412687a90ed5)) (q (w 0x19e441e837d0722 0x94267891510ea 0x225c09083bf123a 0x1a3a1dfc6730d96) (w 0xe5c36c83bf0fc2 0x2d4414886d3043e 0xe5e366823d0dba 0x1032092c1250d79)))) (q (q (q (w 0xe440bf84c70f76 0x11bc14085c709e6 0x1ea45358a81101a 0x5fc49086d882ff) (w 0x1b5426984dd0c92 0xa44369821f0d96 0xaac11e86dd16a2 0xf0e0bf8648877f)) (q (w 0x203a1dfc3bf072d 0xc8c36c83d18f96 0x1b4c1cb83bf0862 0x21f436a43bf8522) (w 0xa0432f87d307b7 0xf9621883d10db2 0xf421f6c64907b5 0xfb40bf86d9089a))) (q (q (w 0xaac1df838907ca 0x1b4c10f86cb072e 0x8f436e8b510522 0x126024849c82ff) (w 0x1ccc0bfc17f06b9 0x83c10680290016 0x8a4103429182fe 0x3160628014840f)) (q (w 0x18621aec0a70d91 0x3ac36b4397894e 0xf461ce89f0877f 0xf963708b4d0e15) (w 0x19dc380877b09bd 0xfb63fd86e10df2 0x103605486e711f9 0x17e099805f049d)))))))) (q (q (q (q (q (q (w 0x19bc34a88e70d4d 0x1c0a099cb390042 0x282c37d441791de 0x10d62ce86c88857) (w 0x15d455c86a104bd 0x1762220c17d09a6 0x103a229c4e10152 0xf8222bc40308d2)) (q (w 0xeaa22dc321085e 0x27021d5c4591162 0x116422d4461830e 0x10cc21d86d888b7) (w 0x120e08983dc88f7 0x1d4a246c11307f5 0x1b0224cc7071312 0x133c04b817d08a6))) (q (q (w 0x11e4539449f804a 0x5dc31944bb88b2 0x9e436484bb0dc2 0x126426789890df6) (w 0x9422c84790b1a 0xff45cf44bb90e2 0x1c4c3028013002a 0x1c0404086eb0cfe)) (q (w 0x11e42c684bb07fb 0x12ee438802508b2 0x120418f84490945 0xeac22c84bb05ba) (w 0x127c370431f90e2 0x112601284991312 0x1bac30280a10e8d 0x8fc00a84490e02)))) (q (q (q (w 0x10c42c68499093f 0xe4c24085030946 0x941d5845905ba 0x128e18f832110e2) (w 0x12642198459093d 0x163427f8871004a 0x128c23c84590756 0x128e22c8a72893f)) (q (w 0xeac04089891362 0x127c22c8871004a 0xd3c31883f4893f 0xc8424f83a71166) (w 0xc7e4388459063e 0xfd618f847d0945 0xdc438085a10dc1 0x21e41d78015074e))) (q (q (w 0x11f422c84ff043e 0x1cec3298a86893f 0x19fc38986d30977 0xfd424f805b1202) (w 0xe9c27f8015043e 0xc7c43c847d075e 0x21c401283ab08b2 0x7d21fac569063f)) (q (w 0x12dc0eacbd103aa 0x128c67086e0893f 0x262437d8499099e 0xfd418f845b07fa) (w 0x21c401283ab08b2 0x116427e83af002a 0x126421f8448875f 0xfd4438802508b2))))) (q (q (q (q (w 0x944c486c90756 0xfd61d583f510e2 0xc7c1fa804b0da5 0x8f41d58871004a) (w 0x11641d783930a06 0xc7e267883c8097 0x11642be858d0095 0x75e0eb813e8097)) (q (w 0x12a1c9c23f0029 0x13f215bc459056e 0xeae22c804b0736 0xeac23282e50881) (w 0x21e424c80970d82 0x9422c804b0736 0x1c0415b86e110e2 0x5204bc7030c42))) (q (q (w 0x19fc38980131056 0x25c30289890dd6 0x21c401282b70c42 0x1164025839b10f2) (w 0xb964cb86f0812f 0xe6c04b845910d5 0x20a4447404b8096 0x28c05086ea8757)) (q (w 0xfd63008014875f 0xc9e193814b07fd 0x18d20efc1df0049 0x8bc2128209014a) (w 0x1106507870a87fb 0xa9c36d852d17e5 0x10c45d6843b0893 0xa3c4e686e488b3)))) (q (q (q (w 0x1f2c376445b8056 0x246c30785ab002e 0x10fc3ae84430e4e 0x23ea251c0250876) (w 0x128c3b0822917f2 0x110c21887270eba 0x52251c025087e 0xdc41d4863b0456)) (q (w 0x1154114805a896f 0x12c397451584a2 0x137a292c4430a47 0x152e27284cf1282) (w 0x10c4224cbf90891 0x145601285150876 0x522aac3bf0029 0x156610f8a31044e))) (q (q (w 0x2fac29889450699 0x6402c8559043e 0x137c324879500b6 0x133c21d825108aa) (w 0x156665785f288ab 0x1b9436d80170b29 0x10c42ac82a70e5e 0x145422a843b0886)) (q (w 0x116c4164559804a 0x10ec221872f0a62 0x10ec2ac81fb0d4a 0x1156012851508aa) (w 0x126416e83b11991 0x5222dc2510afa 0x1e643c981e90c6e 0x1b6c14f83470c06)))))) (q (q (q (q (q (w 0x24a4267857d08b6 0xcac02582510932 0x81a1a3c2510932 0x19222dc7190d0a) (w 0x18ec35182eb13a6 0x2dec0c48a8109e6 0x194c32487990f52 0x1c6434282510932)) (q (w 0xd3c428822909ca 0xc8412880250932 0x941a3876f08b6 0xfdc2de8c3e868f) (w 0x249425c83c10f12 0x18ec53582eb0bba 0x19b425b8a8109e6 0x1394267873b0cca))) (q (q (w 0x190a22dc3ef044a 0x541d4834f1012 0x11cc2358064896f 0x116c25b45158cf2) (w 0x94424c834f0642 0x1bc401287190d0a 0x1c643428207068e 0x304400a4559804a)) (q (w 0x5c26f86530e76 0xd1c37885590ede 0x1cac3428719065e 0x133c25184550932) (w 0x944221843b087e 0x521a3c0250862 0xd4c02443a38746 0x14bc50e80dc8093)))) (q (q (q (w 0x27ec3ae40dd8ede 0x21d432385fb087e 0x1f4c4284455804a 0x8cc31d84a38cbe) (w 0x24fc459801506e2 0x12c3b78303094e 0x1dec43a4559804a 0x3408982cc8ad3)) (q (w 0x44e19084a706aa 0x1a8c262884f0029 0x129c32487950226 0x12c3b7872b0606) (w 0x21c2b48b5510a2 0x1154025876f0ab2 0x1cac38386850e32 0x10ec2218347004a))) (q (q (w 0xb5c48a4113887e 0x31ca166c371073a 0x11944a542d788fe 0x139439284cf011a) (w 0x17c4012872f05ae 0x10ec3a5864285af 0x110c218861305ae 0x288432442d78226)) (q (w 0x1a7422ac8750ca6 0x12722acc7130cfe 0x542ac869b03e6 0x1566375802516fe) (w 0x173400e82e718b9 0xa8c19b833313e6 0x24642a685ef0cb2 0x121c376838109ca))))) (q (q (q (q (w 0xf1c01d454d8826 0x2f7c2a6829f0dda 0x10ec22180250862 0xb5c21d8559087e) (w 0x153659180148077 0xfd443989751371 0xe0c1fac43b0862 0x110c1b8897f0e5e)) (q (w 0x110c1fa872e8ab3 0x19243ca855911ea 0x541e984cf09be 0x19243ca855911ea) (w 0x9408984cf09be 0x57423043d38076 0x11f441688790526 0x1bd4372852f0a62))) (q (q (w 0xf4c2cf87568527 0x44c221803b0526 0x1d5a01dc2d70876 0x191a149c04b0e22) (w 0xf0443a874f0942 0xc0c118829307f6 0x1d5c27284a70642 0x129c0ed42938096)) (q (w 0x1bac14981db802a 0x1f0c3a142938e4a 0x5405783370bf2 0x14941908249077e) (w 0x10ec21883710196 0xcf43b043bf894e 0x5bc3a186f30b4a 0x12fa19ec0af08ca)))) (w 0xf04025833d061a 0x129c181832107f6 0x21d41178aaa861b 0x67b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53175123734155761282213933296629653540),(2,15975443371116569468969),(3,15089733908562725355524),(6,9445732883617782431840),(7,1026937276159164516),(9,38385830035745320741314566),(10,1277980),(11,17249050677),(12,5704785945),(13,1333122667057946629),(15,1387146622408237061),(16,974901),(17,1026937276964839561),(18,2080894),(19,125357748953229),(25,563007134804443189),(26,13208440781555660283999),(28,13909313446075120689169),(29,9371900858675374071849),(31,6653284013773255429744325292130308),(32,263424710015235690641528031507704436519818959939223556),(33,9740205152083120300036),(34,62870636594534725597626501),(36,7859218305040390496358),(37,2072672),(44,83571407069208),(45,954832945695694908),(46,1153060608398893261),(47,6450519345508564950321459521355800),(50,4203863354136755921038959919934955585469022214),(52,563014831385837609),(53,16979787800),(54,69827377725469),(55,11678236816),(56,138542827675688),(57,484579372508125134325294681740415988711428),(58,1711436583985127484),(59,9445795944457456451686),(61,7140141079375877066780975980380177),(62,30528955996465790372315142),(63,1513262256791060513),(64,140751716917332),(65,7708078258839841451017648329662470),(67,125358553505876),(68,131403519107230),(69,633897239908289924001361887329),(70,8707908163812768448712),(71,1711436583582408764),(73,1261023840260218888),(75,16980115552),(77,1531274456545337363),(79,10330361346456203501573),(83,9298023757608678400028),(86,12544240884268098887685),(88,1878056575655387141),(89,933444572279579254040194949126),(92,117108257234972),(93,140750441848985),(94,990909029500002437),(97,126035128849273411609108509),(98,117110136283164),(99,59485508687170330566049175120222748678),(100,85765463941141),(101,995364242830393397),(103,98966516015165),(105,121510329843740),(106,1261025489796145171),(109,563014831117656124),(110,8412670166847577882724),(111,1441187619047645225),(113,139093858582556),(119,15385147564608570531881),(121,3837337146331765317661),(122,6936691930377474965644),(126,95668317429913),(129,29233467464290236182259672241107335483384087674886),(130,1540371827162792023),(131,4237577200328290574749174374072902638150860806),(133,17181450428),(135,139103523315893),(136,1148548759480918113),(137,139653278408745),(139,12147957788),(143,990902431893364832),(146,17614096549201299611998955276435955718),(149,10920963424131706331161),(152,206714964451369),(153,9298023787846657548312),(154,51177813302347449751400553128401174534),(155,13134545706773861965860),(156,106115019997212),(157,88521357631584),(158,140750441906329),(159,95668317397088),(160,106113677910112),(161,12953493532),(163,88520954478620),(165,88521223315552),(166,106113677393948),(167,58488181990142461720803605288667316240),(168,4828678947240917074690014540583157855252791302),(169,106113677860960),(170,106114684665952),(171,572025879132938300),(172,403600492662010000414735384580),(173,284381915029606669505314079072358845856595209846046724),(176,1400935),(178,106115557138460),(179,468407350152470563),(180,13134568226422339739683),(181,572013784035156041),(184,25233784885),(188,62642404852657824492411137253416706054),(191,12685058088),(194,77379369982105933885259872),(196,4706083593994955180785727561736294),(197,905310396788842628),(198,11745386598),(199,1335398),(200,117110136406044),(201,31243254980791500466034391425187988982529960460316),(202,14295769269),(203,1031427680908845189),(204,1135006066506440733),(205,130307833176282),(206,435612610940489712093169573558107420983302),(211,1603340847884836905),(212,2629750),(213,16979574886),(214,129204093173904),(216,468427693264969753),(217,970648358311183684706502836230),(218,1603338098971222065),(222,15385147564608570753065),(223,15772459110),(227,206722413953108),(228,1736892),(229,37783433336941037450862633),(231,110628518978460326656745532),(234,77380034168492421222375595),(235,97317584838752),(236,8633995064186227630132),(237,12952797212),(238,16040419490),(239,17181302910),(245,12953264156),(255,1387164214124494877),(259,4686035998006391087110),(269,16980025497),(273,572010482547007513),(288,1950115817618579497),(292,9445791439210440949862),(297,12544240887016878350356),(298,138546787131441),(301,1062977070777671843),(303,139093858558005),(304,69827377766429),(305,563007134804484137),(313,30529029805961730265759748),(317,980563363679048020811007410236),(318,107598235323386771469148165),(320,1711436584656273473),(321,63144577091455758270603338431011692550),(322,11953940561512800755716),(323,11953940565911115702276),(324,1053962173867958469),(328,1482792),(329,4706043972961156735877946857390152),(332,954878033189175392),(333,1878056576125411405),(334,114861087508177387602346049),(337,179227241021511),(338,179227241136199),(339,1638599),(340,1630311),(342,15638241382),(343,1860085609063325748),(345,29139205824532),(347,16980025440),(349,32040223973972566092587012),(351,1134976933408055361),(353,17614238560735380040744109782501294086),(356,69827377799233),(357,71637488919836350890975380),(358,995415922695970912),(359,1824016129241743426),(360,139100368904345),(363,9371900858680474411049),(364,15302172804),(365,140750441619484),(366,15705260236),(368,1387164216272003101),(369,8032780027623971828217381907120222),(370,1026919678335574068),(372,1540295949585735711),(374,4686035998007800078361),(375,128452353245149422426816524),(376,1153052362061684941),(377,8560284664479895593158),(378,9445872502353325260902),(379,17180901478),(383,2576158204947540066547380898734086),(384,3925104035998024075335354814004311411514277894),(385,905329638778912864),(386,1153060607123488864),(387,17114718310),(388,95668317429856),(389,250093812170479054772102021124),(390,38552074505585593908791132844317810717),(391,1941692),(394,12986944727637813633041),(395,1513254010118275088),(396,1513262256791060496),(397,1153041909586640992),(399,571992890830880800),(400,14027399264),(401,472933492654088232),(402,4353791929502516191257),(403,9445723876415105015904),(404,206713085403177),(410,71335072380426779271536660),(413,8456552544),(414,69827377856565),(416,126041880452183827623092265),(417,17114833118),(419,139645023690793),(422,139103590645948),(423,119311307448416),(424,119311307055200),(426,119310501748832),(427,1531277205324603421),(428,119311239938145),(429,77379443800613471214829664),(430,1135012665723715612),(433,1878069769794723865),(436,1139536613565079654),(438,14966546529),(441,9445872497398072647721),(445,7221379650771432484256134839115782),(454,71952923294185351015167006252420333574),(457,16980090908),(458,139104127500388),(459,106113476567136),(460,121510733455456),(461,139103053766752),(462,121510732996704),(464,56631157776457),(465,139103053766684),(466,121510330736736),(467,139103053717600),(468,121510330343520),(469,35667148984237849472958489),(470,121509793472608),(471,954862078995406869),(473,15771984004),(476,13422633063),(477,3080245),(478,9298154428528259072029),(479,4645219027068141710219060409966633),(481,62642404860086673617076567532422791197),(484,1540295950257020959),(485,945892580172179116144766713887),(488,8634071620980302413876),(490,140202699612256),(491,122610244640864),(492,140202699120736),(493,3080232),(494,139652943790238),(495,1157564759123951713),(496,9445872505653202387046),(498,9298154425228381814848),(502,954868686199431232),(503,15301255205),(504,122610378874976),(505,977396031057952864),(507,8191345279406278180960),(508,9445732885817342558304),(509,9445732885816805687392),(510,983017483092685549858625626118),(511,9445723876418527690848),(515,141304358510688),(517,1581237),(518,37782916774054981961949209),(521,130857454583910),(523,116561118691414),(529,1026926275405340736),(530,1387141674135920659),(533,954873085051469896),(534,16040648806),(535,15638012006),(538,116561117773849),(539,554002134774620196),(544,1135023667216056444),(546,983017483092685556456836243462),(547,128108474212454),(548,127558718496870),(549,16040943718),(551,140203773485158),(553,5192923327525683288235206095699993),(554,38388006895668354980454406),(555,1603340298196131876),(556,117111410991145),(557,170629587782876749925640674607145818415992541190266886),(559,139102516682940),(563,10201563160),(570,16980123751),(573,15301681255),(577,17047478490),(582,9445723872017259946080),(583,980482062716517995919611920390),(584,140203772993638),(585,1153060608599924917),(587,1031441426146426982),(588,1026937276158959716),(590,10268835942),(591,9445804952208547512491),(593,3121406),(594,531464890955800596),(595,17248559200),(597,12987079838376353210385),(598,141302613811364),(603,959377228394397724),(604,983017480915942727563134345222),(605,314467902253604647370875969542),(608,17249067104),(610,1531292598487195673),(614,770135),(619,1540300898059345990),(629,1387164214124322841),(635,140203102093414),(637,7647094890176352277919867502862368),(644,99135754595085519187116040),(645,572013783363952703),(649,17114832998),(650,62642445476901781086098380736725909510),(651,17181450421),(655,1517738365204692998),(657,109959485063240),(658,900788102242238505),(659,11806479210458210705433),(661,206715098947657),(662,1053969871523193037),(664,139103590449254),(665,564564735668608990253872218172),(666,572013783833829449),(667,14351864145614343290884),(668,1751958535203815490),(669,14499438098204019703812),(670,14647012050793696116740),(671,119857371897885),(672,129757741351014),(673,1783450743219552262),(674,8449568158041042911296),(675,3837377677627759034388),(676,68726389776437),(677,572025879535558743),(678,14698381340),(679,3547417),(680,64878166130775),(682,1053963817161850908),(683,3252489),(685,140754468479085),(687,3350797),(688,29017208385589903601303558),(689,1765436344710070278),(690,140754602410128),(691,51177326524515450954035860108170362886),(693,3837359664329901973529),(694,3514697),(696,531481934996873257),(697,4353927053985891147849),(698,3984965149811873849380),(699,1860096055430594647),(701,468407350152544292),(702,16980484314),(703,4686036001307274739748),(704,3547421),(706,1135032458946773057),(707,1139541012484096084),(708,4686035991408918568989),(709,3547437),(710,1153060608667197536),(712,531481933855924260),(713,3547433),(714,9445872505103245181030),(715,12953550944),(716,468427691922890781),(717,1860043277261791305),(723,68725651185705),(724,1697925786243924028),(729,1261042532360593416),(732,40134926082068),(733,7647013179483818375758734172790820),(735,125357210992677),(736,4353900011494855540768),(737,129757740843045),(738,207996898847158477818741964804),(740,3252549),(741,15052993565896005427204),(743,3252551),(745,257522057164195006273020002312),(746,1769972933713297474),(748,933484170208747461083014660116),(749,106114684493920),(750,1783483732595408962),(751,262472305979671137239836409884),(752,37726427277001441591243411136820569280427650498564),(753,1837526928123854914),(754,14647012061241271173124),(758,140751716122676),(761,1062975420436652134),(762,32644834507279763912695876),(763,563009332753702937),(765,3383639),(766,1445724206372757533),(767,210564396335191),(768,14698422429),(770,1026937271796375576),(771,16979845277),(772,206714964729929),(774,37783433399993083984576541),(775,139103590490276),(776,1053963823135424608),(777,12953493600),(778,8560320691626773643328),(781,207266331271221),(782,3514721),(783,32988905840659),(785,6912925769),(786,3449189),(790,3383655),(791,11806353092076257017881),(795,1441205211434975261),(797,1711437685778513980),(799,9335106465120168443968),(800,2072757),(801,1081446),(802,8117414157133615890445),(806,1585320401457348625),(810,107605761608481292780314677),(811,14093884496543493054526),(813,931008289502789249691539644457),(814,140203102109798),(817,4237560836368020043798794636712737058754543622),(819,3383679),(820,633895425892231583163510210656),(821,139101174407205),(828,933445177628094913627862581308),(830,93091273075476257856364564),(833,9445723876418326364256),(835,974951),(844,11678294119),(848,35667148984234000980934681),(858,4648863258642112184326),(862,262470491963644309505084358662),(864,139098422247448),(871,14610393299268996825094),(877,129208187142246),(884,12148056213),(898,933444572279579254039859404806),(900,562985691106394132),(907,262473817026188621641226010630),(912,108203214755541697383882799),(913,228706338250793),(916,10201522200),(921,12617949347),(922,140754468831425),(925,1072094459851175063384188231686),(929,1387137825039949844),(930,1585320401457225760),(931,463926291318874132),(932,8449599696438547783828),(933,1031434827734229094),(934,12885876800),(936,6491133682618564365657779818700806),(938,4612217502563555573789),(941,63144820480364654344647222159787401222),(943,4612217502563555778620),(948,71945804071840637702660987189910020102),(949,7707625161601091249870353375412230),(950,940923894979776006243693699097),(953,14020097521897922011165),(954,1950115816813232169),(956,25569321001),(957,13909408028264097030150),(958,3416373),(960,1441187617638162457),(961,139102986608828),(962,4612235522460093218876),(963,4612235522460361752636),(964,3449141),(965,68725651456053),(966,1153060608667033781),(968,262470491963644302907209203716),(970,3416405),(971,2531446),(972,3547457),(973,14610114065644726198278),(974,1387155418501259269),(975,1387164214929825812),(976,1540199),(977,468410099401359392),(978,2761029),(979,4353900011494989856800),(980,3416445),(981,9297974253752610160668),(983,983017480915942727563469889542),(984,186930197864468),(985,1697910392007295008),(986,1387164214594281522),(987,1387141674136125481),(988,1441187617638187037),(989,262470492258837264976979705860),(990,14020088513048594620445),(991,2576128490155725788161253572739078),(992,59152755433118627688743013153593409540),(993,3547445),(994,140754468438125),(995,7707630123940087290879244191105052),(998,12987079838376689066016),(999,67627347935335),(1001,3449209),(1002,1351829),(1003,9335119975917640220700),(1005,139102516584601),(1007,468427691117486105),(1008,125908377051289),(1009,12986944728738130567197),(1010,139101174407316),(1013,16980418741),(1014,1062975420436349077),(1015,13909529643598461083672),(1016,12617949337),(1017,129758144053350),(1018,32039854998554296940249104),(1019,206714964615221),(1020,1540277),(1021,1474679),(1022,14611532742961547198524),(1023,1049449226176331828),(1024,8412440461270913384512),(1025,3800484188930382929926),(1026,206716105711717),(1027,3088725),(1029,468422193223901220),(1030,3416421),(1032,139104060407869),(1033,1603338098971279396),(1036,468427693265166365),(1037,1711437685778587708),(1038,27918254184),(1039,117110135390236),(1042,1387137825039949849),(1043,974888),(1044,20737605736),(1046,139103590187110),(1047,37783433399991434381697084),(1051,114859316620739711194136605),(1053,1139541010738348096),(1054,531460494184546336),(1055,30528955996465789566951449),(1058,1387163115082653716),(1059,1062977070777934025),(1060,12617900164),(1062,103372455308089273361375305),(1064,3080446),(1065,1139527266574532692),(1068,140754468831293),(1069,51176981730981642758366302125848461318),(1070,1711437685778645052),(1072,1603340847884836900),(1074,25233973352),(1075,11806353092075653038109),(1076,12953460894),(1079,129208187396292),(1081,129208187396198),(1082,3080319),(1083,1139510218238459944),(1084,140754468774108),(1085,105563317854232),(1086,3080279),(1088,11806479192865823236121),(1089,1153060607593291957),(1090,139104127525077),(1091,812120101642940577029481111569),(1093,16980123748),(1094,1387177408264028196),(1095,11363577188362316185625),(1096,1139541012484030504),(1097,9445804952208547586144),(1098,32988906012692),(1099,563003284097572889),(1100,42539190466608643548990252789333925916),(1101,3088665),(1102,68726255222825),(1105,8043735291420029780052),(1106,10920940892388331823109),(1107,468407350152544276),(1109,633895426002997624247709122656),(1112,140754468823233),(1113,9445723874768790487136),(1114,102762421346442267177754644),(1115,102762421346442267177951261),(1116,1261061226339966996),(1117,1134990673343651864),(1118,140754468692156),(1119,68726389776420),(1120,140754602418272),(1121,207264116547604),(1122,69824693149749),(1123,468424944620576788),(1124,59380540940329),(1125,3837359652233596502045),(1126,8523620439),(1127,117110606307481),(1128,1062977070777671812),(1130,1062975419631181956),(1131,130857454600294),(1133,229254349103124),(1134,56629211340841),(1135,1783461189855199238),(1136,98963093774388),(1137,328795761704058921),(1138,37782510914149717599756294),(1140,37783285677400813736468486),(1141,2535593385741528002288245692145670),(1144,13134550210374026240036),(1147,50583239565341),(1151,9445795941158921568352),(1152,9371900851525863833652),(1153,207264116547652),(1154,229254349103172),(1155,25233784919),(1156,311992929976338370547667189790),(1157,12618104424505784590406),(1158,114857324674156114800771136),(1159,531480284588482596),(1160,563000534983155732),(1161,563017031550206012),(1162,69827377725500),(1163,1697914238485733412),(1164,124830150736484893251608663),(1166,17113596000),(1167,3088737),(1169,14832853180),(1170,63473212966842433501781209536843579458),(1171,7821991513131512725544),(1173,7140254967139149950700523096711237),(1174,2576128491667288936085706539925510),(1176,206716105695305),(1177,414377898519330841),(1178,139098757693493),(1179,37783433399995283477897301),(1180,572025879401398364),(1181,1245287),(1182,68725181423645),(1185,140754468479129),(1186,186931809394773),(1187,206716105465897),(1189,4612235522460361695317),(1190,69827377856604),(1191,881506399244266231986502672420),(1192,13909331477518141128740),(1193,12953264224),(1194,13208945181965146710114),(1195,8052879221495280078494403580338182),(1198,1333105624627839001),(1199,13134568226422340206633),(1200,1053962173263806516),(1201,13134568225872584024105),(1202,933484170208175503930338607124),(1203,99516675203221),(1204,1153027620096704670),(1206,1261048030589820948),(1207,1053962173263904832),(1208,531480287541633097),(1209,6247291680113026476269107654213636),(1210,15369609417),(1211,1531277205727518740),(1212,128657491853352),(1213,8458074325399569353678930926125116),(1214,17114579046),(1215,139103590645813),(1216,186922681606164),(1217,141304223744064),(1218,186922681524244),(1219,4612235522459623194653),(1220,1026937271796539457),(1221,8117540287062857916569),(1223,141304223744096),(1224,99516809379901),(1225,1139514621720789020),(1226,153933775577095),(1228,1157564205341581376),(1229,11806353092076257058845),(1230,1333156206390673449),(1231,10330469437794794242065),(1232,4612068860683625078790),(1233,140754468642973),(1234,3837359652233596502041),(1235,1153027620096704561),(1237,22952001623),(1238,1139541009933041716),(1239,10330361344806667583505),(1240,1139541012483932224),(1241,10920940888539705581585),(1242,1053962173800874068),(1245,89464348029139843910148101),(1246,49851485797597188104150104043042242564),(1247,6085386435092216461833012491976708),(1251,14462684238689358585862),(1252,14093884494345342296155),(1253,186923151433795),(1255,56629748359208),(1256,1157550457016320096),(1257,11806208974137992618001),(1259,285878490688011993728165076280266468528448384411090950),(1261,113945944534659763609763887),(1262,1333122668668723236),(1264,572025877857476637),(1265,98962824921125),(1266,1139541012483833908),(1267,810731501515186228),(1268,8006792250477536354356),(1269,1603340298196131881),(1270,1878069771003273257),(1271,4612235522459623399484),(1273,14020088513050138386517),(1274,533626229108552894575460383807830130671622),(1275,572025877857533981),(1276,8449581680390435315910),(1277,188025011970135),(1279,13134644787616005505065),(1280,1026930678283706420),(1281,1139540462392541280),(1284,68726255263785),(1286,1540295950659674185),(1288,106113476534368),(1291,11806488217657465602079),(1292,119859720831134),(1293,99135754491495030840434713),(1298,12987079838376689066064),(1299,1153060607526346940),(1308,1736859),(1310,1441220604597878832),(1312,1703885830812074789711195846787076),(1313,1607853793696514108),(1316,12987070831177568067609),(1325,27716927495),(1326,1053968221517553861),(1328,11806353092076122742801),(1333,1711436583984922653),(1334,1603350193733673001),(1344,208915598762044),(1346,1531279404348055581),(1347,25233776681),(1351,107598382910851808959569961),(1354,881506399096678750456002289700),(1357,454917992216961065),(1370,563003283292266521),(1371,12987079838376621506589),(1372,486445941139071012),(1373,1711436585059000380),(1374,11363649242107258019859),(1377,13221798050),(1379,14020097521897922068509),(1380,1135012663307706397),(1382,954846687443263509),(1384,84628386370172851560062996),(1387,1711437685778587713),(1388,810717758425391156),(1390,12147990681),(1391,14093884496543895527471),(1398,1540248),(1402,1860051524202979401),(1409,266418961505873194946200660329892946460848943458877446),(1412,4353918045686252249124),(1413,139102986444981),(1414,4686035998007800537148),(1417,25234407476),(1418,130307497607292),(1421,14295670941),(1425,14698381469),(1426,129208187396260),(1427,15772123311),(1431,1139531112986681484),(1432,1697926886896476220),(1433,13909417055806397538366),(1435,93091273075476257856323604),(1436,138551350501429),(1438,15385147558008749203476),(1439,140754468577468),(1441,126038670718715002161111076),(1442,14093884498192760496190),(1444,572025879401398332),(1445,1697914237344882724),(1449,8412670144302153113621),(1450,125356406022196),(1457,572025878327336989),(1458,11068532868723171999785),(1461,3210026235789811359769),(1462,59380540940324),(1467,14020097521898660306997),(1468,1333105626238591017),(1469,1441220604597878825),(1471,572025878662783005),(1472,35667296643781374205567012),(1473,1139541012148289588),(1475,8117540287063193305236),(1477,1697926886896476225),(1479,572025879132938305),(1486,140204713017532),(1493,140204712960220),(1494,125357748199465),(1498,16979828890),(1507,905319193217540233),(1508,11678195856),(1510,1540369619549651041),(1513,13909313446075121041416),(1514,106114550341785),(1516,12147916861),(1521,572025878663045180),(1522,1878056576125411401),(1523,1135006066506440744),(1524,797202012210274340),(1525,138550545227837),(1527,1441187619047546909),(1534,229263006146580),(1536,206716105695273),(1537,64878098964553),(1539,1441187618913329184),(1540,1441187618443567136),(1542,11806208974137992650769),(1549,1540295950055694343),(1559,12618144960201368461385),(1560,1540300899468714051),(1561,125357748199527),(1562,1441205211435089949),(1565,1333101227386675208),(1572,3137640),(1574,129757741752521),(1577,1387144422915121172),(1578,982954919705794484848919207942),(1579,15369412765),(1581,1531340431739609141),(1583,954846693886558237),(1584,1139536613564973213),(1588,10920801280799883427865),(1599,1387155418501259283),(1600,53332018634781),(1601,1540287703718486089),(1602,227056064061513),(1606,534852968530387177594783252633),(1607,1081379),(1611,13208400238713586335751),(1612,1697914240901849129),(1614,531481937412890665),(1617,125906229338245),(1620,8449599696438547390597),(1622,12618104422306761334854),(1623,130307497566332),(1624,1441220604597706784),(1631,9445872493555621462068),(1640,4686036009553612054588),(1643,13422633061),(1644,12619041184773887942728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3400a86010905 0x129c181832107f6 0x1cbc3bd8850861b 0xefc186867b0e1e) (w 0xec14983470096 0x110c21d811305ae 0x2cf2186c431004a 0xefe057838f0462)) (q (w 0xe3c1eb83970029 0x2584166894d07f6 0x924181846508fe 0x12c37a84a70642) (w 0xc0c24642cd804a 0xf4443484a70642 0xe5e1c7806c8607 0xb3447f8303002a))) (q (q (w 0x129c02582490dea 0xa4c18686e50642 0x110c21882d70076 0xee08980250876) (w 0x541c784a31219 0x1c0462b82b70e16 0x8cc58687028527 0x234215bc4ef06ba)) (q (w 0xa4c15b870b08fa 0xa4e3a58701004a 0xade02583ed0e15 0xb3627789e106b9) (w 0x1c2c298894512fd 0x137c3248795059a 0x1bec14986e1056e 0xd1c218803b0e02)))) (q (q (q (w 0x94267843b0886 0x87c187403b8226 0x137c32487a910ba 0x944238465099e) (w 0x116421881130076 0x32bc42342938076 0x112c0458248859b 0x14c423e8595052a)) (q (w 0xb3439785250a5e 0x44c01d86150526 0xd1c21884430876 0x44e58d80148077) (w 0x25fa05ec0bd0015 0x8dc00a4293873e 0xb5e28f8316859b 0x12d207fc0ff0029))) (q (q (w 0xdbc074408b8116 0x3a60668161043a 0x52181c22f1341 0x8e411b876f0b12) (w 0x8de10f84990ea6 0xc361c5847309e1 0x38e05080a901c5 0x1a02187c02101b5)) (q (w 0x67a1a3c0211836 0x186c26f419f805a 0xd2c38a43d18042 0x137c32385fb04e2) (w 0x14b416e434b8042 0xcac147844d10de 0x13cc0dc820087a7 0x8421387cf0996))))) (q (q (q (q (w 0x10e41a4872687af 0x1114540848f07ae 0x934084802509ee 0x73406c8079026a) (w 0x89441e8259132a 0x18b42fd82a70696 0x194c2a787c30c8e 0xf4c26f86490f52)) (q (w 0x130408240798042 0x111406cc6cf004a 0xf4c01087270cf6 0x2bd436a41058252) (w 0x191c1a58019033a 0x137c32985930f86 0x41452d84390042 0x194c3e186470bf6))) (q (q (w 0x2841a5802109be 0x1a04311867a820b 0x8940828257020e 0x1ea432987c30696) (w 0x841e984df0c92 0xd841a341058236 0x2ddc3e389150a2a 0x6408284f7004a)) (q (w 0xa9c050834b044a 0x19243d486470bf6 0x4a401083d309be 0x1304012407980f2) (w 0x41e3f58756820b 0x194c39d89350029 0x19fc08386eb09ba 0xec3ab84cf0e26)))) (q (q (q (w 0x24d43ab41078a0e 0x1374329873b002a 0x1c4c283803b099e 0x171420841358cfe) (w 0x4d609a86ea839b 0x31a40d1803705ad 0x2b444cf82d6806f 0xdc0b182130122)) (q (w 0x8961e3874e806f 0x1374328861d07d2 0xd1e283803b099e 0xd1c01b82250e89) (w 0x4b4317824b049a 0x153c3cc86050cfe 0x194430e86530b26 0xec267810709ba))) (q (q (w 0x4d43ab823d0a0e 0x4d411e885303d2 0x1b4a01bc6d30eae 0x133c26e86530eea) (w 0x545358124820f 0x41c3758add08d6 0x19fc12b85c1049a 0x1e6438989db00b2)) (q (w 0x1ea427a82eb0ca6 0x13943c384dd0c92 0x1b4a083c4cf006e 0x1b4a083c10703d2) (w 0x41e28381070076 0x2352092ca1b0e49 0xa1c11d8125032e 0x1b3c00a85610b92)))))) (q (q (q (q (q (w 0x2dec3ad88a5049a 0x274c27a82eb03d2 0x164c3d4856d08ca 0x19444ed87870f32) (w 0x214401d86530c92 0x1bac2f683df0da6 0x141c389867f04a2 0x102427284ef099e)) (q (w 0x49601b8229020e 0x255c3cd86cf0f4d 0x276c3cc87c313a6 0x141c428803b0ca6) (w 0x41c09286d3099e 0x19fc38980370452 0x133c11485328077 0xde01b803b0ea6))) (q (q (w 0xee1048a410401 0x1d5a083c2d10029 0x200c45f85ed0a42 0x5cc01b80250cfe) (w 0x6aa092c7530da6 0x28243ab4135806e 0x1d4c3698125026a 0xe0b78002824b)) (q (w 0x9209ac5190049 0x6ae09280370cba 0x4940d5844710e5 0x26d41b5897c844b) (w 0x4940d58975044a 0x520d5c037004a 0x13042f642258476 0x194c1208037004a)))) (q (q (q (w 0x6ac268843b09ba 0x65c45140378da6 0x1bac10a8b2318c2 0x89c1108757002a) (w 0x496092821f0452 0x1e643e185930205 0x13742e08653024e 0x1344389867f0dd6)) (q (w 0x7a40d5843b006e 0x40c56e80e88207 0x7a409289a50d3a 0x6ac369843b006e) (w 0x10ec0f485c0806f 0x239436340e989a2 0x19ca081c9c703ce 0x40c33a820102de))) (q (q (w 0xb9c12c82570baa 0x139c3cc87c304de 0x1d7c32989030992 0xe0426f891301b6) (w 0x58c15684208207 0x25ec22181c10f9e 0x11942c581790de2 0x74093805104ea)) (q (w 0x29842f1855f11b6 0x74c0e886530f32 0x19d40f4883d138e 0x1d7c48182e70baa) (w 0x272c06d891309ce 0xe0426f86490f2a 0x14636380370206 0x19243ca89cb11c9))))) (q (q (q (q (w 0x18c12741258702 0x16c4028812500c2 0x139c17381030baa 0x244c06d875f1206) (w 0x19243ca89cb00b6 0x14601b838109be 0x142030c51b0049 0x442028c7fb0452)) (q (w 0x2410a8bb503ba 0x18e02886f5047e 0x2c9425684b10089 0x12c425780448207) (w 0x1bc0818ac30832 0x2584593800901fa 0x262423e8c6109fe 0x2c8c07a8063004a))) (q (q (w 0xdc00c8691016a 0x2602886f5047e 0x2ed410a80e50359 0x2402b805312c2) (w 0x14437a823f1646 0x8fc10a83b30013 0x8fc0ec80510dea 0x1bc02a80510dea)) (q (w 0x14e11f8848808b 0x1bd402986070089 0xcb2022c00900a2 0x1a4407e8045165e) (w 0xdc02886f50032 0x14437a823f1092 0x26b45ce40098012 0x1bd420480cf1202)))) (q (q (q (w 0x1b1a022c00900a2 0x1e64022821f180e 0x2400a81270ca6 0xd0c01240459626) (w 0x1f8c1e080450c0a 0x1bd400c8009002a 0x2c4c328861d00a2 0x23140124009806e)) (q (w 0x11400b851a808b 0x14e00483c1006e 0x1c7434480410db9 0x1045bc86dc8083) (w 0x194430e859312fa 0x88463f879d0782 0x8426f86530f86 0xdc110805b004a))) (q (q (w 0x106004805100a6 0x150c0e889bd16c9 0x29842f2811d0aba 0x37c60481e902de) (w 0x8843ce86dd0f6e 0x320402886890e3a 0x194c2c587c30f32 0xdc004802109be)) (q (w 0x271c0e889be80a7 0x237c41e8257025e 0x7dc2f2853b0aba 0x15611080210402) (w 0x1540b789ab0da9 0x1e6432385fb1902 0x88463f879d0b16 0x8426f86530f86))))))) (q (q (q (q (q (q (w 0x8fc32281c080af 0x298435a811503a2 0x37c60481e902de 0x272c04883710d96) (w 0x320400a8057130a 0x1e54329858b0f32 0x141c01084df0c92 0x19ca02bc221008a)) (q (w 0x1d1a016c02d1876 0x1b6423d83ef00e6 0xf9c1b88bab0a26 0xb402b811d1812) (w 0x1e64110879d18fe 0x203432985930f86 0x137c328861d0c92 0x10401b80450042))) (q (q (w 0x1772004c0530012 0x25dc102833918aa 0x10616a852c805b 0x11605580990f21) (w 0xdc00c80090d81 0x48405082b280af 0x2304193856480c7 0x4a4367802513a2)) (q (w 0xdc1d4868504ba 0x840d440738032 0x1cc3cb84448133 0x5411080210132) (w 0x1dbc38c868500c6 0x28f2039c251012e 0x1dbc01080730352 0x1b62039c251012e)))) (q (q (q (w 0x244a039c07303d2 0x15cc15084c70326 0x15b432385fb1866 0x73c48e84df0ca2) (w 0x1d741a7872b00c6 0x2a043cc8019006e 0x18e432487a90442 0x137c32987c3088a)) (q (w 0x1a1438c802100e6 0x7b424740738a0e 0xd8441e82590a1a 0x139448a87c70f36) (w 0x2a04039802513b6 0x1a140318221088a 0x191c33380190e32 0x1ea432987c30f32))) (q (q (w 0x1ce01084df0c92 0x94403980970edd 0x56c49a876e80e7 0x96421288b9014a) (w 0x1f0c2a787a90c3a 0x194c32486510f32 0x1cc09684df107a 0x88401086850e32)) (q (w 0x1ce03180150032 0xfa421e82b10ca9 0x16cc08485530086 0x5f403180550a6e) (w 0x162c41e81e903da 0x194430e8649101a 0x2654212879904b2 0x1e7c052812d0a9e))))) (q (q (q (q (w 0x194c3e187b503ee 0x884039802109be 0x10c49a871c8087 0xf4403180150032) (w 0xba446f404380e6 0x20f409480d880ab 0x1ed42f2802100aa 0x25c344871d0442)) (q (w 0x2941e882510086 0x237a02ac0730f3e 0x15412b82590236 0x1c7411087b50bca) (w 0x94402180970d12 0x1cc3cf80a507a2 0x194c3cc86470bf6 0x10c04b83d10ec2))) (q (q (w 0x1b7202ac07304a2 0xf4402a80638262 0x9440398043012e 0x1df4324806280ab) (w 0x10c04b83d100aa 0x2442021c25100e6 0x1561b883a90192 0x1fb2039c3d50049)) (q (w 0x13cc232820902c6 0x19243d487090992 0x8426f86530f86 0x88400c80370086) (w 0x118c4aa818e8133 0xb74218800b035e 0xcac20d8295052e 0x18b40218099068a)))) (q (q (q (w 0x6401b80550c8e 0x1f0c10481630996 0x132427984650ca6 0x19243d482210e12) (w 0x107a02ac02109be 0x13cc2328055067e 0x19243d487090992 0x1f0c110820902c6)) (q (w 0x10c01084df0ca6 0x10c03c8019006e 0x8426f86530f32 0x22e202ac019006e) (w 0x2654187834b0cc6 0x1f0c212854f025a 0x137c32487a90ca6 0x15611080550042))) (q (q (w 0x28407881b70411 0x194c00a87c30b02 0x137c1b883b5107a 0x94404b897f025a) (w 0x6401b82210042 0x24ec32e40798086 0x54009802507a6 0x6401b804301a2)) (q (w 0x15403c871d0d12 0x4b412a883c8027 0x15403c82210042 0x1cbc0108c02812f) (w 0x6401b804307a6 0x1543b0807900aa 0x14940ce409980f2 0x1e643e185930dba)))))) (q (q (q (q (q (w 0x197401288750ca6 0x1e438e86890132 0xf4c00980eb00aa 0x6401b8043012e) (w 0x10e18480148027 0x262a02ac9a30029 0xdc380407986a2 0x16e02d8036812f)) (q (w 0x1fca04cc989006d 0xab412440c988f2 0xce1178032819f 0xc8a06cc4e50a1d) (w 0x9bc3dd40df887e 0x3c62698cd081d7 0xa6a07ac4d90ae5 0x129c33440fd8716))) (q (q (w 0x44625388aa8207 0x27d208dc02108a5 0x13ec02541258796 0x4be29080248253) (w 0x920adc5290049 0x12540124179860e 0x65e24d80248327 0x920cec4910049)) (q (w 0x101c01241a9889e 0x6b61ec80248357 0xf72012c51d0049 0x141c1ef41af8a0e) (w 0x3960728014836f 0x52073c0e70029 0x2dc00a41c1876e 0x73e1228014816f)))) (q (q (q (w 0x520e8c2470029 0x51400a41d3876a 0x5260a48014828b 0x52060c0c10029) (w 0xe7400a40b5816a 0x7761d6801483b3 0x520a5c14b0029 0x3e400a413b8276)) (q (w 0x3de07b801481f3 0x3d200ac0fb0029 0x3ee24381790802 0x8060a581d907f5) (w 0x1c0a11dc1dd12dd 0x25ba11fc3c11906 0x30400542458746 0x11c05a80e0848f))) (q (q (w 0x3e205ac643008f 0x704122424981ce 0x93e0e98500848b 0x34a12ac36d00c1) (w 0xd1212bc3710186 0x4d212cc0b901a6 0x2bc1c941a98352 0x4c423285d90a06)) (q (w 0x1c1c21f81770aea 0x1da12ec01710f2 0x25bc064844b03aa 0x10bc05783a30382) (w 0x4c437d84651186 0x10fc0bb807d0aea 0xdc402580170cee 0x57c064407784ba))))) (q (q (q (q (w 0x2bc1d182dd030e 0x14c419a805d0056 0x1c1c41d82ad105a 0x7ec12e837100ee) (w 0x31340454077802e 0x24ac38b407d855a 0x203430e8a950e06 0x19440fc85fb0f86)) (q (w 0x15ec32386530c92 0x10bc37d894702ce 0x1c1c21f8177093e 0x1144064844b00fa) (w 0xec41cf863f1362 0x12c010867706e2 0x1de03b8097002e 0x5dc27e84650ae9))) (q (q (w 0x1dc43c8707087e 0x2d2417b4077802e 0x32603b870b087e 0x110c37d83d3056d) (w 0x7ec18d8b4902bf 0x29a0c3c0770e16 0x11dc4b781870eaa 0x84064870708fe)) (q (w 0x61e23280770e16 0x2ce21f80b310c9 0x3dc0bc80e5035d 0xbe416982f107f6) (w 0x1064046802b0532 0x24415681470a82 0xaac065832f0412 0x196c32987c31132)))) (q (q (q (w 0x1dc38580a7030e 0x1b6a015c1870b86 0x31341958a5d054e 0xac04b835104b2) (w 0x1dc0538187055a 0x1c2c23780c88057 0xae015870700ee 0xbda046c38f01e5)) (q (w 0x32633b86f90166 0x10403e8b7f02f1 0x1be433b88e5012e 0x2a042ee407d855a) (w 0x1ebc53584f50722 0x194c32487c30f52 0xbdc27286f90cee 0x32e03b870b0056))) (q (q (w 0x110c15b8c4d0df5 0x1c1c03e80cb09ba 0x7ec0c3802b0192 0xae03b870b0042) (w 0x10419581bf12dd 0x278404b4041855a 0x19dc05987070082 0x10415b407d8df2)) (q (w 0xcc442d404183f6 0x1ea41048a9509ea 0x194c32487c3101a 0x1c1c21f817709ba) (w 0x1be433b807d0082 0x41427280d10042 0x10603b870b0056 0x29c01084650ea9)))))))) (q (q (q (q (q (q (q (w 0x1f603b870b0082 0x2ce1568c4d11ad 0x2cc383843f11d5 0x6dc04b817900fa) (w 0xac02080a711ca 0x1be433b80770e16 0x38c053402b8042 0x194c3e182090142)) (q (w 0x10601081771802 0x1c2a03ec8291049 0xac3498ab500ee 0x2cc03b80a68167) (w 0x10fc0bb857480ef 0xce44c085ca814f 0x2a44478175000e 0x34c3a44007884a))) (q (q (w 0xd3c24b87d5104a 0x19dc1558007012e 0x59c03b86930df2 0x19243ca86530f86) (w 0x1194053870709c2 0x2572003c0210056 0x1bec015869302de 0x1384059c6530b26)) (q (w 0x1c1c0af80070042 0x1dc0fd8465014e 0x1dc0fd82b6800f 0x1bec059894680ef) (w 0x1c01080770be6 0x194c2c9895c800f 0xac34987f700ef 0x29e003870702ee)))) (q (q (q (w 0x2ce329838d0c91 0x8433b832f09c2 0x3241d580968193 0x1c1c21f8177014e) (w 0x840158693000e 0x29e2178892800f 0x17542e68cd90e05 0x29b407e8b0906f2)) (q (w 0x12c385846f129a 0x19242fd880d08ae 0x10fc0b984e10c8e 0x1c2a064c4cf0df2) (w 0x201437840cb8096 0x140c1b8897081e7 0xe0c4b840f78a5e 0x133c07b81cf01fb))) (q (q (w 0x1bac37286f113ca 0x73c28140f78096 0x140a0afc3710706 0xb820bac1cf0382) (w 0x5d445b85f90f86 0xb74025852f0902 0x88c09e86a2830f 0xe5416e823702ea)) (q (w 0x14bc17a804b030e 0x88c4a1806a830f 0x5d40dbc04b0a5e 0x3dc0c389b50b0e) (w 0x5d20c3c52f05ea 0x1c94240815f11ee 0x12c07b818705ba 0x2cfa07bc52f05ea))))) (q (q (q (q (w 0x3dc16e852f0486 0x11e40af897081ef 0x14bc267804b01ee 0x1bc411b84fe82eb) (w 0x5d429784790f1a 0x5d629782f501ee 0x2c0a0c3c25f0411 0x94412f80e3036e)) (q (w 0x192440686530f86 0x19fc38984cf09b6 0x5dc0c381bf82ee 0x5d437587530da6) (w 0x133c26d86530f86 0x22c218878d05ea 0x11e402582d50896 0x4f20bac52f01ee))) (q (q (w 0x176434b80af039e 0x57c0bb81311266 0x1b9439587250d9a 0x3dc23c878d02ea) (w 0x3de29782f50096 0xe8c34b81450491 0x24405780a9039e 0x103c542827282eb)) (q (w 0xe8c232809b015a 0x220c3c6817306e2 0x1e5440681750dca 0x14bc5d68c010c92) (w 0x1b3433d872b06be 0x1c9407b852f05ea 0x2ff44414175899e 0x259459b41878a5e)))) (q (q (q (w 0x1f0c0c386e502ee 0x2eb460086530c92 0x1c9426781750d9a 0x5d629782f50e56) (w 0x2cdc3a182370a99 0x8426d86530f86 0x6fa0c3c46507de 0x3e20dfc0211612)) (q (w 0x2bc07381450746 0x6fc3a9823716a6 0x11941f781870122 0x73c1d1850281cf) (w 0x8e4491850281f3 0x1bc2073c52f01ce 0x9e44a840dd81ba 0x26b426781731802))) (q (q (w 0xe8c07c888308ca 0x133c4b840f98a5e 0x14bc2f684ef01ba 0x39c2f680f90706) (w 0x14bc17a804b175a 0x21da06ec17501ee 0x1e34232867306f6 0x272c363852f04a2)) (q (w 0x136c3248795101a 0x39e0258383099e 0x3e60e783a30a01 0x21da073c52f01ce) (w 0x9440738a01087a 0x3740ba80f705ea 0x24c2073c52f0bda 0x2bc36c88b5100e)))))) (q (q (q (q (q (w 0x12c29780f90042 0x5d406e80e70da6 0x37629782f501ee 0x6dc29781cf049d) (w 0x174225808a81cf 0x12c2ca847d055a 0x22e07380dc80bb 0x39e297855b129d)) (q (w 0xe1c027827705dd 0x1e3465f404f88e2 0x14bc06e808b0472 0x37411c8a270afa) (w 0xd64160408b8a5e 0xa3425a842d027a 0x14bc1f082dd0902 0xb7206ec42f0096))) (q (q (w 0x14bc06e831d1162 0x63c22f808b0016 0x3763d984de8117 0x22e045852f1179) (w 0x8e1608023058d 0x8343f2802918bd 0x3de48f87cc8053 0x151a045c2390115)) (q (w 0xbda07cc27902e6 0x165a0bac52f0116 0x6f4391418782ca 0x13943c241b7887e) (w 0x8cc2bf41bf899e 0x920e0c70b0e0e 0x5541f881d5832e 0x136a0aac4a704da)))) (q (q (q (w 0x41401242378b52 0x976113805a8493 0x66a13bc2790be9 0x12c36e419b88ee) (w 0x11740828134851b 0xa5602582fb090a 0x192427084c30be9 0x1d5c21e8279120a)) (q (w 0x17b214bc72f0ede 0x9de261802104ee 0x137214cc36500c1 0x1b2436582330786) (w 0x8da153c6dd0db2 0x6b401242b18452 0x6b443442b390d2 0xa640cd82948583))) (q (q (w 0x6401b419b820a 0x253214cc059052b 0xb1e0cd846506e2 0x2192003c0070d91) (w 0x2c543b7872f087a 0x277438542d18096 0x132c0ff86f50c26 0x1f0c2c9880d12be)) (q (w 0x5cc16886530c92 0x1cbc21e819b0dba 0x2c5414b80d30ede 0xdc42328367058e) (w 0x8b42ba41ff8096 0x10fc23286130dea 0x2c543b786dd02e6 0xa5e1b382c70096))))) (q (q (q (q (w 0x2ae430986a10de9 0x10fc0cd84cf08ca 0x2c543b786dd02e6 0xa5c069875706ce) (w 0x1d82168c2c70096 0x10bc32380230aee 0x10fc19088c909c2 0x341e0804b0ede)) (q (w 0x53416886a706aa 0x129c36e829701a6 0x2c540cd84cf08ca 0x12c17d8367058e) (w 0x1c2a011c1ff0642 0x2c543b78023057e 0x12c0cd8367058e 0x1de03b89308047))) (q (q (w 0xd9443481af02a9 0x66e39d865282ab 0x3fa0ffc43f0db9 0x8941074027804e) (w 0xa5e3ed809881ff 0x1b5410787b90189 0x1e64096823d0132 0xa5c02c88750ca6)) (q (w 0x1f341b88782857f 0x4b4328861d057e 0xa5c02c809910ea 0x16140258585047a) (w 0xa5e062820e80b3 0x30d402542bf83a2 0xb4e60083da85a3 0x1c64342873b0db1)))) (q (q (q (w 0x141216ac3bb0ca6 0x74c19583930afa 0x16416a86f085c3 0x159a16ac09905c2) (w 0x285c4cd84ab0496 0x1f0c30e8c311836 0x194c32885fb0f32 0xf1c1dd831f0c8e)) (q (w 0x92e1108127099e 0x133c169819b0da9 0xb8412587150d02 0x1e643dc86c68337) (w 0x66c376887d0ca6 0x164170812705aa 0x9620cdc04b0132 0x9f40594027804e))) (q (q (w 0x5dc54d873b0076 0x194c3e180130442 0x133c26e8649101a 0x1dbc37a81ff0dba) (w 0x1640cd86890e3a 0x4d202cc099065e 0x9b20cdc17902b6 0x1bb20f9c1f302b6)) (q (w 0x4d20ffc7030026 0xc4c027424b8326 0x9660bc8024809f 0x9b604f889b09c5) (w 0x138a07cc44301f1 0x275a07bc12301ee 0x199c328861d0796 0x2ccc07942d58c8e))))))) (q (q (q (q (q (q (w 0x129c00642e989a2 0x27b432442ef82a6 0x12c37a80f30de2 0x195a079c2e909a2) (w 0x134402583c70bfe 0x1b94188888685d3 0xbac08f83fb125a 0x87c31d885d06e2)) (q (w 0x1b8c0a984a7027a 0x15b432487a90cea 0x134421d84db0ca2 0x2dec37042f18782) (w 0x1444244848b05e2 0x199c3cc8b4501b2 0x1bd426d86470ca6 0xba621d84d105d2))) (q (q (w 0x129c1fd80230969 0xa6426286e1029a 0x1ffc19083d30dd6 0x24b2178c6910812) (w 0xf428482df0072 0xbc437282a1064a 0x121c244848b0782 0x15b45a280d90a22)) (q (w 0x192432886670f2a 0x19d437188750c8e 0x1a44079843b09a2 0x312432b403985d2) (w 0x10ec01c86f50096 0x133c60140398d8e 0x216400340d98dca 0x186c3858479002e)))) (q (q (q (w 0x34c05e40f38e0e 0x3ce07983ba817b 0x298412080bd1759 0x1e640c786d90ea2) (w 0x1a1411080990f86 0x1c6433c80650e32 0x18ec1758b8b0d0a 0x4c1108b7710f6)) (q (w 0x19243d480f300b2 0x19622883bb0ca6 0x3a05ec0e5042d 0x12f2079c0b7018a) (w 0x2eb423d832102f2 0xb62120c1050862 0x3cc07f42d9808e 0x21f43ae40f384a2))) (q (q (w 0x1ee42de87d301ff 0xba636c80f3024e 0xe9c3b7837116c5 0x92a175c0f305d2) (w 0xe9416e82eb13a2 0x2b0a174c2e90732 0x84403c82eb82ba 0x9343b542f1817e)) (q (w 0xd445d688ca849b 0xbac1a242f586a6 0x1b640f4821105ea 0xba40798227017e) (w 0x89c0f48b6a85d3 0xba435186d901e6 0x86c00742e98eba 0x2422007c25105d2))))) (q (q (q (q (w 0x49c08c87a9011e 0x20f432484e909ce 0x1334269887d1226 0x89c38c81e90eba) (w 0x1dbc1c782510932 0x3cc1748037001e 0x8d4383400f8db2 0x145c3834037801e)) (q (w 0x52403740f3801e 0x9040bc82b28293 0x6145d6421b8876 0x9840ad41858876) (w 0x1c1c09c800f0e0e 0xace37480f3001e 0xde15980370419 0x1c1c01b84a701e5))) (q (q (w 0x5344b44037801e 0x43c38340e581ca 0x3e01b876f001e 0x2201bc0210755) (w 0x1c1c007804b00aa 0x3a436c40559116 0x154093813502f2 0x13bc02c86f10442)) (q (w 0x222c383800f0096 0x15600786f1002e 0x34c1a880b9004d 0x6ac1668268804f) (w 0x1a1447440f3829a 0x1543b780210e32 0xb72087c00f0de2 0xfe434180730496)))) (q (q (q (w 0x1d4c069835113a2 0x4c3518147021e 0x3cc00786f10e0e 0x1432980fe81e7) (w 0x1b6407980550ede 0xb6a002c00f0de2 0x16002870702b6 0x1ea41fe8a8104f5)) (q (w 0xe1432986490f86 0x1435185a709be 0x1c6434286d907de 0x1543b7822f0042) (w 0x16079800f0de2 0x12da079c0210ae1 0x12640798bad08f6 0x1400786f10e0e))) (q (q (w 0x129c16d40f38db2 0xb344d381a281ff 0x219401e86530b26 0x34c45981850e56) (w 0x3fc35183030ea6 0x1a14079814d094e 0x1402a876f0e32 0x3c37883ef0db2)) (q (w 0x1a14103870681e7 0x1402a876f0e32 0x6c104410f81e6 0x11ac3e185930f22) (w 0x7e406d865308e6 0x238c26d8b4903ee 0x1c64342872b175a 0x3cc1f786d90042)))))) (q (q (q (q (q (w 0x1bc402a876f045e 0x62a00dc005001e 0xd4c02380e1019a 0x43c0a280b90036) (w 0x8bc0798be30ea6 0x1dbc00786f1000a 0x1154351401b80aa 0x1c6434280f30036)) (q (w 0x3c37880550ede 0xa246464005800a 0x65c0c981ad00e6 0xc841aa813500c2) (w 0x314c07688368037 0x194c32487c30f52 0x8c401084dd0b82 0x75c1ff40ed83d2))) (q (q (w 0xc840bc80a7058e 0x2eb423d824106aa 0x1a8c4e883ef01da 0x1543b787070026) (w 0x1b64002800f0de2 0x254c03e86a281db 0x1b6407681ab0436 0x1400786f10042)) (q (w 0x3b60ce813e80fb 0x1c1a079c02105fd 0x1b645d680f312a6 0x3c378800500fa) (w 0x2192079c6850e32 0x1a8c412877d0c92 0x1bc436c8bad01e6 0x3ce03e8005001e)))) (q (q (q (w 0x12ec1a7832108b5 0x1c6434287070932 0x1f400786f1000a 0x43e07980550ede) (w 0x47c00680cd02a9 0x129c128880106aa 0x3cc36c8321021e 0x21941b88184801b)) (q (w 0x1df432f86490c76 0x27843a988250f12 0x43c253800d0d46 0x1bc400282310db2) (w 0x1f402a876f001e 0x3c2d386f0801b 0x1dbc002800d0712 0x2c22002c6d900aa))) (q (q (w 0x29a006c46f0e9a 0x8c4b781931192 0xc841ff81d903ba 0x41400686fb06aa) (w 0x36002846f028e 0x1cc007c24b12dd 0x51c082868307f2 0x3404b835101a6)) (q (w 0x82a006c6c90b7e 0x1b1c0bf80b705b2 0xa7202ac0050066 0x138c324880d0f52) (w 0x209c11b407d84f2 0xd5419083ff06e2 0x51c082807d0d9a 0x37c131822908de))))) (q (q (q (q (w 0x9a03ec005001a 0x1f404b835100aa 0xcc13186c702fe 0x51c002800d01be) (w 0x9e0e88500801b 0x1563be86490261 0x1f6025880b0ec1 0x1c2c0f48173087e)) (q (w 0xa3400680050096 0x1b04353400d801a 0x173c2f58318814f 0x15b415289b3057a) (w 0x18a42e9838b0b26 0x130c26982770c56 0xf413c8b09082a 0x11bc464843f02e6))) (q (q (w 0x2d2c3a684e081e7 0xc8421784bd03c2 0x23240bc80f30df6 0x11bc21f8173012e) (w 0x134c03b40f3820a 0x1a4c0b986fb0e06 0x12f40f08b4a80ef 0x1d34211842f09c2)) (q (w 0x4ec0a5806f032e 0x34c03b83211166 0x5cc237810501e6 0x343498005087e) (w 0x282403e406f8196 0x5cc21f806f03d2 0x207c21a406f800a 0x3434780130d8e)))) (q (q (q (w 0x3a006c06f0d92 0x13bc1f28399074a 0x234381400f820a 0x1bea037c6e1087e) (w 0x1c0c154852b0036 0x9d4208880d0c92 0x10040bb843f068a 0xd44370800f020a)) (q (w 0x822007c06f012e 0x3c048801b80aa 0x3e370823102ee 0x3c34980a10035) (w 0x1b840bb8231000e 0x1f0c232867c801f 0x10fc09886530bb2 0x263c057801b82ee))) (q (q (w 0x119410f857480ab 0x15404b858d060a 0x263c3708177087e 0x1922007c00f0e16) (w 0x134c27080558186 0x14037c43f0e06 0x1de0068097071e 0x1dc1d2824b0c21)) (q (w 0x34007807705e2 0x1c0a007c105000a 0xe3c051843f118e 0x14037800c80ef) (w 0x10540b4871680df 0x5cc23789eb0126 0xdf433b86fb007a 0x2034329854f00de))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c26984e10c92 0x10fc0078693001a 0x9cc4ff407d800a 0x22cc08a80d5013e) (w 0x19242a7880d00fa 0xe441be84e10ca6 0x1c0c03784d306e2 0x1dc04b843f0cee)) (q (w 0x14006800f0d26 0x1bd2007c0cb020a 0x2824007406f8096 0x3ec09a4077800a) (w 0x1d842698c9c80fb 0x1dc0258005087e 0x11b411b400f801e 0x3bc40e40778722))) (q (q (w 0x24e5358044811b 0x1e4402281f9114d 0x5b40c08a6b1576 0x1dc32487050f52) (w 0x5fc467407789ba 0x37c41382b0815f 0x1b240068097071e 0x30e002846f001e)) (q (w 0x1b54269807d054d 0x3c364800d01be 0x30c197800509de 0x36007828d020a) (w 0x3e118802100ed 0x95c20a827500f1 0x1de2378173101a 0x66a03cc2350429)))) (q (q (q (w 0x14237800d1192 0x30e219819a80fb 0x15d2077c17f0215 0x1b1c0be822f0186) (w 0x14237807d01de 0x154203ec00d0356 0xf043b084d3087e 0x18403e80050dba)) (q (w 0x9aa03ec00d0356 0x222061c14d059a 0x4d413482670282 0x3411c800d0356) (w 0x6f4324400d80fa 0x1c2c1ae838f09c6 0x1421f800d012e 0x3264271407d8d92))) (q (q (w 0x22603e8005087e 0x11bc11488270ebd 0x3400280890dba 0x1b8203ec07d012e) (w 0x10fc37c8677001e 0x1c0c2698068801f 0x1c2c00787f9043e 0x34002835d0d92)) (q (w 0x145f5889c801f 0xdbc29f4089801e 0x162c0e181a5043a 0x8941c482810cca) (w 0x34002846f03d2 0x3c5ec820f019a 0x1f405f821102c6 0x1ca404640898112))))) (q (q (q (q (w 0x3c0028089087e 0x1da41e487608113 0xec093886703ce 0x1e643e1880d04fa) (w 0x194c32480b30bf6 0x10fc54d8c010c8e 0x1bd4010822102ee 0x1a24197800d000a)) (q (w 0x245c43e403b8e3a 0x10fc10881630ec2 0x224353803b017e 0xee007807d000a) (w 0xb4c3248b430b75 0x11bc0198cd706a6 0x2f9c363802102fa 0x1b74002868f00fa))) (q (q (w 0x1a3c057800f0076 0x138a007c07d0076 0xd741c4843f00aa 0x12019c005001a) (w 0x1e8a019c0331412 0x3140f4843f17b2 0x4b40688441000a 0x1c2c00986f5001a)) (q (w 0x166201dc033001e 0x1c2c01d8055887e 0xce00680050066 0x1b2400982910d8d) (w 0x952007c00f0066 0xce1c982171306 0x9e01387d709fd 0x3201dc9931306)))) (q (q (q (w 0xaa019c00f0066 0x92c31f407d9192 0x11944c184fd0113 0x8b440c809700fa) (w 0x26c203ec43f0dc2 0x8f427f850106ce 0x260c006800500fa 0xce3498033001e)) (q (w 0x1f609387fb0b81 0x13f2046c39309fd 0x74c09783731706 0xcc007800d0012) (w 0x10fc03e40ef800a 0x3400280ef044e 0x1aa03ec03303d2 0x154007807d020e))) (q (q (w 0xce00680050066 0x53a02ac0a90035 0x18744d7897708ae 0x19442a78795101a) (w 0x48c27186530c92 0x151c13f8383107e 0x1f621f81730146 0x1b8401d856b0e05)) (q (w 0xee4c1843f00aa 0x26c2020c25f0081 0x8f4077c4ff144e 0xec04b80410dc2) (w 0x4bc280403b9306 0x25c3d181d3043e 0x6409681e90b32 0x14019843f0076)))))) (q (q (q (q (q (w 0xb5a019c00f001a 0x9fc3f183eb0212 0x2f94482861d05a2 0x19440f281ed0f32) (w 0x138c46586530c92 0x96201dc227024e 0xe8c1b2803b0866 0x2cfc23c837112f2)) (q (w 0x5fc09784ff0a02 0x1b2433980970012 0x19cc40182f68077 0x2cfc44840f3865e) (w 0x5fc07dca2709fe 0xec09780f30d8e 0x1b24007800d000a 0x4bc07d400d8066))) (q (q (w 0xe2411584f8801f 0x2db4232811a8067 0x3204059403b8866 0x7cc5e440f389ba) (w 0x3ee0ad81df17aa 0x290c5364107801a 0x42623782330712 0x73c085c52f0279)) (q (w 0x1840868148821f 0x56c16681df04d6 0x18b44aa8134821b 0x1f0c0718208822b) (w 0x138401d865304be 0x10cc128817d0d1e 0x41c363852f09a2 0x191a071c005001a)))) (q (q (q (w 0x14bc0718c01022a 0x142198401001a 0x2f443440e389a2 0x1f0c27582cd021a) (w 0x152435384e10ca6 0x22fa05ec4d10866 0x38c05e86f513c6 0x2f6083800d000a)) (q (w 0x3403cc16100f1 0x66c00640bd817a 0x241c376400d817a 0x38e10f8296817b) (w 0x3aa083c2970ead 0xb8c4e4410d92ba 0x101413985e10a7a 0x199c00680050806))) (q (q (w 0x3402c86c8822b 0x73c2978268825f 0x4c609781450dba 0x2db400b84650119) (w 0x3400280590e16 0x14bc01d806a8277 0xb6054802c8077 0x325c62d803b0d4e)) (q (w 0x192431687c30f2a 0x11c423486470ca6 0x5f41978b6d09b6 0x1b4a01dc4330802) (w 0x73c297850303a6 0xec5b684650dba 0x340be84cf0276 0x4c614680050262))))) (q (q (q (q (w 0x4bc09fc08b0db9 0x232098c131001a 0x119402c870b002e 0x3004324880d12c6) (w 0x236002800d099e 0x5141668be904c9 0x133c21f808d0283 0x236002817d001a)) (q (w 0x10fc0be825f01cd 0x2cc0da859081cf 0x191c3168c9702fa 0x1924406843f0802) (w 0xec07386a712ba 0x203432985930f86 0x342678c010c92 0x23409d800502fa))) (q (q (w 0xc2a01dc00502fa 0x2744af8a8f06be 0x6c05884650afa 0xe4c122825f0a06) (w 0x19dc032802b002e 0x203421f80590e16 0x133c0028c010c92 0x50200dc03b001a)) (q (w 0x10fc00684cf02fa 0x15200dc01b000a 0x1c2c43d8041002e 0xae0068059000a) (w 0xb605482530059 0x132c0fb89bb0399 0x19f410284710376 0x2af4324880d0b26)))) (q (q (q (w 0x10fc05986530f86 0x10dc08a404182fa 0x1421f84cf12be 0x5f44874055801a) (w 0x23c41e5856280cb 0x5a421b80550a76 0x7f403281e30376 0x199c0598041014a)) (q (w 0x2af44d986510c3a 0x1a9c01686470b26 0xec04586890e3a 0x20344f5801b0056) (w 0x194c3e186490f2a 0x10fc00684cf1802 0x1a9c4ae800502fa 0x194c2c9817d0116))) (q (q (w 0x3426780051802 0x6e00d802b0076 0x4c400d81db0195 0x72a00dc00d00b2) (w 0x32015c22f087e 0xb6002846f067a 0xdfc14d401b8036 0x10608786e08077)) (q (w 0x13b43fa803507c5 0xc042458426806b 0x199c31680350796 0x26cc328861d0c8e) (w 0x11940af80410d22 0x5cc4f5895f026e 0x164c406803b0d8e 0x1bac26d86530c92))))))) (q (q (q (q (q (q (w 0x5d465f84010866 0x1b840e7804b0a5e 0x133c00280590dea 0x6c3718675001a) (w 0x27ac56c8924806b 0xdd41c28667101a 0x2db449c86470c92 0x1b1c0b9843f1802)) (q (w 0x1423786e3099e 0x6c01a800d09ca 0x6940b981c48083 0x5410c86c7009a) (w 0x129c06180e503c2 0x2b5c10f86e1029a 0xdc42c587a910ba 0x21d44a686530c92))) (q (q (w 0xd4002846f0036 0x4ba00ac041001a 0x49200dc005087e 0xd629d83c506ee) (w 0x13240fb80ab0bba 0x15ec10484b908ae 0x203430e804f0c3e 0x194432786670f86)) (q (w 0x3cc32386530c92 0x1be433b801b09ba 0x8b4002817d099e 0x6e0068059002a) (w 0x14219843f027d 0xd40224041801a 0x27ec34040358156 0x7e41378471006a)))) (q (q (q (w 0x115c4a784c903ee 0x18743da8209152a 0x17ec33387c3101a 0x191c32986490ca2) (w 0x5f4267804109ba 0x6c116800d000a 0x88c43d401b802a 0x1f4c26782d2806b)) (q (w 0x1400687730cbe 0xb9200dc0150036 0x1bd40ba852f0ab6 0x6c00680590dc2) (w 0x1f4c5aa80bc8083 0x136119881b0cbe 0x6c0208005001a 0x6bc1fc401b802a))) (q (q (w 0x32a020c32b019a 0x6c006805912a6 0x12c031402d805a 0x14275877d0c92) (w 0xb400a801b014e 0x1f0c275868e809f 0x139440d802b0cca 0x34116802d009e)) (q (w 0x1bd2015c015000a 0x14006804b009a 0x5600a801b0056 0x91a00dc24f0bd9) (w 0x1fe2015c20f031e 0x16400a870b03a2 0x1f145b6402d801a 0xb4335852f02ca))))) (q (q (q (q (w 0x1cca026c015000a 0xb400a87ab02ca 0x4e4016404d809a 0x136026804f802a) (w 0x173415184d70ec1 0x20344bb89eb0baa 0x192413f85fb0f2a 0x300407c85470c8e)) (q (w 0x24436e8173087e 0x22c38e84cf000a 0x13c006802d009a 0x7ec297801a809b) (w 0x594026810702ca 0xd7200dc015005a 0x34197809909de 0xb40b2802a805b))) (q (q (w 0x133c00a89370866 0x6c272800508de 0x30040bf402b801a 0x87c40d865f0fa6) (w 0xa5c00684cf000a 0xac00d8015012e 0x5cc45f818e805b 0x31406086d30016)) (q (w 0x5941078015000a 0x5400d802b005a 0xae11e80148037 0x2444b3897702b1) (w 0x27ac10786770df2 0x203401d809b015a 0x10fc60086490f2a 0xe0c43d802b0d92)))) (q (q (q (w 0x26400284cf0036 0xae00a800d065e 0x14015807d0d91 0xcbc04c86f90036) (w 0x6dc364402b801a 0x133c002802b0e16 0xcbc04c801b0706 0x8d400a402b801a)) (q (w 0x193427687f4805b 0x1d841e38a2505aa 0x203401d861d13d6 0x10fc60086490ca2) (w 0x1a2438e86dd01fa 0x133c002802d0216 0xac00d8383001a 0xcbc493403b88ce))) (q (q (w 0x342678383036e 0x1400d803b0466 0x1c7403e86dc8077 0xac00a8243009b) (w 0x13e002801b0076 0x272c03e80290db9 0x10cc26d86490f2a 0x342678005002a)) (q (w 0xa60688383065e 0x13c014808b0099 0xac00d800d000a 0x11bc2fb40298076) (w 0x6c002803b0052 0x1c2c3ed887a8053 0xa40068059012e 0x2bc347402b802a)))))) (q (q (q (q (q (w 0x233c3ab403b8da6 0x54014802d0216 0x220c442878c805b 0xb434e86a70a5e) (w 0xae00a80290056 0x69c40984710219 0x1f02016c43f13d6 0x3dc06a838701d6)) (q (w 0x19dc1558703009b 0x194c2a7843f04da 0x187455b8649101a 0x133c0028c010ca2) (w 0x1bea027c00d0246 0x20344f5804f12ba 0x300432986490b26 0x142df86c9087e))) (q (q (w 0x3402c8029099e 0x1d5a027c01b0056 0x124a02ac0810a5e 0xec44bc40638a5e) (w 0x2c2c1cf80631616 0x27c01640638dba 0x164c406861d156e 0x194c32486510a9e)) (q (w 0x34267843309b6 0xb600281730246 0x9b4155804d0ec1 0x194c2a78689087e) (w 0x187455b8649101a 0x133c0028c010ca2 0x1cba026c00d0246 0x20344f5804d12ba)))) (q (q (q (w 0x22c32986490b26 0x5cc016843f1802 0xac027805500c6 0x342678005002a) (w 0x1c0a015c0290036 0xb6006889705da 0x133c0168c010075 0x34563865f0fa6)) (q (w 0x71a016c0050466 0x2fc105404d810e 0x2184347817f02c6 0x1a7a027c46f0212) (w 0x10fc48387270092 0x20bc026804f0076 0x18941c484cf09ca 0x34563865f0fa6))) (q (q (w 0xb601680050466 0xb41768c010da9 0x8cc563865f0fa6 0x5400d80290056) (w 0x6e00684cf000a 0xa60068b8f0009 0x32c25385170029 0xae00d800d00b2)) (q (w 0xa42df81c1022d 0x1427780150866 0x2a016c02b001a 0x3840668bc7031a) (w 0xd5405b8147008e 0xee11980688017 0xcbc04c86c90016 0x342678005002a))))) (q (q (q (q (w 0x2e00d802d0056 0x11e21f80df0d91 0x10bc0058189012d 0xb400a83550642) (w 0x1824381400b8036 0x2e0404b80770c92 0x16fc364800b0df6 0x21ec26780470052)) (q (w 0x11bc00d8015001a 0x2ea005c0050056 0x6c0058015094e 0x6c0c3800a8053) (w 0xa4347803b002a 0x340158005099e 0x6406484348017 0xcbc00680050036))) (q (q (w 0x5744c8400b8016 0x3145c3804702ae 0x34015800501a6 0x2c04b834f002a) (w 0x11c0ab40298036 0x1400d80290466 0x12014c02b001a 0x3c2016c00d0592)) (q (w 0x5404b870301c6 0x14015800d005a 0x136c1198b308077 0xb437d843d0076) (w 0x3426780290016 0x6c30980050056 0x1fc1364005802a 0x191c2fd8bcc8017)))) (q (q (q (w 0x562048004801b 0x6e00282ad0891 0x12014c28f0009 0x11f4002402b8516) (w 0xee2108004805b 0x12023c4190009 0x54143404988fe 0x13e00a8284809b)) (q (w 0x1202ac44d0009 0x107400240598306 0x19623b800480c7 0x12034c8790009) (w 0x3134002407794ba 0x1fe4fc800480fb 0x12043c60f0009 0x32a4002408b84b6))) (q (q (w 0x2661568004811b 0x1204dc7490009 0xda4002409d8fc2 0x2b66518004813f) (w 0x12057c86f0009 0xf4c00240b1819e 0x2de1a680048167 0x1200ac0150575)) (q (w 0x1d2c00240bb92fe 0x2fe2a28004817b 0x12060c2cb0009 0x1fb400240c391fe) (w 0x33e14980048193 0xa0a002c05d0009 0x194c3e1822f01b6 0x8426f86490f52)))))))) (q (q (q (q (q (w 0x110c01e8bd280bb 0x26446b40d5928e 0x5406a40df82f2 0x19ec235847301b6) (w 0x8bc01780010ce6 0x1f0c0108083067a 0x21d432487a90ca6 0xbe0e988108003)) (q (w 0x9bc13880d50e1d 0x35659c80068107 0x194c32487c30681 0x5c00240e1845e) (w 0x1dec02e869c800b 0x5fc3f840e38dd6 0x39e2e4804e81cb 0x119413a8099008d))) (q (q (w 0x88402d40479206 0x3c64f386e081d7 0x40c05881dd12c1 0x10bc253811f0642) (w 0xc84058855481e7 0x16a058c4a7023e 0x16a038c6c900e2 0x3b4012405b8452)) (q (w 0x263c1cd807307f2 0x19fc0718756804b 0x3b600d80e38e26 0x27bc48c822f0dd9) (w 0x3e621784cf09ca 0x81426489190ec1 0x1a9c36e80a902de 0x10bc07680f90dea)))) (q (q (q (w 0x137c32987c30c8e 0x246437640ed899e 0x6c07184de81f3 0x4ac37240e3899e) (w 0x194c2c986910d8e 0x137c272894b13de 0x13944f7822f099e 0x2a42dc40fd899e)) (q (w 0x1bd4353872f0dba 0x38e07680e301fa 0x1ea43b640ed83b6 0x3f632986490b26) (w 0x3b400d8299056d 0xd8c32440ed81c6 0x6c375869110ea 0x1df432488748207))) (q (q (w 0x278400d86d30e86 0x40e00d8103159a 0x41e32987c31049 0x29c36e84cf09be) (w 0x3b407181030dea 0xda076c19b01c7 0x41c0b8403782de 0x41e004835c8207)) (q (w 0x1a3a084c0ed0036 0x42419d410b886a 0x1104078893d01c6 0x38e00d80ed012e) (w 0x7418b87a5009d 0x289432689f305ce 0x185c32c8333066e 0x1bb41e389190bde))))) (q (q (q (q (w 0xe04272842f0556 0x3cc027c01b0dd6 0xa7c26b40ed81c6 0x191c24385fb0826) (w 0x6c3a7887d0a96 0x249a084c42f01e7 0xe04117810d8b4e 0x3b6076801b0212)) (q (w 0x51407683550169 0x233405840b581c6 0x66c07180b50ec2 0x139404c80f88163) (w 0x1b1c4a386470dea 0x2d626780b10dca 0x4442ed84a911ad 0x2a0449283710782))) (q (q (w 0x87c186863b00ea 0x1b8c04c84a7027a 0x1ea4323866709ca 0x1bac36389470c92) (w 0x2d426786e50036 0x2d605880e30dea 0x3cc1c08b0d0f15 0x26605a8099045e)) (q (w 0x1b74397800d0651 0x3605a80b10132 0x3424e80671421 0x1bd2006c19b01c6) (w 0xe24086404f809e 0x1d5a033c22d0036 0x13c03380999902 0x38c4a9800d0036)))) (q (q (q (w 0x110c119860c809f 0x1bd436386e509ca 0x2dfc04c4067899e 0x13c4a9801b00ce) (w 0x360cd800d01c6 0x6c37a805b0dc1 0x13c07580d4809f 0xcea027c00d0036)) (q (w 0x6c37a86e100a2 0x34083833a80a3 0xcea02dc04f0036 0x144564800700a6) (w 0x6c006804f00b6 0x13e05e8642801b 0x10ac22184e50ed9 0x19242c987a9009e))) (w 0x21ec03884df0ca6 0x3400d81430882 0x1460068117099e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,495214403721047788211107438617),(1,6491103971454560703395255529373737),(2,139101643522101),(3,864747207843610677),(4,116560312934465),(5,6815147147372341007130610205138949),(6,16912908390),(7,1139527816330592296),(9,4362510361),(10,3911115113777477492740),(11,17249050677),(12,5704785945),(13,1744998),(15,1387146622408237061),(16,974901),(17,15906611296),(18,76472638737391220691877984),(19,77380587372632058909687836),(20,14295834821),(21,13758963909),(22,2072813),(23,1139540462391500828),(25,14020088505352818532381),(26,7084234341273326493725),(27,3837305606288819167257),(28,54406347905148820314898484),(29,129757942939812),(31,6653284013773255429744325292130308),(32,633891799004146299887315574880),(33,95668316930076),(34,2150158270166174214993048353546246),(35,1697916989748248661),(36,1941709),(37,2072672),(38,1459212463857246212),(39,13490364518),(40,138546988761116),(42,1908937),(43,1139527266038120513),(44,12148056227),(46,4612122903878683533318),(47,6450519345508564950321459521355800),(48,17181687934),(49,15570862244),(50,1941739),(52,17181941980),(53,16979787800),(54,69827377725469),(55,98964368785460),(57,122610244370528),(58,1711436583985127484),(59,128657491927237),(60,12953493607),(61,7140141079375877066780975980380177),(62,15839437001),(63,972894631460675782),(64,140751716917332),(65,900784801156767769),(67,16980189348),(68,77380587503250192737484864),(69,129757942816931),(70,990910679572750469),(71,1711436583582408764),(73,517249969057384208597381839661498288480262),(75,14228652116),(77,990910679573143700),(78,14295670937),(79,139101979877478),(83,83571205996568),(86,12147957893),(87,15772483780),(89,1745097),(91,16980345020),(92,117108257234972),(93,16980344885),(95,959372282068271168),(96,8744810652012683796628),(97,1153051260469248096),(98,117110136283164),(99,59485508687170330566049175120222748678),(100,129756667609237),(101,105561438552128),(103,139102919499829),(105,121510329843740),(108,7379508347242648625204),(109,563014831117656124),(110,531478088518336544),(111,13422805094),(112,1697925786243604521),(114,12147957800),(115,1787970838340345860),(116,463906499773931552),(117,116556755902517),(119,9445872493555889963072),(120,864790094702878772),(122,495452590436966473),(123,38387232132431555112181785),(125,12953264254),(126,113945870734193561147088921),(127,106113140523036),(129,468403501056368665),(130,17248010336),(133,116561118691368),(137,14295670812),(139,12147957788),(141,633901773379536949928607907865),(143,990902431893364832),(148,933483262960980502675764813856),(153,9298023787846657548312),(154,17181819006),(161,12953493532),(163,88520954478620),(168,4828678947240917074690014540583157855252791302),(169,106113677860960),(173,17248559230),(176,1400935),(179,468407350152470563),(181,572013784035156041),(184,25233784885),(186,16980123750),(191,12685058088),(200,117110136406044),(201,16040943742),(202,14295769269),(203,16040452222),(204,1135006066506440733),(207,1333122667058069511),(212,140753259970662),(213,141300197212256),(216,468427693264969753),(217,970648358311183684706502836230),(223,572025879132864572),(228,1736892),(232,139100905971740),(233,139103053717532),(234,140752387956862),(236,121510732496924),(237,12952797212),(238,121509792972828),(245,12953264156),(255,105565196566553),(256,77379443796107671557111836),(259,4686035998006391087110),(274,12685058076),(285,70730314890226664668135452),(287,12618577354694266003520),(290,9335106465118758109212),(291,99516675170332),(292,130856782905440),(293,17181794430),(294,63140905975315381181563447063056097286),(302,116556755902493),(304,69827377766429),(317,980563363679048020811007410236),(326,8322285608),(330,14227611673),(332,116558434132033),(340,1630311),(343,1860085609063325748),(344,4612217502564025598017),(351,139102516584476),(352,1004408831655002208),(353,17614238560735380040744109782501294086),(358,12953559068),(359,1824016129241743426),(366,15705260236),(368,16980287516),(375,8191327260608715497568),(377,8560284664479895593158),(385,562996687095111686),(394,12986944727637813633041),(400,14027399264),(402,4353791929502516191257),(413,8456552544),(414,69827377856565),(424,119311307055200),(426,119310501748832),(427,1531277205324603421),(429,77379443800613471214829664),(430,1135012665723715612),(433,1878069769794723865),(457,16980090908),(459,69827377668125),(464,56631157776457),(466,121510330736736),(471,954862078995406869),(476,13422633063),(478,9298154428528259072029),(479,1878069769794920477),(505,977396031057952864),(507,8191345279406278180960),(508,9445732885817342558304),(509,9445732885816805687392),(517,1581237),(518,37782916774054981961949209),(523,116561118691414),(533,954873085051469896),(544,1135023667216056444),(570,16980123751),(594,531464890955800596),(595,17248559200),(604,983017480915942727563134345222),(644,99135754595085519187116040),(645,572013783363952703),(651,17181450421),(657,109959485063240),(659,11806479210458210705433),(661,206715098947657),(666,572013783833829449),(668,1751958535203815490),(677,572025879535558743),(679,3547417),(683,3252489),(688,29017208385589903601303558),(693,3837359664329901973529),(694,3514697),(710,1153060608667197536),(713,3547433),(716,468427691922890781),(717,1860043277261791305),(723,68725651185705),(736,4353900011494855540768),(740,3252549),(746,1769972933713297474),(749,106114684493920),(750,1783483732595408962),(751,262472305979671137239836409884),(758,140751716122676),(765,3383639),(766,1445724206372757533),(782,3514721),(783,32988905840659),(790,3383655),(795,1441205211434975261),(797,1711437685778513980),(799,9335106465120168443968),(800,2072757),(801,1081446),(819,3383679),(835,974951),(844,11678294119),(862,262470491963644309505084358662),(864,139098422247448),(912,108203214755541697383882799),(916,10201522200),(922,140754468831425),(929,1387137825039949844),(943,4612217502563555778620),(950,940923894979776006243693699097),(956,25569321001),(957,13909408028264097030150),(960,1441187617638162457),(968,262470491963644302907209203716),(970,3416405),(972,3547457),(976,1540199),(977,468410099401359392),(979,4353900011494989856800),(980,3416445),(983,983017480915942727563469889542),(984,186930197864468),(987,1387141674136125481),(988,1441187617638187037),(990,14020088513048594620445),(991,2576128490155725788161253572739078),(993,3547445),(995,7707630123940087290879244191105052),(1002,1351829),(1007,468427691117486105),(1015,13909529643598461083672),(1016,12617949337),(1022,14611532742961547198524),(1042,1387137825039949849),(1058,1387163115082653716),(1062,103372455308089273361375305),(1070,1711437685778645052),(1074,25233973352),(1082,3080319),(1085,105563317854232),(1088,11806479192865823236121),(1094,1387177408264028196),(1098,32988906012692),(1099,563003284097572889),(1117,1134990673343651864),(1121,207264116547604),(1123,468424944620576788),(1125,3837359652233596502045),(1133,229254349103124),(1134,56629211340841),(1136,98963093774388),(1154,229254349103172),(1156,311992929976338370547667189790),(1157,12618104424505784590406),(1160,563000534983155732),(1161,563017031550206012),(1171,7821991513131512725544),(1187,206716105465897),(1193,12953264224),(1200,1053962173263806516),(1206,1261048030589820948),(1207,1053962173263904832),(1209,6247291680113026476269107654213636),(1212,128657491853352),(1217,141304223744064),(1219,4612235522459623194653),(1223,141304223744096),(1226,153933775577095),(1228,1157564205341581376),(1230,1333156206390673449),(1252,14093884494345342296155),(1255,56629748359208),(1268,8006792250477536354356),(1271,4612235522459623399484),(1275,572025877857533981),(1281,1139540462392541280),(1286,1540295950659674185),(1291,11806488217657465602079),(1292,119859720831134),(1298,12987079838376689066064),(1308,1736859),(1316,12987070831177568067609),(1328,11806353092076122742801),(1333,1711436583984922653),(1344,208915598762044),(1347,25233776681),(1370,563003283292266521),(1371,12987079838376621506589),(1377,13221798050),(1382,954846687443263509),(1391,14093884496543895527471),(1398,1540248),(1417,25234407476),(1436,138551350501429),(1438,15385147558008749203476),(1444,572025879401398332),(1445,1697914237344882724),(1469,1441220604597878825),(1523,1135006066506440744),(1524,797202012210274340),(1527,1441187619047546909),(1534,229263006146580),(1539,1441187618913329184),(1542,11806208974137992650769),(1559,12618144960201368461385),(1560,1540300899468714051),(1602,227056064061513),(1607,1081379),(1622,12618104422306761334854),(1624,1441220604597706784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ca43af804709bd 0xd741c080191176 0x50c00d8441012e 0x45c028833b001a) (w 0x129c2f64019801a 0x8cc13089f703f6 0x129439740478036 0x1a9c36e80a3009e)) (q (w 0x133c00d80470eae 0x25c1cb8440808f 0x145a023c01b008e 0x13c06f40518356) (w 0x6600c800d008e 0x1fc2023c0ad0c85 0x11c00c404f846a 0x660ba800d801a))) (q (q (w 0x6c00683930391 0x11c1168006808f 0x3402b80190dc2 0x6a44b040538036) (w 0x9744f4898f004a 0x27c00d86e10012 0xd54012832c80b7 0x8b4003800901d6)) (q (w 0x3400d804700b6 0x12a003c01900a6 0x3400286e10012 0x1600380190036) (w 0x32003c1d1004d 0x105a002c0050c82 0xb345764009918e 0x2540528972801b)))) (q (q (q (w 0x13d436586730d1e 0x1f0c2d3891109f2 0x137c32487a90ca6 0x66002822f09a2) (w 0x2e403e80af0181 0x6e02a802906a6 0x9616687a10009 0x182013c02b05f9)) (q (w 0x1bb41e083c702b6 0x1a42014cab51492 0x194430e80290032 0x141c4868709be) (w 0x10ec3ef4019804a 0x6435386f50dba 0x1e400cc005004a 0x58450c4029800a))) (q (q (w 0x14014832b019a 0xac49380fa8057 0xa401286c70462 0x143bc863a8057) (w 0x8cc1c480fb008f 0xae01480250056 0x39421d81bf01f5 0xe24014802b0466)) (q (w 0x1d0a015c005004a 0x14e1a9809b0122 0x3ec512831100fd 0x1f0c30e805306e2) (w 0x10ec0b886530ca2 0xa401283530dba 0xac37a87610552 0x10ec0b84053800a))))) (q (q (q (q (w 0xd5c3ca86490dba 0x9437a80530eae 0xa402780050056 0x1f0c0bd84b88053) (w 0x194c0fb87910bba 0x21d444a861f08d6 0xebc0128231067a 0x1a7433f87130dd6)) (q (w 0x941c7837d0722 0x1b4012402b8166 0x544324402b8056 0x137c30f88950ca6) (w 0x13e002823109a2 0x1bac369843b0205 0x14e00280250d3a 0x1bb41d788e1118d))) (q (q (w 0x16e00280250d22 0x119406182c100c1 0x138421d868f081a 0x6ac02d8acd1186) (w 0x8cc029838f09a2 0x2cc00280250052 0x27dc040402b8056 0xa401284a70466)) (q (w 0x1ff2029c0b30056 0x14202dc08f01ce 0xae014802b00a6 0xbcc17783650779) (w 0x9408f832100aa 0x146154802906aa 0xae01580050166 0x8b436e843b006d)))) (q (q (q (w 0xac35386f5004a 0xac0598757000a 0xc406b4037832a 0xaa419c8275058a) (w 0x28c014832100aa 0x153c3ca8005004a 0x10ec27186530c92 0x1a9c01b87570dba)) (q (w 0x1402880050056 0x9600284750166 0xa6297802d0e69 0x1a5c387867b00b9) (w 0x3f426d402b8e5e 0x1a4436383b909ca 0x135401286f50dca 0x5ac34f4031800a))) (q (q (w 0x191c2fd8c310002 0x1426a83b909ba 0xac32385fb109a 0x135401283b909ba) (w 0x1bb2000c031000a 0x14018c6e502d6 0xe2411881be806f 0x6ca028c0050772)) (q (w 0x164c30e85d500f6 0xe14235848b0bf6 0x191c329865106ea 0x5bc0238b490a96) (w 0x19ec3668727150e 0x941dc84d50e1e 0x943978005045e 0x7ac0288760808f)))))) (q (q (q (q (q (w 0x9401b804702d6 0x60008037800a 0x2023c59b0009 0x9401840018052) (w 0x8bc0df4031800a 0x25b436e40518702 0x153c02886a70152 0xac21c84db0ca6)) (q (w 0x426a80250062 0x60148037000a 0xa400080fb0031 0x177c050804e8003) (w 0x11ac23985fb195a 0xa843bd86471226 0x2194272822f067a 0x1b3433986cb0d1e))) (q (q (w 0x12c1dc86dd0d8e 0x9436a84d10002 0x1a6401d4019800a 0xad40f884b304ea) (w 0xfe41fd831107e6 0x217423285350782 0x19441b887a90ada 0xa8426d81bf0c92)) (q (w 0x9411783b90d9a 0x1b1c253815309a2 0x6402586dd000a 0x1a5200cc0010daa) (w 0xa600284d10106 0x11cc0fb809303b5 0x22340cf820908d6 0xae0b780e1045e)))) (q (q (q (w 0x164c3e180010dda 0x219432487a90ca6 0x9400c80290876 0x9406c4031800a) (w 0x40158031000a 0x1ea432985930f86 0xa421d88650c92 0xa600280250032)) (q (w 0x1ba015c00103b5 0x29c21d802b0206 0xa4015c0050002 0x142c01c40298032) (w 0x9437284e50dda 0xd440204031800a 0x3fc1df80930e26 0x11cc2358153094e))) (q (q (w 0x18ec1b881f71692 0x8bc43286490f52 0x164c4468209033e 0x8bc43286530f86) (w 0x1421d803102de 0xc601480190002 0x10ec2688be90bb5 0xc4037800502de)) (q (w 0x6600080190052 0x132c09a848701e9 0x1b5400680a10406 0x1a3c27086530f86) (w 0x1b1c11783b90d9a 0x400c81ab09a2 0x11a014c005004a 0x6ac03040318782))))) (q (q (q (q (w 0x1bb401286e50062 0xa421d84e10c8e 0x1400c800109a2 0x121c07a869e8063) (w 0x1edc34b84cb026a 0x138432987c3104a 0x8c400284d10876 0x6ac0148031001a)) (q (w 0x3601280010032 0x136c32382af0dc9 0xac146401989a2 0x44a9800d0002) (w 0x542f3800a8003 0x8cc5408a6b0a72 0x102c000400b85be 0x1b9400986fa8003))) (q (q (w 0x4c385400d8002 0x1b8200ac0010dea 0x437c867700ba 0x1b8c33a8206804b) (w 0x443d80250026 0x2c11787c68053 0x14d42848325079a 0x1b2401e81ff0542)) (q (w 0x1ea419786f90dc2 0x136c328856d0c92 0x2cc26a800d0872 0x682005c001000a) (w 0xf3c16f856103de 0xa8429a8509064a 0x19d4363803d03fe 0x15b4005801315be)))) (q (q (q (w 0x194c32886670b26 0x3421c84db0c8e 0x135427280290166 0x2e000800510f6) (w 0x1b8405d803503a5 0x21ec00580150096 0xbc603400d8002 0x1e64363843b0b32)) (q (w 0x4c0968b130ca6 0x54025802d001a 0x4002887b0016 0x545fe80ba8017) (w 0x135426f8649004a 0x32a006c0050152 0x1be433b800d0606 0x2c04b829901e2))) (q (q (w 0xd72005c00110f6 0x3600084ef04c2 0x265429386cb040d 0x21d432987990a9e) (w 0x443d800d025a 0xdc407b8702801b 0x5600280010876 0x5405b899900d1)) (q (w 0x2c38586c9057e 0x56000800d10f6 0x87c2c9899d0425 0x138c06287a30ca6) (w 0x1b7421d859903d2 0x4002887b025a 0x2adc16183ea804b 0x7b43cc861d142e))))))) (q (q (q (q (q (q (w 0x19cc36586cd03ca 0x166446586530ca2 0x114403e83b909c6 0xdc41d8839f05ba) (w 0xafc113802d025a 0x2c006887b004a 0xa60008005002a 0x5fc015c43b0b31)) (q (w 0x9415f8029016e 0x14005800d002a 0x1ea43b686c8802b 0x136c32986490b26) (w 0x1c2c37d84e50872 0x54059804b09aa 0x96000800510f6 0x1e8c4ca86cb0499))) (q (q (w 0x4843dc888114d6 0x8a442e84730226 0x194c2a787990016 0xee427186490f52) (w 0x4012887b0166 0x1e040c84029800a 0xf40f481a302c6 0x164c0148523051a)) (q (w 0xee427186530f32 0x21ec00a80b3004a 0x5600080050016 0x40e88245016d) (w 0x2bc0458ac2804b 0xa60168055010e 0x10ac20b8c2f0009 0x110400580250052)))) (q (q (q (w 0x2a1c32385fb001a 0x400a82990216 0x42c21d81b1000a 0x1400a809710f6) (w 0x83c005400d8002 0x1643d88062804b 0x1540128091048e 0x2c54386490f2a)) (q (w 0x400a80970216 0x1db42154025800a 0x164c21d84e5004a 0x2a1c32487a90ca6) (w 0x42c43d800d0196 0x400280150532 0x19241b1800b044a 0x34065810b150e))) (q (q (w 0x21ec00a80970532 0x280a005c001000a 0x36000858d1332 0x1c0c3238c850009) (w 0x134405986fb09be 0x1a200ac0050002 0x9600089830112 0x1c370816f0235)) (q (w 0xd7421d8983005a 0x1e00280010d92 0x1b2421d856b082d 0x25c349800b000e) (w 0x1e0008005002a 0x9a014c0730401 0x214014896f03ba 0x12d40c9819703ea))))) (q (q (q (q (w 0xc8402a81050186 0x65c02140278002 0xb74039824907f6 0x9c011804900ca) (w 0x8e00581050642 0x8ea013c1930491 0x9c1ad800103b2 0x10ac11f81d50086)) (q (w 0x138432385fb0046 0x5426886c90876 0x40058007020a 0x10ec0044023800a) (w 0xe3c34980a30d92 0x8c0028001012e 0x400a80070196 0x26074868e800f))) (q (q (w 0x2cc3728a0d0dd9 0x134458986470bf6 0x1fbc26f4015800a 0x5400980b30d2e) (w 0x4e00284d1000e 0x244427c80ab12e5 0x1430f84d11226 0x25c09980f08047)) (q (w 0x1c0098057052a 0x211421440138002 0xbe08980128053 0xc600284c7018d) (w 0x3a01ac02b0009 0x4c00586dd02fe 0xbc0038897006a 0x89c0938008801f)))) (q (q (q (w 0x140078007005e 0x4c0bf8aec8013 0xbc113812101d2 0x11a007c005000e) (w 0xc448983911212 0x32c45f78c0d0232 0x1a7c0178a6b0d1e 0x2a0405986970872)) (q (w 0x192431687990f52 0x2c26f86470ca6 0x29c337869509a2 0x3c00486c11176) (w 0xc2004c005000e 0x1a3c6588b7b023a 0x7402d8439062a 0xe044f7890511b6))) (q (q (w 0x19bc34a80970016 0x2414a84ef1176 0x194c3cc86470c5a 0x194430e86490f52) (w 0x1400384d109be 0x2c02f400f8002 0x16dc29c8583001e 0x1a5403a8a81059e)) (q (w 0x25c27788bb011e 0x1e646588b7b0202 0x1ea414a868f0ca6 0x1c26884df0c92) (w 0x3e00080050012 0x3c3de8c0d0061 0x10ec6588b7b0202 0x18b43cc87a90d1e)))))) (q (q (q (q (q (w 0x22ec32386530c92 0x134400584ef09be 0x2414a866f012e 0x2e0008005000e) (w 0xa54005806b0881 0x1e0008009000e 0x1a004c02d0191 0x4364400b81a2)) (q (w 0x11cc1c282b0801f 0x822009c00509a2 0xae401f817b0022 0x7c026400b8016) (w 0x273c2e485570016 0x1b34365801304f6 0x15b454086c70772 0x192432887c30f52))) (q (q (w 0xcbc26884df0ca6 0x1c002801b0452 0x6e4019400b801e 0x13243e187a9111a) (w 0x261c31b86530c92 0x8411484df0bfa 0x2e007800b0d8e 0x1c82001c1e90005)) (q (w 0x1b9437686bd0542 0x47400186e30cea 0x4c53080db1502 0xd741148cb116f6) (w 0x191c31684ef0036 0x1ea432985930f32 0x134421d84db0c92 0xe0038001000a)))) (q (q (q (w 0xd41c485a70dc1 0x274000800b0006 0x74c05d4003800e 0xc36e400b8d8e) (w 0x1efa005c00b0023 0xc4c24381931392 0x191c06e81290cce 0x170426e87a703da)) (q (w 0x114403e83b90d9a 0x13fc33986cb12f2 0x5c06783710762 0x4401686c70176) (w 0x13440078127044e 0x92005c0050016 0x242c2ee8313144a 0x187438187af0542))) (q (q (w 0x194c32885fb0f86 0x87c05f89470c8e 0x74c31f80ef08a2 0x1c2c05d801706e2) (w 0xc37c86770dc2 0x4002800b09a2 0xc17086f48023 0x5bc5a58a868007)) (q (w 0x440f4843b0006 0x4401580050016 0x1c04e80050016 0xe44022804e8007) (w 0xfdc0df83cd028e 0xe8418883c1004e 0x9d403b82b508a2 0xc1958351068a))))) (q (q (q (q (w 0x14ac328856d0542 0x92a005c007000a 0xe940df896f020a 0x1c0c0b3800b06e2) (w 0x19dc37c80b30df6 0x1c2c195800f0876 0x400186e11672 0xb40064011800a)) (q (w 0xa2006c0030022 0x191c329862d0f86 0x1bec38182a10a56 0x1b842688b390166) (w 0x34048800f0876 0x1f540048001000a 0x323c0054001801a 0x1c0018351011a))) (q (q (w 0xdc401180d28013 0x1f0c3d486d50012 0x1b3426e86530c92 0x19cc3658be70772) (w 0xc05986c70dba 0x12c002800109a2 0x10ec00c40098006 0x2e00280b30012)) (q (w 0x2c006c8dd0009 0x13a004c0090002 0x1ea459e8a6b0722 0xee436e84dd0c92) (w 0x2cc36386730d96 0x40cc809109a2 0x1c00280090172 0x52001c0030096)))) (w 0x2740018001001a 0x5840024001800e 0x8740008a388007 0x6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3722⟩,⟨(R u7 Z344 7),Z1732,(R u120 Z2793 120),(R Z3923 u107 107)⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1962 7) 37),(R (R Z3207 u122 122) u125 125),Z4070⟩,⟨Z884,Z2341,Z3458,Z884⟩⟩,⟨⟨(R u65 Z64 65),(R u22 Z1511 22),(R Z2593 u122 122),Z3764⟩,⟨Z452,Z1773,Z2850,Z3953⟩,⟨Z770,(R u120 Z2054 120),(R u120 Z3292 120),Z4103⟩,⟨(R (R Z995 u19 19) u28 28),Z2362,Z3531,(R (R Z995 u19 19) u28 28)⟩⟩,⟨⟨Z163,Z1538,Z2663,Z3830⟩,⟨Z483,Z1865,(R u57 Z2919 57),Z3975⟩,⟨Z794,(R u105 Z2150 105),Z3324,Z4121⟩,⟨(R u22 Z1097 22),Z2382,Z3619,(R u22 Z1097 22)⟩⟩,⟨⟨(R u7 Z311 7),Z1647,(R u101 Z2742 101),Z3877⟩,⟨(R Z598 u92 92),(R u37 Z1907 37),(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z4019⟩,⟨(R u83 (R u65 Z849 65) 83),(R u37 Z2278 37),Z3382,(R Z4145 u107 107)⟩,⟨Z1182,Z2439,Z3668,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1314 u28 28) u58 58),Z2541,Z3743⟩,⟨(R u71 Z368 71),Z1749,Z2817,Z3935⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z3225,Z4074⟩,⟨(R (R Z913 u84 84) u86 86),Z2345,Z3477,(R (R Z913 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z69 65),(R u22 Z1515 22),(R Z2618 u19 19),Z3782⟩,⟨Z456,(R (R (R Z1817 u67 67) u97 97) u107 107),(R u120 Z2895 120),Z3959⟩,⟨Z775,Z2059,(R u120 Z3299 120),Z4107⟩,⟨(R (R Z1049 u5 5) u29 29),Z2368,Z3566,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨Z185,(R Z1552 u86 86),Z2676,Z3859⟩,⟨(R Z488 u73 73),Z1870,(R u57 Z2925 57),(R Z3984 u84 84)⟩,⟨Z798,(R (R (R Z2193 u11 11) u41 41) u44 44),Z3333,Z4129⟩,⟨(R u22 Z1101 22),Z2389,Z3635,(R u22 Z1101 22)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1655 u92 92) u95 95),(R u22 Z2760 22),Z3881⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1912 37),(R u57 Z3111 57),Z4024⟩,⟨Z868,(R u101 Z2311 101),Z3388,Z4151⟩,⟨(R u22 Z1193 22),(R (R Z2460 u44 44) u64 64),Z3690,(R u22 Z1193 22)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2565 u58 58),Z3752⟩,⟨Z440,Z1753,(R Z2831 u56 56),Z3942⟩,⟨(R u71 Z746 71),Z2011,(R Z3234 u64 64),Z4082⟩,⟨(R u91 (R u83 Z961 83) 91),Z2349,Z3512,(R u91 (R u83 Z961 83) 91)⟩⟩,⟨⟨Z141,Z1519,Z2647,Z3799⟩,⟨Z460,Z1831,(R u120 Z2903 120),Z3966⟩,⟨Z779,Z2135,Z3306,Z4113⟩,⟨(R (R Z1072 u69 69) u86 86),Z2372,Z3608,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R Z269 u5 5),Z1606,Z2700,Z3863⟩,⟨Z546,(R u101 Z1889 101),(R u60 (R u57 Z3001 57) 60),(R Z3989 u84 84)⟩,⟨Z802,Z2262,Z3341,Z4133⟩,⟨(R u7 Z1143 7),Z2404,Z3651,(R u7 Z1143 7)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1672 1) 37),(R u22 Z2772 22),Z3897⟩,⟨Z678,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z4028⟩,⟨(R u22 Z876 22),Z2329,Z3415,Z4157⟩,⟨(R u120 Z1217 120),Z2465,Z3708,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2588 u113 113) u122 122),Z3759⟩,⟨Z446,(R Z1760 u97 97),(R u120 Z2839 120),Z3949⟩,⟨Z761,(R Z2035 u56 56),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4091⟩,⟨Z989,Z2356,Z3524,Z989⟩⟩,⟨⟨Z159,(R u93 Z1530 93),(R u60 Z2655 60),Z3821⟩,⟨Z479,(R Z1842 u44 44),(R u120 Z2908 120),Z3971⟩,⟨Z787,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3318,(R Z4117 u107 107)⟩,⟨(R u22 Z1089 22),Z2378,Z3613,(R u22 Z1089 22)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z1629 u28 28) u64 64),(R u37 Z2716 37),Z3873⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u101 Z1896 101),(R u57 Z3013 57),(R Z3993 u84 84)⟩,⟨Z811,(R (R Z2272 u107 107) u124 124),Z3372,Z4139⟩,⟨(R u71 Z1165 71),Z2418,Z3661,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1726,(R u120 Z2781 120),Z3911⟩,⟨Z701,(R u101 Z1938 101),(R (R Z3184 u58 58) u64 64),Z4065⟩,⟨Z880,Z2335,Z3437,Z880⟩,⟨(R u57 Z1245 57),Z2484,Z3715,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1311 u28 28) u58 58),(R u57 Z2493 57),Z3724⟩,⟨(R u71 Z362 71),Z1734,Z2796,Z3925⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1971 7) 37),(R Z3208 u125 125),(R Z4071 u107 107)⟩,⟨Z899,Z2342,Z3469,Z899⟩⟩,⟨⟨(R u65 Z65 65),Z1512,Z2594,Z3776⟩,⟨Z453,Z1788,Z2858,Z3954⟩,⟨Z771,Z2055,Z3293,Z4104⟩,⟨(R Z996 u28 28),Z2365,Z3534,(R Z996 u28 28)⟩⟩,⟨⟨Z164,Z1539,(R u60 Z2667 60),Z3833⟩,⟨Z484,Z1866,(R u57 Z2920 57),Z3978⟩,⟨Z795,(R u105 Z2152 105),Z3327,Z4122⟩,⟨(R u22 Z1098 22),Z2383,Z3620,(R u22 Z1098 22)⟩⟩,⟨⟨(R u7 Z312 7),Z1652,(R (R Z2748 u113 113) u125 125),Z3878⟩,⟨(R (R Z625 u5 5) u29 29),(R u37 Z1908 37),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64),Z4020⟩,⟨Z864,(R Z2299 u41 41),Z3384,(R Z4146 u107 107)⟩,⟨(R u22 Z1183 22),(R (R Z2456 u44 44) u64 64),Z3670,(R u22 Z1183 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R Z1335 u89 89) u92 92),Z2560,Z3745⟩,⟨(R u71 Z370 71),Z1750,Z2824,Z3937⟩,⟨(R u75 (R u71 Z736 71) 75),(R u101 (R u71 Z1997 71) 101),Z3231,Z4077⟩,⟨(R u91 (R u83 Z954 83) 91),Z2346,Z3481,(R u91 (R u83 Z954 83) 91)⟩⟩,⟨⟨(R u65 Z71 65),Z1516,(R Z2619 u19 19),Z3783⟩,⟨Z457,Z1818,(R u120 Z2896 120),(R Z3960 u84 84)⟩,⟨Z776,(R u121 (R u105 Z2096 105) 121),Z3300,Z4108⟩,⟨(R u93 Z1060 93),Z2369,Z3568,(R u93 Z1060 93)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1562,(R u120 Z2679 120),Z3860⟩,⟨(R Z491 u73 73),(R u37 Z1874 37),(R u57 Z2927 57),(R Z3985 u84 84)⟩,⟨Z799,(R (R (R Z2194 u11 11) u41 41) u44 44),Z3335,Z4130⟩,⟨(R u22 Z1102 22),Z2392,Z3641,(R u22 Z1102 22)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1656 u95 95),(R u22 Z2762 22),Z3883⟩,⟨Z652,(R u37 Z1913 37),(R u57 Z3116 57),Z4025⟩,⟨(R u22 Z869 22),(R u105 (R u101 Z2313 101) 105),Z3390,Z4152⟩,⟨(R u22 Z1194 22),(R (R Z2461 u44 44) u64 64),Z3691,(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1339 u89 89) u122 122),(R Z2566 u58 58),Z3756⟩,⟨Z441,Z1754,(R u120 Z2833 120),Z3945⟩,⟨(R u75 (R u71 Z749 71) 75),Z2022,(R Z3235 u64 64),Z4085⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2351,Z3515,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩⟩,⟨⟨Z155,(R u22 Z1520 22),(R u60 Z2649 60),Z3801⟩,⟨Z462,Z1834,(R u120 Z2904 120),Z3968⟩,⟨Z780,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z3310 120),Z4114⟩,⟨(R u22 Z1080 22),Z2373,Z3609,(R u22 Z1080 22)⟩⟩,⟨⟨Z284,Z1609,(R u37 Z2703 37),Z3864⟩,⟨Z557,(R u101 Z1891 101),(R u60 (R u57 Z3002 57) 60),(R Z3990 u84 84)⟩,⟨Z803,Z2264,Z3351,Z4134⟩,⟨(R u7 Z1149 7),Z2406,Z3653,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R u1 Z1678 1) 37),(R u22 Z2773 22),(R Z3899 u84 84)⟩,⟨Z697,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),Z4029⟩,⟨(R u22 Z877 22),Z2330,Z3432,Z4160⟩,⟨(R u120 Z1228 120),Z2479,Z3710,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z2589 u113 113) u122 122),Z3760⟩,⟨Z447,(R Z1761 u97 97),(R u120 Z2841 120),Z3950⟩,⟨Z764,Z2048,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4093⟩,⟨(R (R Z991 u19 19) u28 28),Z2358,Z3525,(R (R Z991 u19 19) u28 28)⟩⟩,⟨⟨Z160,(R u93 Z1532 93),(R u60 Z2656 60),Z3823⟩,⟨Z480,(R Z1843 u44 44),(R u120 Z2909 120),(R Z3972 u107 107)⟩,⟨Z788,(R (R Z2142 u41 41) u58 58),Z3319,Z4118⟩,⟨(R u22 Z1091 22),Z2379,Z3615,(R u22 Z1091 22)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1631 u28 28) u64 64),Z2722,Z3874⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1901 101),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),(R Z3994 u84 84)⟩,⟨(R Z833 u19 19),(R (R Z2273 u107 107) u124 124),Z3373,(R Z4140 u107 107)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z2430 u107 107),Z3663,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨(R u7 Z341 7),Z1727,Z2784,Z3915⟩,⟨Z702,(R u101 Z1939 101),Z3200,Z4067⟩,⟨(R u22 Z881 22),Z2336,Z3439,(R u22 Z881 22)⟩,⟨Z1288,Z2485,Z3716,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3739⟩,⟨(R u71 Z363 71),Z1735,(R Z2804 u86 86),Z3927⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z4072⟩,⟨Z910,Z2343,Z3470,Z910⟩⟩,⟨⟨(R u65 Z67 65),Z1513,Z2615,Z3778⟩,⟨Z454,Z1791,(R u120 Z2887 120),Z3955⟩,⟨Z772,(R u120 Z2056 120),Z3294,Z4105⟩,⟨Z1023,Z2366,Z3563,Z1023⟩⟩,⟨⟨Z178,Z1542,(R Z2670 u56 56),Z3854⟩,⟨Z485,Z1867,(R u57 Z2922 57),Z3979⟩,⟨Z796,(R Z2169 u122 122),Z3328,Z4123⟩,⟨(R u22 Z1099 22),Z2385,Z3632,(R u22 Z1099 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1653 u92 92) u95 95),Z2753,Z3879⟩,⟨(R u93 Z628 93),(R u37 Z1910 37),(R u57 Z3106 57),Z4022⟩,⟨(R u22 Z865 22),(R u101 Z2304 101),Z3385,Z4147⟩,⟨(R u22 Z1184 22),(R Z2457 u44 44),Z3675,(R u22 Z1184 22)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3746⟩,⟨Z386,Z1751,(R Z2829 u56 56),Z3939⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R Z3232 u64 64),Z4078⟩,⟨(R u83 Z956 83),Z2347,Z3509,(R u83 Z956 83)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u22 Z1517 22),(R u83 Z2639 83),Z3784⟩,⟨Z458,Z1819,(R u120 Z2899 120),Z3962⟩,⟨Z777,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u120 Z3304 120),Z4109⟩,⟨(R u93 Z1064 93),Z2370,Z3569,(R u93 Z1064 93)⟩⟩,⟨⟨Z247,Z1563,(R u120 Z2685 120),Z3861⟩,⟨(R u91 (R u75 Z525 75) 91),(R u37 Z1885 37),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z3987 u84 84)⟩,⟨Z800,(R (R Z2195 u11 11) u44 44),Z3337,Z4131⟩,⟨(R u7 Z1137 7),Z2394,Z3644,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1657 u92 92) u95 95),Z2770,Z3886⟩,⟨Z665,(R u37 Z1915 37),(R u57 Z3117 57),(R Z4026 u107 107)⟩,⟨Z873,(R u101 Z2317 101),Z3403,Z4153⟩,⟨(R u22 Z1196 22),Z2462,Z3696,(R u22 Z1196 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2567 u58 58),Z3757⟩,⟨Z443,Z1755,(R u120 Z2834 120),Z3946⟩,⟨Z758,Z2029,(R Z3236 u64 64),(R Z4087 u107 107)⟩,⟨Z982,Z2353,Z3519,Z982⟩⟩,⟨⟨Z157,(R u93 Z1527 93),Z2650,Z3811⟩,⟨Z477,(R Z1839 u44 44),(R u120 Z2906 120),Z3969⟩,⟨Z782,(R (R Z2139 u41 41) u44 44),(R Z3313 u124 124),Z4115⟩,⟨(R u22 Z1087 22),Z2374,Z3610,(R u22 Z1087 22)⟩⟩,⟨⟨Z288,Z1614,(R u37 Z2706 37),Z3866⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u101 Z1892 101),(R u57 Z3010 57),(R (R Z3991 u84 84) u107 107)⟩,⟨Z804,Z2267,Z3352,Z4135⟩,⟨(R u71 Z1158 71),Z2411,Z3656,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1712,(R Z2774 u56 56),Z3903⟩,⟨Z699,(R u101 Z1936 101),(R (R Z3181 u58 58) u64 64),Z4032⟩,⟨Z878,Z2332,Z3433,Z4161⟩,⟨(R (R Z1229 u84 84) u86 86),Z2482,Z3712,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R Z2591 u113 113) u122 122),Z3762⟩,⟨Z450,(R Z1763 u97 97),Z2843,Z3951⟩,⟨Z768,(R u120 Z2049 120),(R (R Z3262 u95 95) u123 123),Z4099⟩,⟨(R (R Z992 u19 19) u28 28),Z2359,Z3528,(R (R Z992 u19 19) u28 28)⟩⟩,⟨⟨Z161,(R u93 Z1533 93),(R u60 Z2661 60),Z3824⟩,⟨Z481,(R Z1844 u44 44),(R u120 Z2910 120),Z3973⟩,⟨Z790,(R u105 Z2144 105),Z3321,Z4119⟩,⟨(R u22 Z1092 22),Z2380,Z3616,(R u22 Z1092 22)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1632 u28 28) u64 64),(R u101 Z2729 101),Z3875⟩,⟨(R u75 Z573 75),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R Z3997 u84 84)⟩,⟨(R u83 (R u65 Z840 65) 83),(R (R Z2274 u107 107) u124 124),Z3375,(R Z4141 u107 107)⟩,⟨(R u71 Z1171 71),(R Z2434 u107 107),Z3665,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1728,(R u120 Z2790 120),Z3918⟩,⟨Z703,Z1957,(R (R Z3205 u122 122) u125 125),Z4068⟩,⟨(R u22 Z882 22),Z2339,Z3446,(R u22 Z882 22)⟩,⟨Z1294,Z2486,Z3718,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1313 u58 58),(R u57 Z2499 57),Z3742⟩,⟨(R u71 Z366 71),Z1737,Z2806,Z3929⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1974 7) 37),Z3211,Z4073⟩,⟨(R (R Z911 u84 84) u86 86),Z2344,Z3475,(R (R Z911 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z68 65),(R u22 Z1514 22),(R Z2616 u19 19),Z3780⟩,⟨Z455,(R (R (R Z1813 u67 67) u97 97) u107 107),(R u120 Z2890 120),Z3958⟩,⟨Z774,(R u120 Z2057 120),(R u120 Z3298 120),(R Z4106 u107 107)⟩,⟨(R u22 Z1030 22),Z2367,Z3564,(R u22 Z1030 22)⟩⟩,⟨⟨Z182,Z1545,(R u120 Z2674 120),Z3858⟩,⟨Z486,Z1869,(R u57 Z2923 57),(R Z3981 u84 84)⟩,⟨Z797,(R (R Z2191 u41 41) u44 44),Z3331,Z4128⟩,⟨(R u22 Z1100 22),Z2388,Z3633,(R u22 Z1100 22)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1654 u92 92) u95 95),Z2758,Z3880⟩,⟨(R u93 Z635 93),(R u37 Z1911 37),(R u57 Z3110 57),Z4023⟩,⟨Z866,(R u105 (R u101 Z2307 101) 105),Z3386,Z4148⟩,⟨Z1187,(R (R Z2458 u44 44) u64 64),Z3689,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3749⟩,⟨(R (R Z410 u11 11) u41 41),Z1752,(R Z2830 u56 56),(R Z3940 u84 84)⟩,⟨(R u75 (R u71 Z742 71) 75),(R u101 (R u71 Z2000 71) 101),(R Z3233 u64 64),Z4079⟩,⟨(R u91 (R u83 Z958 83) 91),Z2348,Z3510,(R u91 (R u83 Z958 83) 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u22 Z1518 22),(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨Z459,Z1822,(R u120 Z2902 120),Z3965⟩,⟨Z778,Z2117,(R u120 Z3305 120),Z4112⟩,⟨(R u93 Z1067 93),Z2371,Z3570,(R u93 Z1067 93)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z1579 u27 27) u29 29),(R (R Z2697 u84 84) u124 124),Z3862⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3000 57) 60),(R Z3988 u84 84)⟩,⟨Z801,Z2260,Z3339,(R Z4132 u107 107)⟩,⟨(R u7 Z1139 7),Z2401,Z3645,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u1 Z1666 1) 37),(R u22 Z2771 22),Z3895⟩,⟨Z676,Z1931,Z3158,Z4027⟩,⟨(R u22 Z875 22),(R u105 (R u101 Z2320 101) 105),Z3412,Z4156⟩,⟨Z1199,Z2463,Z3707,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2580,Z3758⟩,⟨Z444,Z1758,(R u120 Z2837 120),Z3948⟩,⟨Z759,(R Z2034 u56 56),(R (R Z3258 u123 123) u125 125),Z4089⟩,⟨Z986,Z2354,Z3521,Z986⟩⟩,⟨⟨Z158,(R u93 Z1529 93),Z2651,Z3820⟩,⟨Z478,(R Z1840 u44 44),(R u120 Z2907 120),Z3970⟩,⟨Z785,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3317,(R Z4116 u107 107)⟩,⟨(R u22 Z1088 22),Z2375,Z3611,(R u22 Z1088 22)⟩⟩,⟨⟨Z291,(R (R Z1628 u28 28) u64 64),(R u37 Z2710 37),Z3868⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u101 Z1895 101),(R u57 Z3011 57),(R Z3992 u84 84)⟩,⟨Z808,(R (R Z2270 u107 107) u124 124),Z3353,Z4138⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2412,Z3658,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨(R u7 Z339 7),Z1724,(R u120 Z2780 120),Z3909⟩,⟨Z700,(R u101 Z1937 101),(R Z3183 u58 58),Z4033⟩,⟨Z879,Z2333,Z3434,Z4167⟩,⟨(R u57 Z1244 57),Z2483,Z3713,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R (R Z2592 u113 113) u122 122),Z3763⟩,⟨Z451,Z1765,Z2847,(R Z3952 u107 107)⟩,⟨Z769,(R u120 Z2051 120),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4101⟩,⟨(R (R Z994 u19 19) u28 28),Z2361,Z3530,(R (R Z994 u19 19) u28 28)⟩⟩,⟨⟨Z162,(R u93 Z1536 93),(R u60 Z2662 60),Z3825⟩,⟨Z482,Z1845,(R u120 Z2911 120),Z3974⟩,⟨Z791,(R u105 Z2145 105),Z3322,Z4120⟩,⟨(R u22 Z1094 22),Z2381,Z3618,(R u22 Z1094 22)⟩⟩,⟨⟨(R u7 Z305 7),Z1646,(R u101 Z2736 101),Z3876⟩,⟨(R u75 Z576 75),(R u37 Z1906 37),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),(R Z3998 u84 84)⟩,⟨(R u65 Z843 65),Z2276,Z3380,(R Z4142 u107 107)⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2435,Z3666,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R u7 Z343 7),Z1729,(R u120 Z2791 120),Z3921⟩,⟨Z704,Z1958,(R (R Z3206 u122 122) u125 125),Z4069⟩,⟨(R u22 Z883 22),Z2340,Z3452,(R u22 Z883 22)⟩,⟨Z1296,Z2487,Z3719,Z1296⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

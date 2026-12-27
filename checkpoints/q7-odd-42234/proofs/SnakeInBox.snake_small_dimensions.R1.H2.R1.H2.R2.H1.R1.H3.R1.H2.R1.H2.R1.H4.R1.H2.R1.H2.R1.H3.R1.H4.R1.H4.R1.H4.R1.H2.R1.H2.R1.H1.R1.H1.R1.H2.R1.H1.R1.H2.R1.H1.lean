import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s1443759 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 106115557187741) (lf 1080992019110232232) (lf 131955623329876)) (node (lf 10805813403) (lf 117111747322053) (lf 8855513644349823500462) (lf 10805813403)) (node (lf 1400875) (lf 14698586323) (lf 140204310257855) (lf 1400875)) (node (lf 846777897163571348) (lf 1826911) (lf 109962437656616) (lf 846777897163571348))) (node (node (lf 1543675923) (lf 9298023808193998979228) (lf 62129722712165) (lf 126459138850916)) (node (lf 10671579287) (lf 128106595147973) (lf 8892402629997261095088) (lf 10671579287)) (node (lf 11611234469) (lf 1761367) (lf 3219847) (lf 11611234469)) (node (lf 1515577) (lf 59380608049220) (lf 1474612) (lf 1515577))) (node (node (lf 30238247673875) (lf 9371810785588483047582) (lf 139104396091621) (lf 30238247673875)) (node (lf 10773132750418941878306) (lf 129207314800843) (lf 1040509) (lf 10773132750418941878306)) (node (lf 11745452199) (lf 5973385289) (lf 3162411) (lf 11745452199)) (node (lf 101717107875993) (lf 131407277777063) (lf 138550679928886) (lf 101717107875993))) (node (node (lf 6789122479188201341064) (lf 1663173) (lf 140203907735787) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 7449862223) (lf 141304224653501) (lf 127005875364007)) (node (lf 106114751766697) (lf 122610245001371) (lf 3285391) (lf 106114751766697)) (node (lf 105015911276699) (lf 62129454227529) (lf 126456722931776) (lf 105015911276699)))) (node (node (node (lf 13423018121) (lf 139100906021045) (lf 131407546245291) (lf 125358687682646)) (node (lf 10805813397) (lf 56630687948871) (lf 508967238281003056) (lf 10805813397)) (node (lf 129204361732267) (lf 1794259) (lf 1153061708849987774) (lf 129204361732267)) (node (lf 1499191) (lf 140202699612375) (lf 125355600674856) (lf 1499191))) (node (node (lf 46731190509587) (lf 106115691405487) (lf 62129722662989) (lf 139653278580836)) (node (lf 14966579351) (lf 128107668906181) (lf 2023635) (lf 14966579351)) (node (lf 15906250925) (lf 48384350666774) (lf 3195149) (lf 15906250925)) (node (lf 4362543159) (lf 130307766132933) (lf 131953475846196) (lf 4362543159))) (node (node (lf 47832447049751) (lf 141300197744829) (lf 139104396091565) (lf 47832447049751)) (node (lf 125906229502117) (lf 7315497029) (lf 1040491) (lf 125906229502117)) (node (lf 16040452263) (lf 119311307448473) (lf 3178801) (lf 16040452263)) (node (lf 106115288604825) (lf 9076843046387410583718) (lf 1523770) (lf 106115288604825))) (node (node (lf 7969822190145161560200) (lf 1728711) (lf 132507192058063) (lf 7969822190145161560200)) (node (lf 1384489) (lf 16040714443) (lf 140754468700348) (lf 1384489)) (node (lf 1080969475564880044) (lf 990912328639266970) (lf 3219847) (lf 1080969475564880044)) (node (lf 855787295844221082) (lf 62129453998121) (lf 117661166649416) (lf 855787295844221082)))) (node (node (node (lf 1679517) (lf 106115557138589) (lf 131407411765419) (lf 138552827412566)) (node (lf 14832607389) (lf 14430052551) (lf 132507192074417) (lf 14832607389)) (node (lf 128655344124075) (lf 48384216432660) (lf 141304359002305) (lf 128655344124075)) (node (lf 105015777091735) (lf 140202699579551) (lf 138549740404776) (lf 105015777091735))) (node (node (lf 99516339658901) (lf 140200686117023) (lf 139104396091627) (lf 131957099724906)) (node (lf 105563922088092) (lf 1486237360290627659) (lf 1728691) (lf 105563922088092)) (node (lf 8707709976289488486564) (lf 9076798002144061571222) (lf 3162383) (lf 8707709976289488486564)) (node (lf 4362543157) (lf 1044961022799544484) (lf 105565330604086) (lf 4362543157))) (node (node (lf 118209782210711) (lf 141300197728441) (lf 8855504637150434525356) (lf 118209782210711)) (node (lf 125356406571173) (lf 15906513101) (lf 876603) (lf 125356406571173)) (node (lf 62126769446957) (lf 1794139) (lf 3227975) (lf 62126769446957)) (node (lf 4228358203) (lf 62129454243941) (lf 131953878499386) (lf 4228358203))) (node (node (lf 120407194837147) (lf 55531042054213) (lf 140203773485287) (lf 120407194837147)) (node (lf 128104447402121) (lf 8781650092566125297862) (lf 141304358953199) (lf 128104447402121)) (node (lf 12550856883) (lf 139103053766869) (lf 1245208) (lf 12550856883)) (node (lf 1548349) (lf 132506789404873) (lf 128656283091016) (lf 1548349)))) (node (node (node (lf 1433759) (lf 139100905971869) (lf 1071986469458493610) (lf 1917034)) (node (lf 6375596055) (lf 127008023109831) (lf 141303419314353) (lf 6375596055)) (node (lf 7315234853) (lf 8117540287063797563540) (lf 141304157569216) (lf 7315234853)) (node (lf 9076653869361651925158) (lf 15772475619) (lf 105565196386356) (lf 9076653869361651925158))) (node (node (lf 98966516727957) (lf 140200551866527) (lf 130307900350669) (lf 139654889193596)) (node (lf 55528088969251) (lf 15772262603) (lf 17114783927) (lf 55528088969251)) (node (lf 11879702699) (lf 1777753) (lf 3326223) (lf 11879702699)) (node (lf 4362543129) (lf 57181517430822) (lf 125356540198966) (lf 4362543129))) (node (node (lf 101715631349909) (lf 9445602264933595480224) (lf 62129856929895) (lf 101715631349909)) (node (lf 56628540203047) (lf 8707854109071898132676) (lf 8389501021) (lf 56628540203047)) (node (lf 106114751783085) (lf 122610379350171) (lf 3342673) (lf 106114751783085)) (node (lf 103916399648939) (lf 7584161895) (lf 116561118134336) (lf 103916399648939))) (node (node (lf 119857371906203) (lf 15369576645) (lf 140203773452495) (lf 119857371906203)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 141304358887615) (lf 8560118009301034123428)) (node (lf 32989107363876) (lf 139103053717709) (lf 98967321215016) (lf 32989107363876)) (node (lf 35738221977629) (lf 132506789159081) (lf 1736788) (lf 35738221977629))))) (node (node (node (node (lf 40134926082057) (lf 139101174472891) (lf 1080992018976014504) (lf 138552693194836)) (node (lf 10537361557) (lf 1026937276964864197) (lf 9372026984762097385646) (lf 10537361557)) (node (lf 10994520702001000833058) (lf 1745107) (lf 140203773386943) (lf 10994520702001000833058)) (node (lf 828761849185206420) (lf 52232909938767) (lf 116559507521576) (lf 828761849185206420))) (node (node (lf 14295127719955) (lf 1564735) (lf 68727060930667) (lf 128658162139236)) (node (lf 12819095707) (lf 128107668906183) (lf 9445818464107209818288) (lf 12819095707)) (node (lf 12684992683) (lf 52232641372183) (lf 3350935) (lf 12684992683)) (node (lf 35737953558581) (lf 59380608049188) (lf 125356405981236) (lf 35737953558581))) (node (node (lf 47832447000599) (lf 292768064666533936) (lf 132507057823949) (lf 47832447000599)) (node (lf 10773348923201055662114) (lf 15772377291) (lf 1024107) (lf 10773348923201055662114)) (node (lf 12819226795) (lf 5973385241) (lf 3244331) (lf 12819226795)) (node (lf 106115288703145) (lf 9076870068535266394310) (lf 109963645616186) (lf 106115288703145))) (node (node (lf 7969714099905612644488) (lf 1728709) (lf 132507192090831) (lf 7969714099905612644488)) (node (lf 100067236446375) (lf 14966989007) (lf 141304224522429) (lf 100067236446375)) (node (lf 132503030833321) (lf 999920078253867210) (lf 3252619) (lf 132503030833321)) (node (lf 105015911211163) (lf 62129454227497) (lf 128655746220096) (lf 105015911211163)))) (node (node (node (lf 13423149193) (lf 139100906021037) (lf 130307900334251) (lf 126458199326806)) (node (lf 14832378013) (lf 1468220762757857351) (lf 508966138500743216) (lf 14832378013)) (node (lf 129205167038635) (lf 1744981) (lf 1153061708313116862) (lf 129205167038635)) (node (lf 34088619008038) (lf 122610245099679) (lf 126455112319016) (lf 34088619008038))) (node (node (lf 46732801122323) (lf 140200686117051) (lf 62129722662957) (lf 128658296356966)) (node (lf 14966841503) (lf 128106595131529) (lf 2023603) (lf 14966841503)) (node (lf 12684992677) (lf 423386749323493398) (lf 3244301) (lf 12684992677)) (node (lf 3825655849) (lf 128108474179749) (lf 138550545711156) (lf 3825655849))) (node (node (lf 10256632915856673923090) (lf 141300197744825) (lf 139104127590605) (lf 10256632915856673923090)) (node (lf 98967590600869) (lf 14832738507) (lf 1040475) (lf 98967590600869)) (node (lf 16040583343) (lf 119311374647496) (lf 3350935) (lf 16040583343)) (node (lf 864792845495992488) (lf 9076870068535266164902) (lf 125356808634426) (lf 864792845495992488))) (node (node (lf 1269787) (lf 1859783) (lf 132507192058031) (lf 1269787)) (node (lf 3837174991453258285064) (lf 14966972615) (lf 1153060608667254972) (lf 3837174991453258285064)) (node (lf 1080969475564880040) (lf 999919527894007962) (lf 100065759117336) (lf 1080969475564880040)) (node (lf 855787295844155546) (lf 132506789404901) (lf 1638472) (lf 855787295844155546)))) (node (node (node (lf 1679533) (lf 139101174472877) (lf 129207851638955) (lf 1785946)) (node (lf 1302559) (lf 127007486189767) (lf 141303419347177) (lf 1302559)) (node (lf 1417261) (lf 121510599237829) (lf 141304358904001) (lf 1417261)) (node (lf 135802505339063) (lf 15504023779) (lf 139649252048936) (lf 135802505339063))) (node (node (lf 117108525703317) (lf 105015911309471) (lf 132507057873101) (lf 138554169589866)) (node (lf 2617548835) (lf 120410416455883) (lf 135255098540210) (lf 2617548835)) (node (lf 1433647) (lf 9076770979996205891734) (lf 3211535) (lf 1433647)) (node (lf 3825639465) (lf 1062975421309026468) (lf 116560447045686) (lf 3825639465))) (node (node (lf 100066162573463) (lf 141300197695665) (lf 9298240007368015970476) (lf 100066162573463)) (node (lf 1368103) (lf 14832738501) (lf 745531) (lf 1368103)) (node (lf 62126769446953) (lf 423388948615217178) (lf 3162443) (lf 62126769446953)) (node (lf 279256166205571098) (lf 7047274597) (lf 138550948364346) (lf 279256166205571098))) (node (node (lf 120409073885339) (lf 55531042086981) (lf 131407411994799) (lf 120409073885339)) (node (lf 128105521160357) (lf 1712209) (lf 141304358953183) (lf 128105521160357)) (node (lf 102266796671155) (lf 121510733455517) (lf 125354526933016) (lf 102266796671155)) (node (lf 35738222026805) (lf 132506789404841) (lf 131954818023496) (lf 35738222026805)))) (node (node (node (lf 1695903) (lf 7084401006900703232156) (lf 1062978719843958954) (lf 1966192)) (node (lf 10805829787) (lf 1035945575865450695) (lf 132506789224625) (lf 10805829787)) (node (lf 7315365933) (lf 990910679573217428) (lf 3162371) (lf 7315365933)) (node (lf 9076653869361651925142) (lf 1892579) (lf 109963242962996) (lf 9076653869361651925142))) (node (node (lf 116558702772373) (lf 140200551833775) (lf 130307900350637) (lf 116558702772373)) (node (lf 55528894275619) (lf 129207314784459) (lf 16577781975) (lf 55528894275619)) (node (lf 11879702695) (lf 48934106603593) (lf 3277079) (lf 11879702695)) (node (lf 106115288719541) (lf 131407277777123) (lf 126456051843126) (lf 106115288719541))) (node (node (lf 119307817394325) (lf 9445602264933327044768) (lf 62129856897071) (lf 119307817394325)) (node (lf 100617059377319) (lf 1695823) (lf 8389500989) (lf 100617059377319)) (node (lf 132503030849709) (lf 121510733439131) (lf 3318163) (lf 132503030849709)) (node (lf 103916399648923) (lf 7047274569) (lf 117660629778496) (lf 103916399648923))) (node (node (lf 1286173) (lf 14295867589) (lf 140203773452463) (lf 1286173)) (node (lf 8560118005452542083208) (lf 114912791199944) (lf 141304358756543) (lf 8560118005452542083208)) (node (lf 32989107363860) (lf 139103053717661) (lf 100066832859176) (lf 32989107363860)) (node (lf 68723839311925) (lf 1080992019110461640) (lf 125358553464916) (lf 68723839311925))))) (node (node (node (node (lf 145140366901257) (lf 103916399665325) (lf 1925227) (lf 139652204838996)) (node (lf 12684861595) (lf 1630279) (lf 1974385) (lf 12684861595)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 1153061708850118878) (lf 10994736874783114616866)) (node (lf 846776247694688404) (lf 12913288357382577569822) (lf 117659019165736) (lf 846776247694688404))) (node (node (lf 1220629) (lf 35738356244535) (lf 68726792478821) (lf 131956697071716)) (node (lf 14966579355) (lf 128106595147913) (lf 9445818464106941382832) (lf 14966579355)) (node (lf 15906218155) (lf 51682952798278) (lf 3178761) (lf 15906218155)) (node (lf 3825655861) (lf 57181383196708) (lf 126455917625396) (lf 3825655861))) (node (node (lf 47830836371475) (lf 292768064666533920) (lf 132507057823917) (lf 47830836371475)) (node (lf 99517413531813) (lf 1679437) (lf 1024091) (lf 99517413531813)) (node (lf 16040452267) (lf 119311441764505) (lf 3309867) (lf 16040452267)) (node (lf 106115288703129) (lf 9076870068535266394278) (lf 116560715481146) (lf 106115288703129))) (node (node (lf 7969822190145161576596) (lf 1859781) (lf 132507192090799) (lf 7969822190145161576596)) (node (lf 126456052383911) (lf 13893198023) (lf 140754468831452) (lf 126456052383911)) (node (lf 132504104607917) (lf 999920078253867162) (lf 3187075) (lf 132504104607917)) (node (lf 102816351084699) (lf 7047258153) (lf 131954281152576) (lf 102816351084699)))) (node (node (node (lf 147339658756124) (lf 139100906021021) (lf 130307900137643) (lf 128657222615126)) (node (lf 12684861589) (lf 1468229558850879559) (lf 132507192107241) (lf 12684861589)) (node (lf 129205167055019) (lf 50583441154116) (lf 1148553160883421374) (lf 129205167055019)) (node (lf 34088619008022) (lf 140202699612367) (lf 128654135607336) (lf 34088619008022))) (node (node (lf 46732801155093) (lf 140200686117047) (lf 110016382146554406048989228) (lf 131956831289446)) (node (lf 106113677893785) (lf 128107668971721) (lf 1859795) (lf 106113677893785)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 3293453) (lf 15906218149)) (node (lf 3825655833) (lf 1062977070778040516) (lf 139650057355316) (lf 3825655833))) (node (node (lf 100615985504407) (lf 141300197744817) (lf 139104127590573) (lf 100615985504407)) (node (lf 125355869667493) (lf 15906480331) (lf 1040443) (lf 125355869667493)) (node (lf 8781505959783715651750) (lf 119311374549144) (lf 3178821) (lf 8781505959783715651750)) (node (lf 864792845495894168) (lf 9076870067985174806694) (lf 126456320278586) (lf 864792845495894168))) (node (node (lf 10404224882845128286226) (lf 1017928978064261316) (lf 140203907735759) (lf 10404224882845128286226)) (node (lf 128104447402149) (lf 16040714439) (lf 139104060407996) (lf 128104447402149)) (node (lf 12282405043) (lf 1810525) (lf 105563317338136) (lf 12282405043)) (node (lf 846779546229620890) (lf 128108608659657) (lf 125357748158536) (lf 846779546229620890)))) (node (node (node (lf 13691617436) (lf 139101174472861) (lf 1071986469458690250) (lf 1867876)) (node (lf 2214846487) (lf 15503843527) (lf 132507057856689) (lf 2214846487)) (node (lf 3288703013) (lf 121510330671253) (lf 141304224686273) (lf 3288703013)) (node (lf 105015642841255) (lf 15772459235) (lf 100067638165556) (lf 105015642841255))) (node (node (lf 117110136316053) (lf 140200551866551) (lf 132507057873069) (lf 139653681234026)) (node (lf 2885984291) (lf 129206509478091) (lf 17114783975) (lf 2885984291)) (node (lf 7449468967) (lf 9076798002144061472918) (lf 3244303) (lf 7449468967)) (node (lf 3825639449) (lf 60480119693382) (lf 117659958689846) (lf 3825639449))) (node (node (lf 117659959279767) (lf 7121298999747529801888) (lf 9298240007367613317292) (lf 117659959279767)) (node (lf 56628540153895) (lf 15906480325) (lf 13946306041454304903226) (lf 56628540153895)) (node (lf 11216124826914795126824) (lf 122610379350227) (lf 3178833) (lf 11216124826914795126824)) (node (lf 105016045559979) (lf 57731273498697) (lf 139650460008506) (lf 105016045559979))) (node (node (lf 120409073901723) (lf 1459221259950293061) (lf 140203773485263) (lf 120409073901723)) (node (lf 128104447385737) (lf 1513254010252525640) (lf 141304358953151) (lf 128104447385737)) (node (lf 1482805) (lf 139103053766861) (lf 126454038577176) (lf 1482805)) (node (lf 35738222026781) (lf 132506789388489) (lf 138551887888456) (lf 35738222026781)))) (node (node (node (lf 1695919) (lf 9298023808194401697964) (lf 1071985919098699946) (lf 2064508)) (node (lf 10805829783) (lf 1646665) (lf 9445818464107210014928) (lf 10805829783)) (node (lf 3984766962290204688420) (lf 972894631594852500) (lf 3187075) (lf 3984766962290204688420)) (node (lf 9076653869361651826838) (lf 1925347) (lf 116560312827956) (lf 9076653869361651826838))) (node (node (lf 116560313417877) (lf 140200551833759) (lf 139104127639757) (lf 116560313417877)) (node (lf 55528894308389) (lf 14698537163) (lf 16577781943) (lf 55528894308389)) (node (lf 12819243183) (lf 5973401685) (lf 3162395) (lf 12819243183)) (node (lf 101717107974313) (lf 135805726957799) (lf 128655075131446) (lf 101717107974313))) (node (node (lf 119307280490633) (lf 9445602263833815416992) (lf 61030076833871) (lf 119307280490633)) (node (lf 127005338443943) (lf 5436465223) (lf 68726725247036) (lf 127005338443943)) (node (lf 132503030849705) (lf 121510733373595) (lf 3342687) (lf 132503030849705)) (node (lf 103916399583387) (lf 57731273269289) (lf 1572928) (lf 103916399583387))) (node (node (lf 2214830101) (lf 15369609413) (lf 9372026984762366017742) (lf 2214830101)) (node (lf 8560118009301034123400) (lf 131955422773448) (lf 140204310388959) (lf 8560118009301034123400)) (node (lf 101716973740181) (lf 995415378645057692) (lf 102265856147496) (lf 101716973740181)) (node (lf 106115557187765) (lf 1080992019110461608) (lf 126458065109076) (lf 106115557187765))))) (node (node (node (node (lf 110512261243017) (lf 103916399665309) (lf 495455339819909162) (lf 1753174)) (node (lf 14832345243) (lf 56630687899719) (lf 508967238281003088) (lf 14832345243)) (node (lf 102816082665643) (lf 1761491) (lf 1153061708850118846) (lf 102816082665643)) (node (lf 846777897163456660) (lf 122610245099727) (lf 1376296) (lf 846777897163456660))) (node (node (lf 29138736029715) (lf 106115691405495) (lf 68727060930661) (lf 138553766936676)) (node (lf 12819095703) (lf 128107132035269) (lf 2023651) (lf 12819095703)) (node (lf 12685025453) (lf 51682952798230) (lf 3178765) (lf 12685025453)) (node (lf 35737953558569) (lf 128108474425541) (lf 128654940913716) (lf 35737953558569))) (node (node (lf 47832446984211) (lf 292766964886405152) (lf 139104396091597) (lf 47832446984211)) (node (lf 125905692598437) (lf 5436448843) (lf 1024059) (lf 125905692598437)) (node (lf 12819226791) (lf 119311441666201) (lf 3326251) (lf 12819226791)) (node (lf 101716973658265) (lf 8781695141208057757862) (lf 117660227125306) (lf 101716973658265))) (node (node (lf 7969822186296669536392) (lf 1663175) (lf 140203907735783) (lf 7969822186296669536392)) (node (lf 126456052433063) (lf 14966972619) (lf 140754468831420) (lf 126456052433063)) (node (lf 132504104607913) (lf 999920078253801626) (lf 3195259) (lf 132504104607913)) (node (lf 855787295844221098) (lf 57731139051561) (lf 138551351017536) (lf 855787295844221098)))) (node (node (node (lf 1417373) (lf 106115557138605) (lf 131407411962027) (lf 131955757547606)) (node (lf 14832345237) (lf 13893181639) (lf 141303419363561) (lf 14832345237)) (node (lf 102266259734699) (lf 50583441154068) (lf 141304359002353) (lf 102266259734699)) (node (lf 30790016876566) (lf 140202699612319) (lf 131952670539816) (lf 30790016876566))) (node (node (lf 46732801187861) (lf 140200686117039) (lf 132507057873125) (lf 138553901154406)) (node (lf 88521290514584) (lf 1663051) (lf 1859763) (lf 88521290514584)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 3326221) (lf 15906349229)) (node (lf 35737953542185) (lf 1062977070778040484) (lf 102266795671606) (lf 35737953542185))) (node (node (lf 118208171548823) (lf 141300197744801) (lf 9298240007368016167084) (lf 118208171548823)) (node (lf 125356406538405) (lf 14027432133) (lf 876635) (lf 125356406538405)) (node (lf 1450033) (lf 119311240331416) (lf 3162439) (lf 1450033)) (node (lf 1531963) (lf 1908841) (lf 128655343566906) (lf 1531963))) (node (node (lf 102815008792731) (lf 1613893) (lf 140203907735727) (lf 102815008792731)) (node (lf 128105521160359) (lf 16040845519) (lf 2089087) (lf 128105521160359)) (node (lf 12550840499) (lf 121510733455565) (lf 117657945423896) (lf 12550840499)) (node (lf 855786745484361882) (lf 128108608659625) (lf 126457259802696) (lf 855786745484361882)))) (node (node (node (lf 148439304618014) (lf 139100905971885) (lf 1071986469458690218) (lf 1884262)) (node (lf 4228112407) (lf 15503909063) (lf 141303419314385) (lf 4228112407)) (node (lf 4094009381) (lf 990910679573217476) (lf 141304291786944) (lf 4094009381)) (node (lf 7010591510958326464662) (lf 1876195) (lf 102266661453876) (lf 7010591510958326464662))) (node (node (lf 117110136348821) (lf 140200551866543) (lf 139104127639781) (lf 138554572243056)) (node (lf 1351717) (lf 14698520779) (lf 17114783959) (lf 1351717)) (node (lf 7449600047) (lf 9076798001593970114710) (lf 3260687) (lf 7449600047)) (node (lf 4362543145) (lf 60480119693350) (lf 1490998) (lf 4362543145))) (node (node (lf 119307280507029) (lf 9445602264933595545776) (lf 1957999) (lf 119307280507029)) (node (lf 56628540137507) (lf 15906611405) (lf 2072701) (lf 56628540137507)) (node (lf 97318524526761) (lf 122610379350219) (lf 3211601) (lf 97318524526761)) (node (lf 105016045559963) (lf 57731273498665) (lf 109964048269376) (lf 105016045559963))) (node (node (lf 102265185861787) (lf 14295834821) (lf 140203773485231) (lf 102265185861787)) (node (lf 6789194545579406164104) (lf 132505178595529) (lf 141304358887647) (lf 6789194545579406164104)) (node (lf 33538661720085) (lf 139103053766813) (lf 128653061865496) (lf 33538661720085)) (node (lf 35738221977645) (lf 132506789388457) (lf 117661971955796) (lf 35738221977645)))) (node (node (node (lf 13825851550) (lf 9298023808194401697948) (lf 1941613) (lf 2080894)) (node (lf 14966595743) (lf 3837319124235667931144) (lf 9445818464107210014896) (lf 14966595743)) (node (lf 11879686315) (lf 990909030104334484) (lf 3195139) (lf 11879686315)) (node (lf 9076653868811560468630) (lf 1876069) (lf 117659824472116) (lf 9076653868811560468630))) (node (node (lf 1237015) (lf 7084410014100092207262) (lf 139104127639725) (lf 1237015)) (node (lf 55528894341157) (lf 15772278987) (lf 16577650871) (lf 55528894341157)) (node (lf 16040468655) (lf 5973401673) (lf 3227941) (lf 16040468655)) (node (lf 106115288719529) (lf 131407277777095) (lf 131953610063926) (lf 106115288719529))) (node (node (lf 119309428007061) (lf 1630405) (lf 132507192090855) (lf 119309428007061)) (node (lf 127005875314855) (lf 7449731143) (lf 141304224653533) (lf 127005875314855)) (node (lf 132504104607919) (lf 122610245066907) (lf 3342701) (lf 132504104607919)) (node (lf 105015911276715) (lf 7584161893) (lf 125357211287616) (lf 105015911276715))) (node (node (lf 6241361941) (lf 15369674949) (lf 9372026984762366017710) (lf 6241361941)) (node (lf 8560118009301034107016) (lf 131955422757064) (lf 140204310388927) (lf 8560118009301034107016)) (node (lf 846777897163571364) (lf 1135028616360984732) (lf 105564391079976) (lf 846777897163571364)) (node (lf 106115557187757) (lf 1049465172316979368) (lf 128657088397396) (lf 106115557187757))))))
set_option maxRecDepth 524288 in
private def p1443759 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137c1bd86150a1614142fc8239096e007c31e830d04de09c42f5828f04d90bae2278263804601e4013836b0c26132c30f84c50c3a07741b6810b08ae103c16a846108e208e430d861703d212ac1ec83b5050a09b413782d3002a0dec2fc81df861a0ce4196863c83bb07740f484ab09da102428641dd83be13a427a84ed081612ca013c023021604340138613098a187403c84cb0c3e098c1cf84150862186c21b8615083e07741c083df074209bc136828505d6007c1c88607064a0ce418b863c873f102427b84e684c712bc20584e709f607a20eec41509be07540ef8501096507560f484ab0a0d009e1b482030c3e130430e802706ee005203cc023021a077403c861f03aa1874262861306120dac101c38f03b30e3400f41d580f2187c01181d503b207c4085820d040608241a380150bba1684131848b0c3615641cf86168ab312d41cc84b28917143c2308507094e10521cfc1b103e20f640bc817b073e115c227c39d08290e7e1db83b501660e0c25384b70972105430385b705aa13c414480d90126139400b83790a6617e4290802b0a3e00021c1c39d0965098e16285a1095a105422b846108e2186c131861686fb00ac187426387b206c41db817902f602cc13142b58a4203643254263816e12b418182630bf20ecc017802b0c2a044e00080bf022501e601181dd02161304265861d0c26083400a802786ea0c241b440238046009c25684af03da01e415a861f0982132c30e8613041a082c1b4833386ea005215ac0790046009c25781ed03de12b411c823705aa007c20c83470c3a1314309838d06d501e60118027095e07b40f780790c3e08e411b801f056a0b0419940278046009c30f837d05aa10741c1865d03d50e0e013861f06fa0b5415c841c86fb009c30f8023047207ac0f784b10572106c1a3861d098a184c1c7836a868f083421e42b985860ae4199c613098a1874191c20d04160052013c0230982132c30e86130586009a03cc4c10c3a08342ac4027883610f4106837703da12c41b44023804602140138075073a01e416a861f0982156430e843d091501e620b841d025e01061668014804f008c04286130cb213141cf4023873a113c0138079010e020c03d8613098a18741ce806b0046079c32d865d0839008e25584b102e205bc27685b70b42107c21884370c3618541ef83a3074202ec05f826f063e17e41398271001a17ac293851d0a3600040158023007e011c02086070ae20a441a38332804f184c262861d0996187c1ce806b012601bc11c80a5014210f40f3848b082e12ac258817102de0abc22b846108e213b42db85a10c36185c1b682cb04c2099c1ec837d066e181c1a983b7076a0e0c19180d701b20a1c00b85eb0a66148428f80010046009c012857106920c72227c07500e60b74161843d083a1874260844e8cbb0b0c15f8613003e132c11b861e8cb7028c0a5801f08ea0ba430f848b0982132c30e861300e610f232cc613098a1874245808504160ae400a45598982132c30e86130416151e15d801489170e7420d444f8c3e0b5623b8475003d053e0ee808503ae01d40a782d50c3e13242608619073f10f430e414f83e20f7c16e861909861324210861d0c3e080c10582090bba00542d08375056e06c41b1838d003e05e41d080bd04de161c16c82f3090e122c22b8459029e185c06e814c85bb0e74161841a85ab01d40ee8085073e1214097801505ae0b341b1838d003e0b542278477073a107216ac085025e005416a82d7058a07c410182090bba16840d8817902f602ec05f8025063e17e4015802f02530004089c00d0a36159429341038992187c03a8103003e0e3415e8362820715642fc84c90c3e01cc0e7841f026608dc09482af059a0d8400a8113024a113422481e70c2a186c255850d08ae11ec30b863f076e0ed420383a30742121c059810304e609c416e85468253132430f82370ab201cc1a8836307020e24303865903ce12bc0b784e90b42143c27b861b0c7a0c940948285002a0b541364659883e04040838015058a112c16a84470c2a186c30385f9067a0f7c1928607050a09b41cd861708b219722acc4c90c3e01cc03a841f06a20c042ac801f09d208dc287861b0cb20d8c1c0838909e613dc303865b0202041c0f2801509660b1413d839b0c8a0c5c30b833908b20c9432ec407090e0a2414382b10aa70bd42a985650aa9196e0f384af02de1684094801504f609b418b828506720c92094c41f089a04a430a814d07be0e8c1d080d3017a09bc2c3826d01ba0a141dc86168cb313a4287861b00ea007c11b830100e60b341b08015024a113413081e70c2a0c5c18f84ab02de0f7c286803908ae11ec1a283490c2e181c2f58657850e0ed22acc2bd0cad151e2a382f50a46156232bc30106d20d8c1c682ef0c3e133426484c10b92186430e8073087a13b40ee8418887b10fc21e80148cab0b041c6836281bf12bc25580de85270e8424382f305e20a4c329c2710bd50a4e1428293076a185a328c2bd04d9193e06b80d90c9b000400b851f0ad214ca325c533002d134e26985c88c930994130841481bf037c1e44647806a0c72322c3d907be185c1c986148c87181c19f85ea8c8319042d881b10b2919060d281a90b3118fe31f862107b2189231fc3d307be18b231ec5f9067a181a31dc0830029) (q (ReplayFast.packedGroup 6 0x7541af84c90c3e143c279861b0966053c1cb861483bb000430c84cf0c2607541af802709861874081c10309d907560008619099e184c18480010c32130c30e84c90c3e133c3098027008a080c11b81d506d2077427681e1841a082c0efc2b70029077615780010c32130c30e84c90c3e143c30d84f3099e184c1018237008a107c27081eb03d204040a084af04ce101c1e684590c2d07560ea850709ca083410584a9002a0b341b44045804e000430c84c90c3e130c30e84cf0c26011427b84e9041a082c00a84e5059a077425881db06d1077600086190992187c02284cf0c26140c101814503de0d7c261861d004e13dc274820d04160054272844b0c2a11bc0a7861a808b009c00086190992187c261861d099e184c02284f900de0ba41b381d709d1011601380010c32133c309804505d2067e184836281eb0b34272404580021864261861d008a03d4106819f0029073e1848364833f000430c84cf0c260c240008619099e184c0138151856e0d8a022c0010c32133c309804503ce07a40a2806c81eb000430c84c30c3a133c309820b008a079c0f4810700db01d400f4045804e000430c84c30c3a133c30984b109da040c1b2402780021864264861f09861874267861306ea0ddc00a820b004e12ac022806f01ea1424036850c81eb080c1ac8093820e07aa037c239046e007a036c0010c32133c30984c30c3a009c264861f0962143c30d84df095e0dd41bb80150416115c27c84f700da07ac1b5810102420abc13084070766108430a406d88ae000430c84cf0c26130c30e80270992187c25881710b6e143c30d84df008a12bc1ba8377002a082c0f2835d00ea007c09f847b0262185c05b83d9076a0edc14280d504da161c13780c7074a1852022c027096212bc25580010c32133c30984c30c3a0dc42fc836d0992187c1c682bd06d6078428682ed04da09bc0ef402780021864261861d099e184c1ba8377002a082c1b885f906da132430f8027008a079c0f48101024a041c1ad807506b2007c16d84e70a1e186c036850d0966115c1cb86450c2a108420383a1090e0b1c15882710aa501b630d85f9094e12dc25a863d0c2e11641ec83b5061a0a14137826c808b009c000861909861874267861306ea0ddc00a820b06e217e4264861f045608e411a82370bba007c2db8203008a07b41ad806d09fe12d427a861709ce107c22684490c2a18fc30d8459052501b616d822309861874267861306ea0ddc00a83710bf2132430f806d0a0a115c23c82ed08da185c30d84e7083e1134037861480f30124023864e80df0f441db83a101b209c413981a9031a121c01f82f5066e1554303851d009214c400b406d89f2143c30d84b30c8a09ac1cb839b05e2185430b82f308421164243404583c600a6184836a804f000430c84c30c3a133c309837506ee005410584c90c3e0d740f681e9020e08e4011c2bd003d0006011810b021a0004022861d0052187c0cf801f0472009c255807905960054106806f03d1009e01180450c3a0004206806d0052187c011810d033e007c11c8001082214341c08093008a18740a885070c7a181c19380a9013e02942fc80270c2a104c206810b06da138c186830f03d209bc012817102de0ecc1d685b70196010c07980f500c215c20cfc2bf00010546208810d023a0afc00f411d896e08e41c8850c8127011430e80010046042c03c82cb06f6005203cc0450c3a008c000840d00db0ae427640298002132c014402780020ae4022861d0046000420684ed0002009c11c865c804f008c000840d008a187408582cb002a021c01383770c2601ec1b6830b06421044157810d0202073c28381e90a1a1444287816f07020b9c2ee863d0c36168400f830f061a024c015827306a601b429e851d0a4e003421581f7017e054408e404580021314014c2c30c25009e25584e709ea07a2000c023021a01e401384ad09620c1c18486130996131430f861d0052105420f84370862185430d804503d208e411a822b003e16dc2ee82db044612b425482690001035e06a818a8003181c1ef81a9031a062c1d180470092034c0598001079a147c15a8616808b008c01383090c26131430e84ad00521054218861b086e185421e807b083e132c30f83070c0e12c42548079021a078c03780830a1a007c1c0830305b617e431e83df064a0c9c1d083a304e209cc05b81850b4202ec05f800d0a4e14a428e85210a3614c42a7855700020a3417a8045090e116c00b40298046009c1848613098a1874265861f060e181c25884a900f2042c22b840905aa118423884ed012608e430d861706da07a403780a107b2005418182c50bf218f4186830f076e0ed406982870512067c2db80d701b2005c29885330a3a1484293854d0aaa147c13a82f50002121c014842b0019009e011810d0216009c0ee861f0982132c30e861300ea01cc00f839d087a005420a837505de0d8a0eec0270046043408581dd0c3a1314309807500e6080c16a839d002a0d8c131c2d708290776011802703ca01e408681dd09da156420f843d081610dc218808300de185431f801f074209bc136831f051e194c2fc41dd8046009c0f28079010e10f40ee840f09ce13c425941dd810e10f4227402784c6008c03c802706d6184c265861f098a18740ee836d021a0bac21e840b086e) (ReplayFast.packedGroup 6 0x1a6c1be84c302f213640fc811902260b24006855f08590c3e21d830e8d5300cc1a646a7810a01da352c11102611a8e090810e8d43022412c469f834a05e234ec399096a0f3234dc1fb09b9044e1398112837f08b40df81968d3311c428346978a1e141a34ac1fb02f1136626c830c8d27143c28442c789720b1a348c46308291a3e1b1868d85de1052345c475071a1432344c50d091e1422343c2350a191a16289822d0a0d045608a82428d07118428c457f821a08dc0f741f983f215fa340c0e3079919fe1b883e786020c7a1f1c4a90a090bd61f183e6836b06d417a467d867a0c3a33dc10d082d10ee1be80bf017600bc1398128813f027c0584439887610e400a4679850e0f741dc464d8512193233bc21704320052081c4e709ca085c10c81028ceb07a409181ee8ce708d40f344d38002134a338c4c7057300042e441138176044a0e2c1c50571014e05080528ad312bc2b443e5817a0f941d1444b82ca128a1f3c0bd07cd09a622582688cdf196418f466d899a187a335c2bb0cd3106c20a8145021d199e26886348ccb009418f466386020dc418d4661882a137c1b1465d8cba0d8a32fc123082d197605283688cb703841e64659810600e2329c26106c5193e21b84ec8c8b099c19b402180420c9a31dc2bb05f503d61b884e9060203d40ce444d89d2139c22682cc8c63133431c40eb872a0eba002c00501d513161b684c48aff00bc0bd4215872a10ec1d940f5842a075407a856306d1067627484e5033a0d920dbc1b706ea0ddc2bf42e185c20bea181c30304fe09b22bfc43d03aa139a0dbc4e509d2085421e41b3836606dc0d88578836715fc0d98598835f07cc0d74615821210622f7c5bd084a16e22c5c55308290b9e00e82e70ad310741cf810e8acf131c26185ce8acb0b8c17e454b8a9618d421286288ac7029403b454b874218a2211c4230c621094312452f872a104c2974541891e124c20a453f898e13042ea438386060e0a054c0a900a9109e1cd83c28847108c21386228a5f0c041ca827f05860c7c20a839f06d210e431d431d863a023c18b441386de104a295c415073e1152209c35706e60e7c00a41af835e104a28ac2c304d90e7e20a812508390c1e09080ca834f08940d380d682d30c1c1cf4139827205a2006c54b001913562b1853e87ab15a41ea44598aca15021eac56709a90036297800c867f14ac006432b867e0caa10fc3d5043d0bae28a82ea857f116415f44cf8972133a0b4c11f02d11606048837f0ac3004c110455b858210522acc5390c090b1625d82c48aaf10341b44555820e05322a9c433086a00522a8c43d09cd14a608581e6802f14a400b413788ae0e042854135826e04d40c5454f852e0f0a296c00d0ab614b2159c2b303cd15360f881e68a7b11c4286453b813e02ba29cc4c90bfd14de177801e865f12a4197453585860d8a228c3890a19111618284b28813026c04080ae85631114158437b87c610221bcc011001e11420cec363025e021407a8014832f0674255819686570a1c195425186f60de400a424984a209240cc453387a60ee2168c2d105f514c623782370a0d14a62b285308a4f023414645238a1a141411585188097005c02585370ac214ea290c16d0972147e1ce8309096514761ce848a873f12ec14b839e89c3143c23384e0853f05cc259400380060a7a28dc4b7065913c625b8504831b063403c818a89c312d428244cf8a220b1a265c27707f51316137830c89170b0c20a448789fa10521f4c28507d111a60e580350399116e05e83a4889f107c1d0414f829e005a221c0d5076d104e05e817886170d0c185441187321052207c33d064d102e02183268813054c244427184e20c321f4c45707690f9e21083a287c3143c27341cf896e073a1ebc50f09c906ee0dd825c87a3010c1af439f80a60cda1c8c0d507710d7e112818c86bb10841ef83a086a7010c0c7402d805a0c42199c1b103e605e2190c28706490c2e016830e85eb00b40bd421f84e20e8210ec21f001e0872179c30106c90bb627484e706f60a320eac21503a90b8616882cf07590b1614c82c485b70b6c170858107c617b2170c3e907c2162216dc2db0c49084e109844b089a0b82175c2130892111c170c2cd002a0854274421389ca139c10982cc85b717cc1f3858e85ab0b542f783e70b150b561ea83d70b010b361bb8332858f08b428442c588d20f0a15fc3d90cad076e0e181da857305bc0fe817e856b005c2918538856712bc20b42b188860052146c44705190a4e0b8823503d10a3e23c8504828f051c00f428d8892005213ac2c306d1066e0b8819a84d3113400a41f782da12ca0eec38b066d076e0b3825c83ab084c00a41cf87120cda0a8c289064a0b841da414f8a6a158c2a8410385a6005207ac2cb01e9011617680278296007a000c0010c32133c26186130c3a009c022814f0206000430c84cf0612184a0a7c0010c32053c01384cf039e184a022c14f008a009c00086190992187c261861d099e184c106820b002a05441b2836709520acc037850c82a3000430c84c30c3a08341058015029e011401384c90c3e133c30981d70a1a12a40a8414f83aa053c0ed81dc829f000430c84cf0c2607541af8073004e130c30e81dd041600540fb84e5088e112c30d814f0c2907de0008619098618740ee84cf0c26))) (q (ReplayFast.packedGroup 6 0x1244013823306e209bc173826104be1b1413b8309065e0a3c2a542e382e20df2147c309079e08dc11585ad003e126c24b82e3051e0dac1ff81e303ae04c405b80c50c5a0e942ef855f0b4508ce132826105ce009c23182cd04661246085841a8467118c1738027059a0b4c14182a90c6e097c130836d04de0bac10585ad079e1244119863d061a1562248c143027a04c405b8629074a18d2231c2e704c2097c31b85ad0612118c1b581e305ba152a19ec605067a0c32177c49902620bbc24886df85e2007a231c2e704c2097c31b85ad04ca02ac2a586dd0c92118c00f45ad846e08e400f838d08da0bc2197c0ab0de1000e32184c9000508ce1198241014e02ac197423384661b7c2d6451b8712146a21dc1e306d50d9e1b582c1003d0cee169816f0c6210ec1bf81030496145a173c02706ce0e9c19d86dd05ce0d52281c3570a061052336c4c70b890d56184835483ef12e40fb435585861baa19dc33b0ba9052e05584bb070e051c00f814b07990cee1b3827f04f2097c37680ab004e0d541d3836d04de0e2427d85030a020e3425986d5028e007c1538173079a0bbc081833b098e175a1a1c63d0686131c36d433b8b8a170c1a1833b0b8d18c60478091030915be31e866d06870c342e2433d86860cf42b742138a22084a1b3c02706ce1bb405583570d7a14dc324453f8a7e18c2376c6ed004d035e37c84c70b5e173406b857c8df3170431780d70b211bde26385ca85df052c17746f5865e1abc1b54367804e0d9c379c3710ad91bc6051826106d50d9e01382d304de0984132830906ce15b41b583cf0baa02ac166830906da0e24280838d003e1b540a1813d0de204c405b863d074a1bba378c677053d1bbe18685fa8ddb0c2413086eb86ce0daa36dc6030c22199e19e830c86cf021c0518076804f1b6c333826106ce009c374c415083212b40f1836886cf0d8c1b384ad03c6106a173c0ab05ce007a373c655003d194e18086528db7199c13086db0d7a007c184836304ca0b9a35ec14b0c2a1af20c9c171061209f425981930875000e2f8858d0c56183400185768c6318c42e946e5841e0612001c28700050646031819100d11b8e0f981b48cf3007411f40d581aa19e236fc387003d0b3e0e38180854f0a9c16782fa8ccf199c13086e306121b7a371c6e50dc6152a372c66704c208dc184836903ae13b42a546e384c21b6c00f819f871a067a333c261061215b41b186e30bab175426684c90b9d175633385d48dc713ec27246e18be20d042ff4637854e0b3c14145678ace175a0a9c1530bbd108e21186270c66108431b46df89da075c1b446358992188a2a5c6350a951b760a58143082d1b6e05580a306cd1b6604180768c730aa418d45ad860a12fc196456d8ace174c2688632845b12e4116856c8a370c1428d42a185520a8419645938b2616b2316c3a50c4d18a61d2862888b7116c2c645938b26116c31445f38c5a0a1c2f946358982130c31a454b8c72132431943b78a960eda2c7c58f0c4a0f942d4454b8982152a1aec5fb0bfe0d7430046ad8c12183c1ae860c8baf18dc30885f50c5e0afc319459b8bb617942eb85e1057e178a29ac5a50b3e16a42d382bf0b350a3e25a828e876f18dc319835d0c4d0b7e00a82bb0b150a2e21686ac842f028402a414f87a60eda09ac3090a69025e10b844909cd001606a83b705be00140c7818b026a0a2c04b814e8daf0c041308368878f0f341e3839308051a5e23786968dab08ec369c23d003d036e06d819680af0c7c02b8316809b08f402681968d9f014436742ef827a128a013c0ab05de009a19fc4d5067d19a616186688da3131c2e346cf88f211ec00f456d8a3214122b5c00b0696019a19ac5310a0e11b400f432f865e0cd224cc499092604c2107c211041e0052294c52906c9151e18082f30a530d8c03985468373082c29441ad835a15b40d4856a835b06e40d685b08d9b12f411d86b0888f111c33b46cb88f6141a234c20103fe0052106c50f0419045e0bf84690309045608b81148237078c08740bf87a602fc1d1811b02f11b261e983a08d8f10c420c46c586e60dbc00a425184a2114a361c43d082d1b06182836b039e0d8c35fc0870d5d1af608784188d77129c27f84148d73054435bc2250d6b06a40c6410f8286043a359c37506ee19dc2a841f983f21392358c47b0a191abe05080768d5702ac35546ad80e607b2355c0a306c91a7626185a68d3711b4282469986d60d8c04380768d2b003c1bf43cb8a120f2c282447f847611dc283447d829612021e5c0a7008905260a4801e878f0f2c1e3446b88fa007423f42e785de0b9a08cc46b023119ce238869c8ccb05c43394303872e0c0a0d1c1a302f1193628b84e68abf06c434a4199897205c411a81988abb0b0c2a041cf860a073a292c4610a2608ac28344d9886213921c2c66502f5066e11a819a856b0ad42ae8384807700ec0c2424782a6091a194c33d06510f2e25383ca86fb12f4259420984d6099c20a40b9841205bc0f34017896a1a62002c18f008e010c0c58097076e0a1c09a864d002e02e4292800484e30d041384183830605fc046837c887705bc0bf842d840a081c00a437d825e0052164c4ab03d207bc04881230029086616b80910029083627484e5041a0a320fcc43d043213a208cc3f301ba0f12006c1b103f6) (q (ReplayFast.packedGroup 6 0xdac03a8265059a124410582830c6e097c001826f079e0fe40138103084902a60c886ef0cce02f41d24027891e0374013407f80fe097c130804300d20d4c1b6826f029a1b04054414d80860d4c03f856f06a60b4c1d383ab00fe098413c80ab059a0ddc184806906d601dc00d801903aa026c357825f00860cdc37a84ab097e0d3c0bf803d0299075617581d50802120c0b086a4829b08a41fb814c8453002c19d417f8cee05fa0dec26f068506462c2860b088616d20a6c4830ba903be258835b0ce901fe1a9807f00860db4137825f01de02a631e80a881e30c3430040ef84de146c072c339015102ae021809f80d20d4c1698261061208a2033c0670c1901fe04f83ab074e01a41a982d300fe0b341bb820b089a145c1e6827904c20bfc248830904be11ac1b582f100d9027e034835305a6000c1fb809f04c21a2412f84b905920644072808700ea007c00a846f02b6155204fc3ab00d20d4c16982610612097c1b5808700ea005403f820b089a125c24780dd093101fe1a982d304c201a4184836b010e0e9c00a84910a9500362fb85e90b3e176c1a0800c80cf199c2ff404384fe132c04f835306e2010c2b684610c91010e0018069013e0d4c169827f04be09840c886c504ee0ffc0b183130a361a2425c830106d6085c25584a706e20c5413783cf092201d403f801f08de041c076814d040a034c07780f100ce190405581930986063c30680430aed0646236850b092e0bc203fc16308d201fc0f38497091e037608386de813f0d4c1b886c50a96099413084910a7d024e23481ea80d306f4034838900060d4c1ac809f01260b32034c35300d209bc31e836d01530c342fc4093870e17541058092813f01a40de835306da09bc24386db09861862034c1bd06a60dc42b6835306e209fc13b81bd04ca097c1ac82d3000609bc1e782c900d20fec20183b701ba080a034c35306e20c4c0de825f00d2146c2a5406980060d4c1ac86c50cea05c40b7837104fe0c541b9831304ee06f41c0826f079e190c054838b071a080c153846f0296056c083809f029a07ac06981f103220fcc07780f100d20df20c8c00b0a6e018c0c8438b86a60dc42a581bd84ca0d4c1ab826f05ba06f41738387003e0e3c1c584c10adf0db4137856e89830e3c1b6810b059a187c26086da87170d4c1ab826505ce06f400f838f06e20b74362810b0a7d0e1e1c3838b003d09f61d5827d079b11a41e6801486a70984184800106a60da432e86a709d915ce25a86ca897b12f432d40bd8b3a02f42c1455f8806156625a80dc86a70984132840908bd06460d9819106a5009e013849886fb02ac0c984c306f9009e01381e6879b041c1e6453d868217aa29cc5f10c561834370832081db041c076813088130c2432e840905ce007a22dc3a7096510962c984c90c46116c2d343538b7218241a98572829711bc289814a84830fc41f9824083230e941d08425032114de31185a70b1a16f405e869e89f316fc17a857a81db03b40a641918322164224dc3e50b55121e1c4854a82ff061402f817e838b130c315403b82de07f40e2803a85bf118416f4483882a0b9c241445f8c32130c30e442b8b8a199c2e344118bb2199c2ed41dd860a07721bfc37f0b9d102e050833688130b0434743cd82b204c20dec2c10d1905b60b681bd02fd0dfe2e185cd0b8e0afc2e8437d8c1a102c2bb434b8b92134430c42478b0e186c12385dc805b17e42d0802d0ae10cfe230850a8677072c030432f811a1a82188c4c70b910bbe243836280ff095c12c81c90811015631e85c903a60bbc03f8311018201542dc40c1874a0e84215833f01810c462f282250b7d0bbe17785b280ff0c4403f830c82a7054c2c442ef844a1762173c415028a106a147c4770c29093e23b8109082d093626385cc849712d429e40dd88f603741e640a586c602941b4424184c20ffc22f841084670e041c482278c8619c4308862f064217d20ebc6d70cc6029605286d8832716e42f783a0832302f42d5414b82be128a058c5d30b2217042f381ab044a1be2055c6270bea18bc30882870a650196287856c80ab08942ef402782de033a001c2e7004e0b4c1b6826f0612098412f80ab065e052c1d5827904fe08cc16683770416113409e801f00060bfc058833b0a2e00f4113824d049e092c09881e306d60e1c3218055069601941868539067902c60ec84f905e1000e173830901560cbc0a583ab004e08cc166820b027a007c1bb827f04f2099412f826106da09bc1e783f707d60bac1f081d700160904058838703260d2c01e819100060cf2119c14b04fe0b9c18480ab065e098401382d3046504f60a1813d026108ce184837f00e60a3c1b541d786120dac0f181d70262126c177422986d6021c1bf414b85ce0c24055832f04be098401382d30466052c1b8827705fe0fec2ac854a81570994130830908361b7432481e306d602ac29b414b804e0b4c14182a90c6e08cc132825f04c20c24173836d04de0cbc1be814b0abe11ac1ae85ad0452007c1c382f08b5b0b34105864c8abf146c1ae414b82960d761ae86670d59052e184814b08c5156611b801f071a11e4178437d804e0b4c14182a90466097c1b6826f06fa152a231c4bb06590df61e7851b08460e842fd86670c110a3e2a581d9846e0762119c26504c20b9c01382330d8a) (ReplayFast.packedGroup 6 0x6f2018c1d508c20644018850f006e032c2828507071e02141ab83d6810b1af400f4037801e118425386c302460f82018c1d503221184067821d00aa00c401a80cb0a0a141c1c7813d003d00d625384a905860bba018c1d500aa064410e80cf093204241018134801307542308089060200242498553086a10cc1498373006e00d4120827d0636099413083ff083a0da408780850a0e00c41a640098112000c0478009006b003c05e400987f2000c18081d50012004c15d836f02ea0cf2004c01502c60814230800902460b72004c0c502da04c408480e7015e00240c282c30ad1002601a800901ee05f41c140af894e122a047c0030112075423083ff04520584066800f011e144c1a9820f02ca112c05782f701e70d2412c40cd84820052047c1d50112000c2308191011e03cc06685070a0a0e7428140f386020c4c18f408f894e197c04740cd83aa1184066868901af0e7420940cd83aa13ec1aa408f894e12ac25c84170242045a044c1d508c20d0c24984950aa610d4219808f06a6084406681c303b6095c044822f01ae032c00f40d789560602066c0f308c20d0406b80cd06a606ec28380cb069106ee25484ab0dca020c197850106c9035e108808b04ba09640dd81a10446035a079c22b03bd023e0ea83410686124c21984350aa6107c04783f901e6061e188821e806312ac01882ce81e711840b7820703be060c254850101e614a20c1c23903b21412047c3cf03aa11841a18493086a154c1ff829d0306023c066835b06120e7416180a5083a0da408780850a0e061c25c81cc86b700c4184839d058610741b4810f010a141c2558184811f03340474293871213c2047c34108c2023c04881870342079425c850701961b520f2c0b1049a1bdc263857d03ca16ba0c1c433086a154c0b7820700e60a4c0668183030a00c40e6435384620e3c28541bf861206fa1a4c22f003d0d1e368861086870754230851c82eb000c23082df002a129c15d81750dd2125c28343418a1e07e2141c2830be9046e27d811b06d50cf605283e6867710f41bb834709d1044e1d1811307410c2e2ba836d06e20c2c2fe431586ea0c8c27343138586029213ec0730aae09f20fcc6b303f109e61cf827885db13a424984ec83ab075430f41e9828607a2146c37105da13941468527010a0c3636b83e685ff06c41c242f1859a0d5c1ac82f085f30c8c27542f18416042c24884af03d90b8e2e182710b89090e0f981b104850b4e1b8813485730c0418b4205886a0812079c08f0c6203cc0c042ab873a19a2153c39d058609b41f4858a85170e74161839e8507131c2e1421f8c4e18bc2fa821f0c050a061ce82c300fe027c01d427d82de0a2c00a4205840a058c08580c5026103be03a867501dd09e6362854681670e7416180b284a7165c1f2857c84831b1418080bd006e18e2114c43305760be4140836f05b107d621882bb05f20dd416c41e5800a0e420efc42d02de06f60f481e700e606f20eac4cd057106fe1ce8514837b042c00a419182160b720bfc2cd0a5105d615d82d8804f0f3c137844f004d03260ba80c9059a193a0bac12b086e0e54335867682d70dac043843882c30d241808646829f021c1b5414d81de1b1433740bd860200dc05e41118752009a081c40d03d903c609281e681df1b1417940ed803e039615e819e81bb14c400f40cb871a1a6a060c1e906b21a2205ec6c5063d02ce148826c81570c241b2836300e6077a016c307005a032a054c07f003d027e232867a80ff0b043484069862e0c7c01a834c80cf19d4362405580261a52021c53d0bf100b609581ea8007009c034835305a60db4001826f005a092c25a868900860dc402a828306120a841ae4055805a01a40018027096a1424021851106a6138c166824b0a1a098423c86890d620eac1f7816b00761a92021c003004e01a4016824b096a143413083bb078211e41df85090d121ac41a982d306da010c01d86c10612007c088836b00e2028400a81bd04ee12cc28c840302c206fc0b980c5041e04c201dc309003e01d41b5402d86a601541b880270076097c1bb830900d209841b586af00ee00b42b7403b86a601541b882cd004e01a4169836d000609bc077803b04be0984132828309220aa41f8846306b900ee001835300aa0b34077820b06e20ddc013806905a60db413783a707560fac1f683ef089a0b8c17f82610a2e0dac248825f04fa00ec03a801f007a0bc41de845b03ca04c4129807f00ce085c2b584c9067901fe072846280ab14fc130809f06a6010c362826f00aa09941e78491076d015601380430482152a021c27f013d00b625d81dc804f010c03f826106a60b4c184806901560dac03582cd06ee0a0c15582a904ca097c1b6800304de0f3c013851b017a1abc03b809b01520ff41ae864905ba0404091812109ce1444074802d02ea05b431e86ef01e2115c215841101ba1b240a783a5085202cc06081f500a900b631e803d00c600b206ec5fd0cce182a054c63d050609bc1e786890a1e0fe425c850b0206115c05440bd841612441f0835c804f010c03f826106a60b4c184806901560ddc013825f05060aa437a856e804f010c03f826106a60c2403480ab06d60b3431b826504be000c105849100ea009c1fe846b05e2007c0ab80ec804f010c03f826106a60b4c18480690156)))) (q (q (ReplayFast.packedGroup 6 0x16642ed841102a2023a079c3330b4a167c2ca81510d69033e06581d4819b0b3427180c502d9032e09a84b906aa1432060c4750ab502f609a8055058604d40b582aa8163031c10a40af85820e7a056c285037d0266188861c811f0c3c0d2817903a20632045c2bb04c501fe118801e80f712dc15080b280df09343174059863a1aa41f34005800200141fa81d500b20e341c7806f0882143c1eb83e1059a0dd409382fb0112128a037c00503aa0fd41198059800a04440ea805908820f5c1f082cd02560e5c1d9405983aa0164037850b08c215b2037c56d03aa016434484a70ab90166002811103aa01642b6406781320ad202cc461085e0162032c2f307ce028c36c4059872a1b7420b86a30765009e1608027029e1952023c2c104f100c62188030806b050c363835709b100a62878461086200c428240278aa601fa004c4b708a100160048029000a188c175807a800b00a4175802903aa01941158027079e144c023803500121864056806707fe0a740378381071a0e3c261862f0b22007c237832500b217040d5800480df144c1e784c30c5e022c2c84067815a08ac28983cf07f2185c2f58321026e195a032c02905d60192013c1d50052144c146808f004e01ea02cc4b90d09009e01481d5015e08ac05883ff011e144c1468301079e009c261862f0b22022c1c6838f003e14c4255806700de016420f81fd0935022e163850b0b82115c221405983aa144c237822f02be022c12b82590a7601641f340b1811e07540148513051a00d41e783f9015e08ac261862f0bea184432b828708ae11741dc85070a1612e41c085c100f20caa057c00903aa00a4289828d0ad902b62618610815308d425c8334811f002430c402983aa00a4047820d059a112410583e0814f07ec17f406786b2019a04fc45d00f20ee204bc5e303f614da048c4b90d0d023e004845e80f7130c313402983aa00a4032800900f60fe404b8091011d025e1668097011f172426885a70bc616340d7862280f707540148065051a011c004803500f60e04047853881230f5c22382ec811f13442e685c70642170a044c46f003d01ee0ea802900ca0a34004808906da01ea044c08909520672044c505091a0f5a03dc07b09a2188c2ff82710be101ee17185ca806b0c1401a4065801215b2023c3390c7a146c1828389096e0f2c1984035871212dc14980cb0d1211bc00f8389001b029c051800d06d500a6004806503a9003625b86448013075423080090052124c24a84310aa610cc00680350456149423484ab037900d60ea835300f60a4c20f83cf006a0e041c68089003e08bc283808b097218f418886270c0616ac30885c1064e011c089408b86020754149832f07ce0c6c154834d07fe02b40e4825a8113022c04880f2806b0d4c1f1850b045e1b9c0438366801b07540148493001a154c039808f08c210d42188009006a080c044408f8afe12ac298408987c61414294836b0956160408140358052154c006807306020dcc13a400d801a00a40ea846109260a4c218841f00120224065850507020e3c11383f9011e131c01a80b0811312e42e484c701620fe410f400d801a00a42a981d508c2124c1498431083e0024180865501120e041c7822707f2023c26380b1003e12e423f408f84a6172a044c30106ca01c4021c653006d00360ea84610052124c14985530862107c00483cf06da0dcc00680cb0a0a0e3c0c3829d07f206cc0f2803588fe007a006c485079e12e4006829d07f200d2006c21f0506003437b84dd008609c40bb859c80df052c1568316806f0c041b286d9063d00a60ea8029006e027c23080d6806f0754047802903aa00dc04f838f071a1b141ab828f003d00de09a83cf03aa143c014830100060dcc01b82a70c5d00de1e78003005200dc1b98301054e0932021c6f70746131c26d85970d3e16ba01bc02903221b1404f402980520fe40ea84610112010c01880cb07ae0b341ba816305f6128a018c0370061010e0ea846101120a4c037802907f2010c1a38283011e0e04054408f88c2141428582c30d750036006867d0cd90226037802907f20754287804305060224047838107120d1c054c311064218ba04fc39d05861022047c461015e1a22044c1d509f601bc042c355026901be01483f903aa1184037851302ce08ac29284a30a16129c1c6863b082901be0ea846100de143c042850b05e20f5a042c50f08c2060c25480370a0205fa037c00903aa118403780850a0e142c253838d071e027c00f408588c208dc11c8183094e02a2037c461032201bc042817500e6023c08682030d1212a4294408588c21604159810d04060a02037c4fb050100a60ea83ff005201bc15584610a260d4c22582f7010a0d242834085894e093c00f406f83aa118411585250322129c255841505be0aec10081bc80630b341eb4029801200c401482aa806b06cc25c81e48053002401883ff00060754014850f03ea0b3417c4029801200c40ea8461010a05d4039803500520e3403781d500520e3c1c6846109f60224047c417095e07ba044c10d003d02160ea84610b02021404480cb00df01bc283408983aa0214230808900220aec16f8419095a12bc08d80c081130754042801500e600a427d8357037a12bc2a0402983aa1a2403782c10051021623084a7095601fc20a806f0596) (q (ReplayFast.packedGroup 6 0xcdc1e4803f013a034c12a81a1031e170426185bc809b12d40ba40438712060425a811d0a46007c1b880e4807b00f41b8856d007a0dc4005838900ca108c1b784b50602148c22b8479003e049c11c80750a320dac04982af0202101c30c403d80160e2425a830106c60d94130800f007a0efc2058042807b0e24030400f86020e24036400b8016003c0008017001e11c4297400b801e00040058017810a092a008c471096a141412583990d8a0dc4057806500fe1462005c00f08e20e6400084b5071e080c209801102da046400582c30732021c2a08143002d00461c6838f001e0e64238841304060004180803d02d60b0c0bb83690022158a01ec4b50abe059a007c001096a0c040ce804d011e0e4c259800f096a119c282850d018a0f1428981950079003e038808f07260c04026819d001e0d8c362827f0295003e1c98261075a003c0204071811e0e4c0ce800106020dc4109836304c201c2047c08f019b0dc422f403d896a143401e839b0089031625a8152811f00040ce804d06020d8c13080690ada0c041b18261096a138405a85110cfe023c012815308ae0e6c13384b302e6037c040841f019a13b40f881b302f50206062858e80ef019425a83010a1a08b404080e3003e01dc09b83c680e30c041b28069006e01c404d40bf86020d8c00c8261006d020625a80a3047a0dac1cd82670d01013600086f30099019625a847b017e1414117851880c312d4032850c809b00042b68301033a0d8c1308069000212d405d867f00ca0d3402f850d0776013414f400b80160c041cd8165084e0f14052836904be038418c8077042e01a40e5834d010201820cec19d034b068c22f416d8a2605b20d1c50f0519067600086f3073606741c7838d000212d4180816702ca097c19e419d80021bcc1c6838f003e0e6c000856d08f612d40008301096605ac2ac84bd080609fc034817282d70c0412f8267014a19fa04bc0970d3904961cd816b003d00b618084b302de09fc00f8127047201d428c802d012604941d9406d83020d94072806c82b307fc0ac8254827309a427681e1027105f60c0826102fa00ea04bc4c3012d05f625a839b02f903be0c08091046a05c423c80ef003d043e1c983ad0296043c055418d86ca0d8c011c0750045061e17d84a082f31b141b78359020e056c17d817903d5054e28680a306d6099c213403d88f200f2062c2db0c321224062815305ea161a026c6cd08f20f04026801e829b0c040a6413b827616e20c2c39d071a11d402340fd803e052407e416d845e15ca0b2c16502d9060e18482c30d31021e239841c800f0dac1b18087000d060611b80be82fb11e414a83c282f300bc25040cf819e183a0bbc2c30a55051e0088560808b059c0a38045078905d61b1836500ea05b6133816682d70a543284167879205241e1416585d20b941e140e985aa03a42f641618c1217b431085b901aa1622074c0e90c41055625482c906c9053e08380aa8083052c02083ac82970ec409683ac8037006400d811a827f17242ee85b7034e161a07dc1e903d9034606880fa827b17242fc85dd0ae21b8c2d0413b8b2a13e42de413989da0b6419140cd819a16a209bc2e506d504c6182832d04ce0d8a07ec13f01f904be097822082470cec091400f8022003c229412b821a1a2c094c121003d049e1c782390a11048e18a84e4824300641c7811b858600ea086c477021a0e74088c2c3083904160f18418819310dc064810502220eca07dc0ff01f604ec07340db8382036a01ac0350d2d045e25282d1093d04561b881d70175009e1c6802682270e24360410f85ae094205fc4b50d6102ee1b882b8805f04bc10c402b866602dc0d881f302f600bc01580bb0c1203ac268860c81770f6405f8113017610a409440eb886e03aa081c395086e0eb408183ae821307cc0d14105872a10dc06483ae8207098417386a3083500f601e850c81e70e5c1d640e987ba1622067c6090b3e161417a860c819b168c21085a6818b168c2bc837b0b31030e16b845481670c14198832d04ce02ca05ac30106e20672059c3630d7e0daa058c4d10bc5026e13484ed076604ac10d408f86e200da03ec47d0a11000e001834a80d713442de406386f213b201ec01b0cf1001e00d82bd00ee0daa001c099000a000c1fe8395086e04441d980c9060e0b72001c0990006044421b80b10555000e04c81d500f60c2409a806b01320b3421f803d03f203342e481d508ee039c062800507f6000c0d081ad000e03dc09c82dc800700141fd81d508ee000c05980e7018a115c1e781bf05ba0a141528139076a03dc30585bb038e15d41e885e0807b01ac04c8371079e0754166843f00060ddc23b847508ae00141fd803d00fa007c166843f00060f3c16181bf06d60a1415182a50142026c1da8063061501f62d280ad076901ae04c81d500d601ee28881b680d70c2404c80e9019e01ac09a81f909be000c10481be80d7075404c82d3000a0fec1e7807b00d6129c03e82c30cc101f60ce82cd06ee154409186c280d718f432084050b921414286806b047e0d54355406b844604cc047836500d6177407985a1022a090c0f9824502f6074c03e80b5020a15142a184590a5a13542a480c302aa10a41d082730bfa17dc35c85b2811f088c1b682cd09be138c09e80b701e6177c2f085b10bb2) (ReplayFast.packedGroup 6 0x137c082402d81b2062a012c07504721434254815506ea0d92008c0130002004400d40238b9216dc11285dc80430b0c00c401d8c2e172401683250652054403340198a16143425384a90cc1004e101801b002601ec00a40138036004c08680988027006c00980310039004e0058389000a004c31e80250bba006c011852107020e2400c860704760014086840f007e062409986170b420a240d881f3027a05ec0da80db0042091c04a804a804b006c08685c88047177401283890c0e0d442778381071204cc00d8405021a135c011802d8c2e16dc14486b6804b0e041c48018804717342e385af064a0c9c144804907aa192a00ec4770a1e00d200cc3250c0d004e00283890c7a181c00d839908ee0e0419282850ce60504088400b8bf20016005801908c200940028135003100160028277002500660d2800b800a09dc00540118032060a005c01b0026007400886c50046000c005801d0036004c011801106e200cc22b80ad0c7e00b2019c01d0036009614586c48047006c0098023004900b61da806e804b06140944023803600640868182803b004c09a801a8027004c00d820308ee035a009c01306020f9c05282c30035004e1c7838d0026006e000834a80170e540a540078582001a002c023003a002c002801b030a007a011c311000a002c169861c803b002c002810d05a6026200ac6710c39004e086801e8017002c1c083890c8617ac30b83210c0d00160668005034600542b6400f87a60f6c2f64005800a0c04007836304ce0d9400984b7066e02840764013801e0c041b18365000a007400980230ad90076180800f06c6002c00a826100850056007800506020632002c301001e0d8c1338365003a0064002822f0026005425b8131066e0d14004850900a605240a2856d02e209243324015801e0014009856d001e0014180836304c201a41b2822f07ce0c5c32c805f00b6056405540138a2202d2002c301001e0d8c1338365002611bc00284b702620cdc1a280090476014a002c013001600140d18301001e0d8c130836500d215b4237801d046e01cc0a7850d0956079c0978221028e056c0c34013803a003c00580130a32005425b807d09e100560098301001e0d8c130800b00d2166c2eb80a70a69004e00e82fd0602003c1b1826100320d94005867f017600dc0128083046e053c05c8039068a017c02e8139046e006400e83fb0c7e185c0098457029203f41da8199027602040678161008210842f940138a1a0244255854d0079003e007800b000a004c0d182030ada0e34237823702f1004e00781a30ada003c0058005071a005427984fd022e00b4009815f040500b627e84f30956129c007838d05c21274158807300b20c32009c00f071a002c002801509e613f408b84b903460e241c78381002609bc01d815d003d004e00a84b9001e002c00281a307120e3c1c68381060201a41f38317069a017c02b803300ba004c0164015801e0e3c1c680150a26037200ac0450dae09fc180801502de0994259403b81d2011c261804103250056039800f001600140d1838f071a00ec0b880a9003e13dc13d82fb009a005201dc26f001e002c00281a307120e3c1c683810112011c13d82fb002a080c0ad84a1083e0714364803a808b003c005800507120c0402283e7062e0d3401982b101e501360ad804c80b301cc04680fb0405013608b84a109f604bc07840478c5e18442fa86330b820a1c1ed832b013e195a022c389060201a4007800b000a068c1c7838d07020f9c18b834d00ae00cc02f805d005a066c009c013002a004c17d8089012e058c07f812d0941004e00980d1012d0106315860d0be203542c6402d8c5e18442fa86330c4e007c1e98287065608dc1da853308ba034c0cb80790b81003e0058389071a0a6c016800f06ae0c0a007c00f0ada0e24016800f042604541a6827f060201a41f38033072e026a007c02d04fe01140058389060201a402084b90a0200b41c6829b008e003c10140478c82175c29a859b03f60e12020c02d008a080c18083e707120c5c1a6805d0066017c005838d05360e3c11b8397001e09b415b80410a3200542008507018e055c0a480f6801f0e5c0074045805a15941c4827f06020f9c18b834d006604e2016c0010de600041c783890016011413786d7008e18fc01640478d4e018c2b140458002002c1c4856700020e240058301008a010e034837f0a6a010c2cd40458a2203d2021c1f305fd00f6320817b0a6900ee2618622805b108c35683a10c4218942f682bf0c45003e180826d06c20adc049810700b20052005c00b0712003c125808508e20e641c48181008e047400f400f80160e2425a8301007a0e4c007846707d6002416280c50089003e005803d008611e423d800f096a0e24379830106c60d941308037052e102a007c4b507260c04259838902de0a5c19b827f00760adc00f804f021e05341f7800f06e200b2021c4b5007a0e4c0058389008601341b9837100ee0fbc2a7404d80120c041c48365017e028c076403d807a068c2b6803d0016119c1c484b506020604077811d003e0a64196834502d100f601e86f3096a002c1c4830106ca00f41b18261006e028414b81dc807b002c01e8389096a0c040c080ef02fa010c23c839b009a1b141b78371024a049c11c80750a3211a40498297023e))) (q (q (ReplayFast.packedGroup 4 0xc2e384cf0bb600142fb80290c1e0c241ce81f70056167a00ec00b004a171c00d80130b6a007410983950bb6005c00180c901d6167c05b8108803b009400d8013010a002c304801300360094002863d0052183c1ef80170c1617dc161801908ae009a005c01b00260094008801d0016008400181028017001431e801b002600a4008801d004218fc012802308ae002c0168027876a0a14013402d8026004401086168047004c06540218da6092a00ec01b0026009401084710006040c00d807b0036004c014802108e218fc002863d004a008c22b84ef06a200742dd83b5050a004c002863d0036009e09a84c5037d008e002847108ae17142d985fd076a0a2435b807b0bb10086012801b00260214010401d803a185a010c01b0026008200ec5dd004600740d4802c804b006c009802f004a129c25484ff006a0b0421d841c804b009400d8013006a11d42918309004e12bc28f402f803600cc25384a9095600d423a80c10caa00bc04581bc806b004c01a801a806704ac00d4031806611d40188504806b004408d4033895212ac091817f09ea06e2012c025003500c61608309033e05fc26f810b083100960088013004a11d408d40258022004c0128031003e129c25482c10cc2048a018c013002200942868505003e0b04184819f06d6) (ReplayFast.packedGroup 3 0x8e00680130016008401182c30225008e0058291002e0034002800b002601ec25b85090022008400180b304d604d41a782cd09be039c16e84450d46047c0b98023027e185a011c1c701f1005e009800b001a008400b400f801e0ed2006c0010026002c008801f001a008c2b6400d860a0032011c0130022002c25b80090d26120401186cf052e073a011c0110016002400984b70d26120428485110002007c14b81dd007e013c0d685c900d60d7c0584021860a05fc21f8190802b143434185088017002c00a401d8a260cfa005c01b004a002c009801988ea0b0404280188017002c00d801300220074010860b004a)) (q (ReplayFast.packedGroup 2 0xc0048121060a001405e4009801a000c0098011003e0024118801d0242001409a805501860aaa004c0030016004c00884b7003e003400a81210109000e00680130016008404280130016003401080170006040c0058011003e008c02881cf0522004400580170012115c00f802300a2073c142800f0c2d) (ReplayFast.packedGroup 1 0x75400084d30c2500060098003001600041828007000215b40018013003600c400c40038016004c008801f001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1443759 : (runProg 5 (evenMask 217) (s1443759,get4 s1443759 0) p1443759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h59 h60 h61 h64 h81 h97 h112 h122 h125 h188
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1443759 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1510,(R Z2698 u124 124),Z4119⟩,⟨(R u70 Z661 70),Z1730,Z2855,(R u70 Z661 70)⟩,⟨Z1004,(R u121 Z2096 121),Z3256,Z1004⟩,⟨(R Z1318 u122 122),Z2382,Z4036,(R Z1318 u122 122)⟩⟩,⟨⟨(R u1 Z370 1),Z1533,Z2754,Z4147⟩,⟨(R u71 Z723 71),Z1828,Z2908,(R u71 Z723 71)⟩,⟨(R u70 Z1089 70),Z2170,Z3320,(R u70 Z1089 70)⟩,⟨Z1375,(R (R (R Z2562 u49 49) u58 58) u178 178),(R (R Z4055 u48 48) u112 112),Z1375⟩⟩,⟨⟨Z477,Z1585,Z2790,Z477⟩,⟨(R Z866 u2 2),Z1892,(R u61 (R u57 Z3106 57) 61),(R Z866 u2 2)⟩,⟨(R u71 Z1148 71),(R u60 Z2237 60),Z3517,(R u71 Z1148 71)⟩,⟨Z1409,Z2627,Z4075,Z1409⟩⟩,⟨⟨Z574,(R u97 (R u65 Z1673 65) 97),Z2834,Z574⟩,⟨Z942,(R u7 Z1978 7),Z3199,Z942⟩,⟨Z1200,Z2317,Z3823,Z1200⟩,⟨Z1466,Z2659,Z4096,Z1466⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1514,Z2730,Z4125⟩,⟨(R u70 Z670 70),Z1763,(R (R Z2881 u64 64) u184 184),(R u70 Z670 70)⟩,⟨Z1034,(R u121 (R u97 Z2107 97) 121),(R Z3260 u125 125),Z1034⟩,⟨Z1322,Z2420,Z4041,Z1322⟩⟩,⟨⟨Z428,Z1562,Z2765,Z4152⟩,⟨(R u71 Z730 71),Z1839,(R u121 Z2937 121),(R u71 Z730 71)⟩,⟨(R u70 Z1099 70),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3373,(R u70 Z1099 70)⟩,⟨(R u60 Z1382 60),Z2579,Z4059,(R u60 Z1382 60)⟩⟩,⟨⟨Z493,Z1617,Z2794,Z493⟩,⟨Z889,(R u6 Z1924 6),(R u61 (R u57 Z3116 57) 61),Z889⟩,⟨(R u71 Z1155 71),Z2264,Z3545,(R u71 Z1155 71)⟩,⟨Z1418,Z2644,(R (R Z4082 u48 48) u112 112),Z1418⟩⟩,⟨⟨Z579,(R u97 (R u65 Z1681 65) 97),Z2838,Z579⟩,⟨Z951,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125),Z951⟩,⟨(R Z1213 u72 72),(R Z2327 u125 125),Z3868,(R Z1213 u72 72)⟩,⟨(R Z1477 u125 125),Z2666,Z4103,(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1519,Z2742,Z4130⟩,⟨(R u70 Z679 70),(R u97 Z1774 97),Z2892,(R u70 Z679 70)⟩,⟨(R (R Z1056 u69 69) u81 81),(R (R (R Z2141 u41 41) u58 58) u170 170),Z3294,(R (R Z1056 u69 69) u81 81)⟩,⟨Z1354,Z2427,Z4046,Z1354⟩⟩,⟨⟨Z459,Z1570,Z2781,Z4158⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z1874 u5 5) u33 33),(R u121 Z2944 121),(R (R Z789 u72 72) u112 112)⟩,⟨Z1105,Z2219,Z3382,Z1105⟩,⟨(R u60 Z1388 60),(R Z2591 u122 122),Z4064,(R u60 Z1388 60)⟩⟩,⟨⟨Z519,Z1626,Z2802,Z519⟩,⟨(R (R Z896 u66 66) u81 81),(R u70 Z1947 70),(R u61 (R u57 Z3123 57) 61),(R (R Z896 u66 66) u81 81)⟩,⟨Z1178,Z2276,Z3645,Z1178⟩,⟨(R u61 Z1432 61),Z2648,Z4086,(R u61 Z1432 61)⟩⟩,⟨⟨Z610,Z1707,Z2843,Z610⟩,⟨Z987,Z2005,Z3242,Z987⟩,⟨(R u121 Z1255 121),Z2361,(R (R Z4024 u48 48) u112 112),(R u121 Z1255 121)⟩,⟨Z1481,Z2679,Z4108,Z1481⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1526,(R Z2750 u125 125),(R (R Z4142 u48 48) u112 112)⟩,⟨(R u7 Z704 7),Z1789,Z2903,(R u7 Z704 7)⟩,⟨(R u6 Z1076 6),Z2165,(R (R Z3316 u112 112) u124 124),(R u6 Z1076 6)⟩,⟨Z1370,(R u121 Z2525 121),Z4050,Z1370⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z1576,Z2785,Z4167⟩,⟨Z849,(R u97 Z1884 97),(R u121 Z3038 121),Z849⟩,⟨(R u71 Z1139 71),Z2223,Z3390,(R u71 Z1139 71)⟩,⟨(R u60 Z1394 60),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4070,(R u60 Z1394 60)⟩⟩,⟨⟨Z565,Z1637,Z2807,Z565⟩,⟨Z916,Z1952,(R u61 Z3166 61),Z916⟩,⟨Z1191,Z2306,Z3696,Z1191⟩,⟨Z1459,(R u60 Z2652 60),Z4091,Z1459⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R u97 Z1722 97),Z2849,(R (R Z628 u69 69) u73 73)⟩,⟨Z999,Z2049,Z3246,Z999⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z2372,Z4032,(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,⟨Z1493,Z2692,(R (R Z4115 u48 48) u112 112),Z1493⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1511,(R Z2699 u124 124),Z4121⟩,⟨(R u70 Z664 70),(R Z1745 u66 66),Z2857,(R u70 Z664 70)⟩,⟨(R Z1025 u5 5),(R u121 (R u97 Z2098 97) 121),Z3257,(R Z1025 u5 5)⟩,⟨(R Z1319 u122 122),Z2393,Z4037,(R Z1319 u122 122)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1534,Z2755,Z4148⟩,⟨(R u71 Z726 71),Z1833,Z2909,(R u71 Z726 71)⟩,⟨(R u70 Z1091 70),Z2188,Z3328,(R u70 Z1091 70)⟩,⟨Z1376,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4056,Z1376⟩⟩,⟨⟨Z484,(R (R Z1609 u64 64) u160 160),Z2791,Z484⟩,⟨(R Z868 u2 2),(R u97 Z1895 97),(R u61 (R u57 Z3110 57) 61),(R Z868 u2 2)⟩,⟨(R u71 Z1150 71),(R u60 Z2239 60),Z3521,(R u71 Z1150 71)⟩,⟨Z1412,Z2641,Z4078,Z1412⟩⟩,⟨⟨Z575,(R u97 (R u65 Z1675 65) 97),Z2835,Z575⟩,⟨(R (R Z945 u67 67) u81 81),(R u71 Z1993 71),Z3200,(R (R Z945 u67 67) u81 81)⟩,⟨Z1202,(R Z2323 u125 125),Z3854,Z1202⟩,⟨Z1468,Z2660,Z4097,Z1468⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1516,Z2733,Z4126⟩,⟨(R u70 Z674 70),(R (R Z1768 u3 3) u33 33),(R (R Z2885 u64 64) u184 184),(R u70 Z674 70)⟩,⟨Z1039,Z2117,(R Z3261 u125 125),Z1039⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2421,Z4042,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z431,Z1564,Z2766,Z4153⟩,⟨(R u71 Z732 71),Z1841,(R u121 Z2938 121),(R u71 Z732 71)⟩,⟨(R u70 Z1100 70),(R (R Z2195 u59 59) u171 171),Z3375,(R u70 Z1100 70)⟩,⟨(R u60 Z1384 60),Z2583,Z4061,(R u60 Z1384 60)⟩⟩,⟨⟨(R Z495 u3 3),Z1620,Z2796,(R Z495 u3 3)⟩,⟨(R (R Z892 u66 66) u81 81),(R u70 Z1940 70),(R u61 (R u57 Z3117 57) 61),(R (R Z892 u66 66) u81 81)⟩,⟨(R u71 Z1156 71),(R (R Z2270 u112 112) u124 124),Z3613,(R u71 Z1156 71)⟩,⟨(R Z1423 u124 124),Z2645,Z4083,(R Z1423 u124 124)⟩⟩,⟨⟨Z580,(R u97 (R u65 Z1682 65) 97),Z2839,Z580⟩,⟨(R Z975 u148 148),(R u71 Z2002 71),(R Z3208 u125 125),(R Z975 u148 148)⟩,⟨(R Z1214 u72 72),(R Z2328 u125 125),Z4017,(R Z1214 u72 72)⟩,⟨(R Z1478 u125 125),Z2674,(R (R Z4105 u48 48) u112 112),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1522,Z2745,(R (R Z4132 u48 48) u112 112)⟩,⟨Z686,Z1778,Z2896,Z686⟩,⟨Z1057,Z2154,Z3299,Z1057⟩,⟨Z1355,(R u121 Z2516 121),Z4047,Z1355⟩⟩,⟨⟨Z460,Z1572,Z2782,Z4160⟩,⟨(R u1 Z795 1),Z1880,(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z795 1)⟩,⟨Z1110,Z2220,Z3384,Z1110⟩,⟨(R u60 Z1390 60),(R Z2592 u122 122),Z4066,(R u60 Z1390 60)⟩⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z1631,Z2803,(R (R Z521 u67 67) u73 73)⟩,⟨Z898,(R u70 Z1949 70),(R u61 (R u57 Z3124 57) 61),Z898⟩,⟨Z1181,(R (R Z2298 u41 41) u173 173),Z3661,Z1181⟩,⟨(R (R Z1449 u25 25) u157 157),(R u60 Z2649 60),Z4088,(R (R Z1449 u25 25) u157 157)⟩⟩,⟨⟨Z616,Z1710,Z2845,Z616⟩,⟨Z992,Z2011,Z3243,Z992⟩,⟨(R (R Z1263 u73 73) u81 81),Z2362,Z4025,(R (R Z1263 u73 73) u81 81)⟩,⟨Z1482,Z2680,Z4109,Z1482⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1528,(R Z2751 u125 125),(R (R Z4143 u48 48) u112 112)⟩,⟨(R u71 Z714 71),(R Z1797 u67 67),Z2904,(R u71 Z714 71)⟩,⟨(R u6 Z1077 6),(R Z2166 u122 122),Z3317,(R u6 Z1077 6)⟩,⟨Z1371,(R u121 (R u97 Z2528 97) 121),Z4051,Z1371⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z1578,Z2786,(R (R Z469 u66 66) u73 73)⟩,⟨Z854,Z1886,(R u121 Z3039 121),Z854⟩,⟨(R u71 Z1142 71),Z2225,Z3427,(R u71 Z1142 71)⟩,⟨Z1402,Z2621,Z4071,Z1402⟩⟩,⟨⟨Z566,Z1638,Z2813,Z566⟩,⟨Z929,Z1958,(R u61 Z3167 61),Z929⟩,⟨Z1193,Z2309,Z3756,Z1193⟩,⟨Z1460,(R u60 Z2655 60),Z4092,Z1460⟩⟩,⟨⟨Z633,(R u97 Z1724 97),Z2850,Z633⟩,⟨Z1001,(R (R Z2059 u72 72) u112 112),Z3247,Z1001⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z2374,Z4033,(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,⟨Z1494,(R Z2694 u124 124),Z4116,Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1512,Z2700,Z4122⟩,⟨(R u70 Z667 70),Z1746,Z2859,(R u70 Z667 70)⟩,⟨(R Z1027 u5 5),(R u121 Z2102 121),(R Z3258 u125 125),(R Z1027 u5 5)⟩,⟨(R Z1320 u122 122),(R Z2406 u48 48),Z4038,(R Z1320 u122 122)⟩⟩,⟨⟨Z421,Z1535,Z2758,Z4149⟩,⟨(R u71 Z727 71),Z1835,Z2910,(R u71 Z727 71)⟩,⟨(R u70 Z1093 70),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3351,(R u70 Z1093 70)⟩,⟨(R u60 Z1379 60),(R (R (R Z2565 u49 49) u58 58) u178 178),Z4057,(R u60 Z1379 60)⟩⟩,⟨⟨Z487,(R (R Z1610 u64 64) u160 160),Z2792,Z487⟩,⟨Z882,Z1905,(R u61 (R u57 Z3111 57) 61),Z882⟩,⟨(R u71 Z1152 71),Z2253,Z3524,(R u71 Z1152 71)⟩,⟨Z1413,Z2642,Z4079,Z1413⟩⟩,⟨⟨Z576,(R u97 (R u65 Z1676 65) 97),Z2836,Z576⟩,⟨(R (R Z948 u67 67) u81 81),(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125),(R (R Z948 u67 67) u81 81)⟩,⟨Z1204,(R Z2325 u125 125),Z3866,Z1204⟩,⟨Z1471,(R u60 Z2662 60),Z4098,Z1471⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1517,Z2736,Z4127⟩,⟨(R u70 Z676 70),(R (R Z1769 u3 3) u33 33),Z2886,(R u70 Z676 70)⟩,⟨Z1045,(R (R (R Z2138 u41 41) u58 58) u170 170),(R Z3263 u125 125),Z1045⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z2422,Z4043,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z437,Z1567,Z2776,Z4154⟩,⟨Z777,Z1842,(R u121 Z2942 121),Z777⟩,⟨(R u70 Z1102 70),Z2217,Z3378,(R u70 Z1102 70)⟩,⟨(R u60 Z1385 60),(R Z2588 u122 122),Z4062,(R u60 Z1385 60)⟩⟩,⟨⟨Z506,Z1622,Z2797,Z506⟩,⟨(R (R Z894 u66 66) u81 81),(R u70 Z1941 70),(R u61 (R u57 Z3118 57) 61),(R (R Z894 u66 66) u81 81)⟩,⟨Z1158,(R (R Z2274 u112 112) u124 124),Z3632,Z1158⟩,⟨(R Z1426 u124 124),Z2646,Z4084,(R Z1426 u124 124)⟩⟩,⟨⟨(R Z601 u5 5),(R u97 Z1687 97),Z2840,(R Z601 u5 5)⟩,⟨Z981,(R u71 Z2003 71),(R (R Z3209 u122 122) u125 125),Z981⟩,⟨(R u121 Z1246 121),Z2329,Z4019,(R u121 Z1246 121)⟩,⟨(R Z1479 u125 125),Z2676,Z4106,(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1523,(R Z2747 u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u7 Z691 7),(R u97 Z1784 97),Z2898,(R u7 Z691 7)⟩,⟨(R u6 Z1069 6),Z2161,Z3305,(R u6 Z1069 6)⟩,⟨Z1359,(R u121 Z2519 121),Z4048,Z1359⟩⟩,⟨⟨Z463,Z1573,Z2783,Z4161⟩,⟨(R u1 Z798 1),Z1881,(R u121 Z3036 121),(R u1 Z798 1)⟩,⟨(R u7 Z1129 7),Z2221,Z3385,(R u7 Z1129 7)⟩,⟨(R u60 Z1391 60),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4067,(R u60 Z1391 60)⟩⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z1634,Z2805,(R (R Z526 u67 67) u73 73)⟩,⟨Z907,(R u70 Z1950 70),(R u61 Z3129 61),Z907⟩,⟨(R Z1186 u8 8),Z2303,Z3689,(R Z1186 u8 8)⟩,⟨Z1456,Z2650,Z4089,Z1456⟩⟩,⟨⟨Z622,(R (R Z1716 u2 2) u33 33),Z2846,Z622⟩,⟨Z993,(R (R Z2033 u8 8) u48 48),Z3244,Z993⟩,⟨Z1269,Z2363,Z4026,Z1269⟩,⟨Z1484,Z2685,Z4111,Z1484⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1529,(R Z2752 u125 125),(R (R Z4145 u48 48) u112 112)⟩,⟨(R u71 Z717 71),Z1799,Z2906,(R u71 Z717 71)⟩,⟨(R Z1079 u150 150),(R Z2167 u122 122),Z3318,(R Z1079 u150 150)⟩,⟨Z1373,(R u121 (R u97 Z2531 97) 121),Z4052,Z1373⟩⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z1579,Z2787,(R (R Z472 u66 66) u73 73)⟩,⟨Z860,(R u97 Z1889 97),(R u121 Z3040 121),Z860⟩,⟨(R u71 Z1144 71),(R u60 Z2226 60),Z3441,(R u71 Z1144 71)⟩,⟨Z1403,Z2625,Z4072,Z1403⟩⟩,⟨⟨Z568,Z1639,Z2818,Z568⟩,⟨Z931,(R u7 Z1965 7),(R (R (R Z3184 u58 58) u64 64) u190 190),Z931⟩,⟨Z1196,Z2311,Z3757,Z1196⟩,⟨Z1462,Z2657,(R (R Z4094 u48 48) u112 112),Z1462⟩⟩,⟨⟨(R u6 Z644 6),(R u97 Z1725 97),Z2853,(R u6 Z644 6)⟩,⟨Z1002,(R (R Z2062 u72 72) u112 112),Z3254,Z1002⟩,⟨Z1298,(R Z2377 u112 112),Z4034,Z1298⟩,⟨Z1508,(R Z2695 u124 124),Z4117,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z1513,(R (R Z2723 u49 49) u181 181),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u70 Z668 70),Z1754,(R (R Z2880 u64 64) u184 184),(R u70 Z668 70)⟩,⟨Z1032,(R u121 (R u97 Z2104 97) 121),(R Z3259 u125 125),Z1032⟩,⟨(R Z1321 u122 122),Z2419,(R (R Z4040 u48 48) u112 112),(R Z1321 u122 122)⟩⟩,⟨⟨Z424,Z1561,Z2764,Z4151⟩,⟨(R u71 Z729 71),Z1837,(R u121 Z2936 121),(R u71 Z729 71)⟩,⟨(R u70 Z1097 70),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3372,(R u70 Z1097 70)⟩,⟨Z1380,Z2570,Z4058,Z1380⟩⟩,⟨⟨Z490,(R (R Z1613 u64 64) u160 160),Z2793,Z490⟩,⟨Z884,(R u6 Z1909 6),(R u61 (R u57 Z3112 57) 61),Z884⟩,⟨(R u71 Z1153 71),Z2258,Z3525,(R u71 Z1153 71)⟩,⟨Z1415,Z2643,Z4080,Z1415⟩⟩,⟨⟨Z577,(R u97 (R u65 Z1679 65) 97),Z2837,Z577⟩,⟨(R (R Z950 u67 67) u81 81),(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125),(R (R Z950 u67 67) u81 81)⟩,⟨Z1207,(R Z2326 u125 125),Z3867,Z1207⟩,⟨(R Z1476 u125 125),Z2663,Z4100,(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1518,Z2739,Z4128⟩,⟨(R u70 Z677 70),(R u97 Z1773 97),Z2890,(R u70 Z677 70)⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R (R Z2140 u41 41) u58 58) u170 170),Z3292,(R (R Z1051 u69 69) u81 81)⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z2424,Z4044,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z440,Z1569,Z2780,Z4156⟩,⟨(R (R Z787 u72 72) u112 112),Z1852,(R u121 Z2943 121),(R (R Z787 u72 72) u112 112)⟩,⟨(R u70 Z1103 70),Z2218,Z3380,(R u70 Z1103 70)⟩,⟨Z1386,(R Z2589 u122 122),Z4063,Z1386⟩⟩,⟨⟨Z507,Z1623,Z2801,Z507⟩,⟨(R (R Z895 u66 66) u81 81),(R u70 Z1944 70),(R u61 (R u57 Z3122 57) 61),(R (R Z895 u66 66) u81 81)⟩,⟨Z1163,(R (R Z2275 u112 112) u124 124),Z3642,Z1163⟩,⟨Z1428,Z2647,Z4085,Z1428⟩⟩,⟨⟨Z609,Z1693,Z2841,Z609⟩,⟨Z986,(R u71 Z2004 71),Z3211,Z986⟩,⟨(R u121 Z1249 121),Z2360,Z4022,(R u121 Z1249 121)⟩,⟨(R Z1480 u125 125),Z2677,Z4107,(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1525,(R Z2748 u125 125),(R (R Z4141 u48 48) u112 112)⟩,⟨(R u7 Z703 7),(R u97 Z1786 97),Z2902,(R u7 Z703 7)⟩,⟨(R u6 Z1074 6),(R Z2164 u122 122),(R (R Z3315 u112 112) u124 124),(R u6 Z1074 6)⟩,⟨Z1369,(R u121 (R u97 Z2522 97) 121),Z4049,Z1369⟩⟩,⟨⟨Z466,Z1575,Z2784,Z4163⟩,⟨Z845,(R u97 Z1883 97),(R u121 Z3037 121),Z845⟩,⟨(R u7 Z1130 7),Z2222,Z3386,(R u7 Z1130 7)⟩,⟨(R u60 Z1393 60),(R (R (R Z2616 u49 49) u59 59) u179 179),(R (R Z4069 u48 48) u112 112),(R u60 Z1393 60)⟩⟩,⟨⟨Z557,Z1635,Z2806,Z557⟩,⟨Z913,(R u70 Z1951 70),Z3158,Z913⟩,⟨Z1190,Z2304,Z3690,Z1190⟩,⟨Z1457,Z2651,Z4090,Z1457⟩⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R u97 Z1721 97),Z2847,(R (R Z627 u69 69) u73 73)⟩,⟨Z998,Z2043,Z3245,Z998⟩,⟨Z1286,Z2365,Z4027,Z1286⟩,⟨Z1492,Z2686,Z4113,Z1492⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1530,Z2753,(R (R Z4146 u48 48) u112 112)⟩,⟨(R u71 Z721 71),(R Z1823 u164 164),Z2907,(R u71 Z721 71)⟩,⟨(R u70 Z1086 70),(R Z2168 u122 122),Z3319,(R u70 Z1086 70)⟩,⟨Z1374,Z2541,Z4053,Z1374⟩⟩,⟨⟨Z474,Z1581,Z2788,Z474⟩,⟨Z863,(R u97 Z1890 97),(R u121 Z3041 121),Z863⟩,⟨(R u71 Z1146 71),(R u60 Z2231 60),Z3491,(R u71 Z1146 71)⟩,⟨Z1406,Z2626,Z4073,Z1406⟩⟩,⟨⟨Z569,(R u97 (R u65 Z1670 65) 97),Z2833,Z569⟩,⟨Z933,(R u7 Z1977 7),Z3198,Z933⟩,⟨Z1198,Z2315,Z3817,Z1198⟩,⟨Z1465,(R u60 Z2658 60),Z4095,Z1465⟩⟩,⟨⟨(R u6 Z651 6),(R u97 Z1727 97),Z2854,(R u6 Z651 6)⟩,⟨Z1003,(R (R Z2063 u72 72) u112 112),Z3255,Z1003⟩,⟨(R Z1317 u122 122),(R Z2381 u112 112),Z4035,(R Z1317 u122 122)⟩,⟨Z1509,(R Z2697 u124 124),Z4118,Z1509⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1443759 ok1443759)

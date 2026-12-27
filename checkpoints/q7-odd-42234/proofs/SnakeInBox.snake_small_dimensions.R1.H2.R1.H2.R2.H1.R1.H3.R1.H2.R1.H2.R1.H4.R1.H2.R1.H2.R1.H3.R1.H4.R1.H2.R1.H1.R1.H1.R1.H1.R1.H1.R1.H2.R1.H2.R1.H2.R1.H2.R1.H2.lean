import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2454559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 15436226662) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 8523603999)) (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 3959808043) (lf 136354743648356) (lf 3959808043) (lf 3959808043)) (lf 12027736546106338197510) (lf 108202919607636519910162470)) (node (node (lf 47830836387863) (lf 3457381) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 6375989323) (lf 16980484301)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 1540282755446259734) (lf 16980599003))) (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 138548666662936) (lf 56628003266595) (lf 56628003266595)) (lf 4228325409) (lf 1004422578034032798)) (node (node (lf 1450129) (lf 3391811) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 14027382921) (lf 57731273498665)) (node (node (lf 84626873552489231146975240) (lf 3457387) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339638579221) (lf 1712209) (lf 17114718415)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 14564384921) (lf 2089087))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 811043)) (node (node (lf 14161207443) (lf 3342667) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 5302214723) (lf 1908965)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 102157552558725185994768402) (lf 17248886961)) (node (node (lf 88521290514576) (lf 14228185172) (lf 88521290514576) (lf 88521290514576)) (lf 1548349) (lf 122610245066907) (lf 1148555359906676926))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 13758931139) (lf 13134568226422339960868)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 7315529805) (lf 1630363545496207402)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 104465551376534) (lf 1531270608053633044) (lf 1728691)) (node (node (lf 15235063971) (lf 10201735192) (lf 15235063971) (lf 15235063971)) (lf 95509714816837451367415836) (lf 1024085) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 69825364451407)) (node (node (lf 1695879) (lf 3178813) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 15503843527) (lf 128108608643239)) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (lf 11289668610479358230546) (lf 7449862223) (lf 1135037413527748780)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 122610110881943) (lf 16846119099))) (node (node (node (lf 172037) (lf 3490073) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 778321)) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307651620) (lf 15638077637) (lf 1621361843598295080)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782372) (lf 1712333) (lf 1144045712428351662)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 136903762026649) (lf 210015244501054))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786647049) (lf 139650057355316) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 15504007363)) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 120410416455883) (lf 15638241449)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 14295916691) (lf 1153052362329948336)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 1126021967331868826) (lf 17249050873))) (node (node (node (lf 1417373) (lf 3162419) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 119861129461846) (lf 97318121808009) (lf 97318121808009)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 14027432139) (lf 1941613)) (node (node (lf 981886983818403986) (lf 1105925) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 118761551708356) (lf 206716307046456)) (node (node (lf 15235113123) (lf 12080783412) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 8389304397) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325179) (lf 122610245099727)) (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266125508770) (lf 139654889193596) (lf 102266125508770) (lf 102266125508770)) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 10671546515) (lf 3539303) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 14966989007) (lf 7449927727)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 999917878962176150) (lf 208915598770236))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 6913040483)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 1044953874766020804) (lf 128108608659625)) (node (node (lf 119309428007063) (lf 3424627) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 5704933443) (lf 17248936169)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 6376087627) (lf 141304358887647))) (node (node (node (lf 237585) (lf 3457321) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 125356808634426) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161633475) (lf 57731139264549)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 119860593524939) (lf 16712016041)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 12416508055) (lf 14698569923) (lf 811059)) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 745557) (lf 3195139))) (node (node (node (lf 253969) (lf 3309875) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288703017) (lf 15906480325) (lf 8389501005)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 117112082825364) (lf 141303956054201)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 6376087639) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 119856968712216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 140202699612319)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (lf 4094009387) (lf 14564253893) (lf 1071984270166769830)) (node (node (lf 7895918115861830975622) (lf 3342697) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 14966972615) (lf 69826438291503)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 33539064422427) (lf 14564384981) (lf 1153060609606910140))) (node (node (node (lf 73735) (lf 3457315) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (lf 6644342851) (lf 843875)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 1044953874766020744) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 5839151171) (lf 17248919785)) (node (node (lf 270367) (lf 12080701492) (lf 270367) (lf 270367)) (lf 9224227824150620029082) (lf 6107521051) (lf 140203773386943))) (node (node (node (lf 630813) (lf 3244331) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 139650460008506) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 13134568226422340206660)) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 5167996997) (lf 7315677227)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 104465954128038) (lf 5704933445) (lf 2056403)) (node (node (lf 87650737709102135901454371) (lf 16912539772) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107757) (lf 8389353557) (lf 3260675))) (node (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 25841543503907) (lf 136354072559706) (lf 25841543503907) (lf 25841543503907)) (lf 56630151012419) (lf 61029942616135)) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879686313) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 237589) (lf 10201636888) (lf 237589) (lf 237589)) (lf 12416622761) (lf 52232641372183) (lf 140754200232120)) (node (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022027194524) (lf 6376054863) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 16643981329) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 52232909938767)) (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 3959775267) (lf 138553766936676) (lf 3959775267) (lf 3959775267)) (lf 14430036163) (lf 13208337187768711561254)) (node (node (lf 10256524826167014998022) (lf 3506533) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 7449731147) (lf 16980484269)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 12617996332616565440534) (lf 16980598971))) (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846892702916925472774) (lf 139648178307096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4094042145) (lf 1144036915530088606)) (node (node (lf 1712273) (lf 3490115) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 15638143175) (lf 66527500754985)) (node (node (lf 10330428900450345598996) (lf 3539307) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834789) (lf 1513254010252525584) (lf 17114718383)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 136903762043033) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 15504023779)) (node (node (lf 12013756563) (lf 3408207) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 6107553867) (lf 15638241449)) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 14430150867) (lf 1153052362330144976)) (node (node (lf 88521290481808) (lf 14362001415) (lf 88521290481808) (lf 88521290481808)) (lf 4094124085) (lf 122610245001371) (lf 141304359002361))) (node (node (node (lf 1679505) (lf 3244337) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 136353669906516) (lf 101716705222823) (lf 101716705222823)) (lf 14295802051) (lf 128108474425541)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 630853) (lf 1630363545496010794)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 119311307530389) (lf 137454121795762)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 696349) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 69825364451359)) (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 15503909063) (lf 131407143526599)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 1482931) (lf 100949364644900102929465414) (lf 1957999)) (node (node (lf 2214846491) (lf 14362001413) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 122609976631447) (lf 1144052860663316666))) (node (node (node (lf 303109) (lf 3522841) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 117659019165736) (lf 11342766243) (lf 11342766243)) (lf 1441185969645944864) (lf 778273)) (node (node (lf 5570207763) (lf 3260741) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 15638143173) (lf 15638257893)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 1728595) (lf 16040960233)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 16711884953) (lf 1720444884026638398))) (node (node (node (lf 9740061023700435124228) (lf 3375401) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 116560715481146) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 15504007331)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 120410282221763) (lf 2040041)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 12819308723) (lf 14698602707) (lf 1153052362061512880)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 1126021967331803290) (lf 141304291885304))) (node (node (node (lf 1679517) (lf 3195187) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 125358687682646) (lf 101716705222793) (lf 101716705222793)) (lf 14295867589) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3178845) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 13758980293) (lf 8389501029)) (node (node (lf 981886983952621714) (lf 1089543) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 972894631594852500) (lf 25233924152)) (node (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 8389304349) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866543) (lf 140202699612375)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 127008023109831) (lf 1071984270166999238)) (node (node (lf 118208171532435) (lf 3178857) (lf 118208171532435) (lf 118208171532435)) (lf 1532083) (lf 13893198023) (lf 8523735119)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 972895731106496662) (lf 141304224768189))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 136350717116456) (lf 15503532199) (lf 15503532199)) (lf 4765294659) (lf 827491)) (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (lf 11879686309) (lf 972891882010476680) (lf 16712016103)) (node (node (lf 101715094446217) (lf 3473779) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447603) (lf 5704933395) (lf 16040927441)) (node (node (lf 2214846493) (lf 11274616839) (lf 2214846493) (lf 2214846493)) (lf 105015911211163) (lf 6376087579) (lf 141304358887615))) (node (node (node (lf 368657) (lf 3522857) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 126456320278586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235375299) (lf 59930430971941)) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 119860459299010) (lf 7449976931)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 12819259559) (lf 14698569875) (lf 679987)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 4094074925) (lf 745549) (lf 3219847))) (node (node (node (lf 385041) (lf 3375413) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 139652339056726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 1062963875027697860) (lf 8389500973)) (node (node (lf 237595) (lf 1089553) (lf 237595) (lf 237595)) (lf 8120639529) (lf 118761551593620) (lf 136904835801273)) (node (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913260) (lf 6376087631) (lf 3326217)))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 140202699579599)) (node (node (lf 663569) (lf 3506497) (lf 663569) (lf 663569)) (lf 7315234859) (lf 15637995717) (lf 1071983720075411622)) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 16040714439) (lf 17114718439)) (node (node (lf 6375858207) (lf 16643981317) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 136903762043093) (lf 140754468946108))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (lf 5033746499) (lf 6913024067)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 1044953874766004360) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 5839151123) (lf 17248919761)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 9224227824150619963546) (lf 52232909905947) (lf 1153061709118554334))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 117661971955796) (lf 97318121824421) (lf 97318121824421)) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 630859) (lf 7315480619)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 104465954128022) (lf 5704933397) (lf 2056371)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 8389353549) (lf 3285391))) (node (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 138553095848026) (lf 32438747504683) (lf 32438747504683)) (lf 56630687883331) (lf 61029808365639)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 6376005711) (lf 16980484325)) (node (node (lf 499741) (lf 11274616837) (lf 499741) (lf 499741)) (lf 12416622745) (lf 1540282755446358086) (lf 136904768684216)) (node (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 8523604055) (lf 3260685))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 16644186232) (lf 125905424130211) (lf 125905424130211)) (lf 8523341855) (lf 69825364451415)) (node (node (lf 1302663) (lf 3473723) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503777987) (lf 13208364209366475784230)) (node (node (lf 10256777031044682629126) (lf 3539301) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3959840803) (lf 6375989319) (lf 139104127590605)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 119311441748119) (lf 17114816731))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 98967321215016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 11806195463340117327904) (lf 1144036915530023070)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 14564253833) (lf 66527500738601)) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834773) (lf 14027448525) (lf 140203773452495)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 16711885013) (lf 210015244632158))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 15369789635)) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 6107521091) (lf 16712016101)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 14698586323) (lf 1153052362330144944)) (node (node (lf 88521156264080) (lf 14362402902) (lf 88521156264080) (lf 88521156264080)) (lf 4094124077) (lf 1126021967331868874) (lf 17249067261))) (node (node (node (lf 1286277) (lf 3260721) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 15369543875) (lf 130307497681093)) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 7315497029) (lf 1630362445313294378)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 117112149942421) (lf 2039929)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 1024077) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3490067) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 69825364418639)) (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 138555109113976) (lf 95669055742114) (lf 95669055742114)) (lf 118211393151171) (lf 131407143526567)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 14027448523) (lf 8523735143)) (node (node (lf 2214846487) (lf 14362386518) (lf 2214846487) (lf 2214846487)) (lf 1116994424494424216) (lf 122609976533143) (lf 2072701))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969377509408) (lf 193520355377184)) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 14564237449) (lf 136904835916005)) (node (node (lf 119307817394327) (lf 3359091) (lf 119307817394327) (lf 119307817394327)) (lf 11363446580124630417428) (lf 5839167571) (lf 17248936173)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 1117012018962530456) (lf 1720444884026638398))) (node (node (node (lf 11342651529) (lf 3408169) (lf 11342651529) (lf 11342651529)) (node (lf 57727112224777) (lf 117660227125306) (lf 57727112224777) (lf 57727112224777)) (lf 14161600707) (lf 1035953273856082082)) (node (node (lf 46730922074131) (lf 3162451) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 120410416439491) (lf 16712016041)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819308711) (lf 14430134467) (lf 1153051262549885104)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 1126020317460381850) (lf 3162371))) (node (node (node (lf 1679533) (lf 3227955) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369609413) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 15906480331) (lf 7315693645)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 118761551708308) (lf 206716307046456)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 12839492371139302883356) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866527) (lf 122610245099679)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (lf 3288703019) (lf 8486466157489704943750) (lf 1071984270166999206)) (node (node (lf 14429642899) (lf 3211625) (lf 14429642899) (lf 14429642899)) (lf 1466531) (lf 14966972619) (lf 8523735087)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 999917878962077846) (lf 141304224653501))) (node (node (node (lf 1613957) (lf 3359011) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 138549740404776) (lf 11745419427) (lf 11745419427)) (lf 5033730115) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685025453) (lf 1044949476048404616) (lf 1908967)) (node (node (lf 119307280490633) (lf 3506547) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 50033618214979) (lf 17248936145)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 7010609527555859234970) (lf 6107586635) (lf 141304358756543))) (node (node (node (lf 630801) (lf 3162411) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 136351925076026) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8338874188302428700867) (lf 57731139018789)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 119860593516738) (lf 7449976907)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 12819259543) (lf 8043744303020015894674) (lf 203416228479026)) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (lf 4094074909) (lf 1024091) (lf 3227907))) (node (node (node (lf 647185) (lf 3391797) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702701) (lf 1695823) (lf 68726792429645)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 1761367) (lf 140754200363224)) (node (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913244) (lf 8523604059) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 4228358193) (lf 140202699579551)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 13356277897) (lf 1908841)) (node (node (lf 18143619768329) (lf 3391851) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 16040845519) (lf 16040911055)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 119311441764505) (lf 139105000063164))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 117659824472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570617411) (lf 6913024035)) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 1663051) (lf 15638257833)) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 6107586627) (lf 17248919729)) (node (node (lf 270365) (lf 12483354682) (lf 270365) (lf 270365)) (lf 9224218816401005428890) (lf 50033349713947) (lf 1153061709118554302))) (node (node (node (lf 9887797121271134814212) (lf 3457325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 119860995244116) (lf 101716168335525) (lf 101716168335525)) (lf 11953868503918561476612) (lf 13134550210374361710628)) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040468655) (lf 7315497035) (lf 7449894955)) (node (node (lf 120407194820755) (lf 3408255) (lf 120407194820755) (lf 120407194820755)) (lf 101167016493206) (lf 46734814781461) (lf 1859795)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 8389353501) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3959791659) (lf 139652607492186) (lf 3959791659) (lf 3959791659)) (lf 56630687948871) (lf 13208364209916567371846)) (node (node (lf 17044108140563) (lf 3391845) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 7449747535) (lf 15906676941)) (node (node (lf 10537361557) (lf 11275378728) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 1540282755446358038) (lf 1153058409375531192)) (node (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 6376054815) (lf 3293453))))) (node (node (node (node (node (lf 548871) (lf 3260687) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 52232909938719)) (node (node (lf 1433735) (lf 3522875) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 14430101703) (lf 128108608643271)) (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (lf 3959840787) (lf 7449731143) (lf 139104127590573)) (node (node (lf 846764701413228692) (lf 14227767301) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614280873) (lf 122610110881991) (lf 17114816699))) (node (node (node (lf 73733) (lf 3473689) (lf 73733) (lf 73733)) (node (lf 10847144907794593103878) (lf 102265856147496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1441185969646010416) (lf 1144036915261587614)) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 14564335813) (lf 1621361843598311464)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 29140480991253) (lf 1712335) (lf 140203773452463)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 14564368537) (lf 210015244632126))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 138550545711156) (lf 57727649128487) (lf 57727649128487)) (lf 14161584323) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 14295916739) (lf 1071986469257216176)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 999919527894007962) (lf 17249067257))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 139652204838996) (lf 101716705222821) (lf 101716705222821)) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 893005) (lf 1630363544824922154)) (node (node (lf 981886983952629915) (lf 57349) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 119311307415701) (lf 25233924200)) (node (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 1024029) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 69825364418591)) (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (node (lf 102266259734699) (lf 139654620758136) (lf 102266259734699) (lf 102266259734699)) (lf 127007486173379) (lf 127008828350631)) (node (node (lf 14429659287) (lf 3506535) (lf 14429659287) (lf 14429659287)) (lf 12148170915) (lf 14027448519) (lf 7449927759)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 999917878962176198) (lf 8389500989))) (node (node (node (lf 1122437) (lf 3195163) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 125355600674856) (lf 11745435815) (lf 11745435815)) (lf 1441184869865881632) (lf 1859683)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 15637979273) (lf 15638257893)) (node (node (lf 101715094462601) (lf 3391859) (lf 101715094462601) (lf 101715094462601)) (lf 11363464594523139899412) (lf 6107603027) (lf 16040960209)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 1794139) (lf 141304358985919))) (node (node (node (lf 6198790635083801870468) (lf 3424553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 119859250413626) (lf 57727649128457) (lf 57727649128457)) (lf 15235342531) (lf 1876069)) (node (node (lf 46732801122323) (lf 3227987) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 113263389532354) (lf 1908905)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819308695) (lf 14430134419) (lf 811091)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 9224371956382669815962) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3277107) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369674949) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 14027432133) (lf 7315693613)) (node (node (lf 2214830107) (lf 139269) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 972894631594852500) (lf 206716307046456)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 117657945423896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 140202699612367)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (lf 3020251173) (lf 14027382981) (lf 1044962122311188646)) (node (node (lf 14429708439) (lf 3309929) (lf 14429708439) (lf 14429708439)) (lf 1466515) (lf 16040714443) (lf 69826438291535)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 999917328870719638) (lf 140754468946156))) (node (node (node (lf 1105927) (lf 3391779) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 139649252048936) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 6778806307)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 1044953874094915720) (lf 15638257833)) (node (node (lf 119309428007061) (lf 3539315) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447589) (lf 6107619411) (lf 16040730801)) (node (node (lf 2214846489) (lf 12080021511) (lf 2214846489) (lf 2214846489)) (lf 9224227824150620029098) (lf 6107586587) (lf 140204578693311))) (node (node (node (lf 368669) (lf 3195179) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 138550948364346) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 1679437) (lf 7449976875)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 12819161239) (lf 1744981) (lf 2056419)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 8389107765) (lf 745501) (lf 3252619))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 5436465227) (lf 68726792429613)) (node (node (lf 270365) (lf 10200743941) (lf 270365) (lf 270365)) (lf 66524279021593) (lf 52232641470535) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429847708) (lf 6376087583) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 4228358177) (lf 1144036915530088654)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 14564335815) (lf 66527500755045)) (node (node (lf 31338296188951) (lf 3441003) (lf 31338296188951) (lf 31338296188951)) (lf 31339638579237) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 16711885015) (lf 140754468831420))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 811075)) (node (node (lf 10403111059) (lf 3293515) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 6107537483) (lf 16712016101)) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 6936804533563976614036) (lf 6107586579) (lf 17248886993)) (node (node (lf 270361) (lf 14227767303) (lf 270361) (lf 270361)) (lf 9224227823600260169882) (lf 12765570287405265141786) (lf 1153061709118423230))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 11953940561512599404548) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 663629) (lf 1630363545496207434)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 104465954029718) (lf 5704818709) (lf 1859763)) (node (node (lf 12013838499) (lf 10200743953) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 696397) (lf 3350935))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 3154468899) (lf 126459138850916) (lf 3154468899) (lf 3154468899)) (lf 12027664488512300269574) (lf 13208364209916567371814)) (node (node (lf 47830433718291) (lf 3424613) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 5302214727) (lf 15906676909)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 8523604047) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2454559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9425abc3ef07da2d5a405c6a310150006000899b06ea00a4013876b128a1f9c4148c0889f713ec5df4b578e0201ba59ec82b0ede1fa44a3484b8916165a405cb0b132d1f7e03e87df10151f5e3868996800303ec00087d710962d5a4b3c3cf0741212e4b3884b17020fec5f3899f0f86268c5ee89590fd623445c38b9a9097212c4b3c36712fd212e59e837112f51f5e07d80010fae06fc01480270252209c3f2885117be25fc5e8884b07820f0c4cf89830f061e6a425c3d717a11f5e3eb8771037e009c0148129104a1f8c44c88210fd625644258b8106b625fc1898bd10786260a425c3fb08522f744d187c30822267c1e489828faf06fc01380290252209c3f28851104a1f8c44c87d712fe2f441eb8be48faf00ac0138b8115de0c2c1be83fb04361dec214869d078209541a0826112f500064c580fb0002167c4b88969004a0d9c1b8897f12f62e04577822f04562a842c985910a3206bc04840019316167c000468f865a1d4c2b04001975a262c2cf898b01f600044d187c3133e1a3c57285e1130d1a3e30985d5131d0006605819907f6262c07d896912de009400089670802100c4c1810506262e041ad881d06c225fc1c087d7043625ec402884b00fa1fac5fb89591802265c11c8aa1037e164c5e8868f07ae1d8c3c1899e9817262c2cf8c0b0f8e268a605c98b01f6302c6068986981f0df43bd4c0d8052009c0df812910421fac4ac85d1131e152c5b485909817262c07d8ae50bde00a401387a912b21fac4108c09837e04a2603cbdb164530160b083be98071bf403748538fd2214a600c7170f49213e4a0884e97ff2cbc47d4bf78bde18245fb8590909700ac0148027109621cc128841d06612ff61c08bfb8da21dea5fccbc306612fde2a5898e964700b40158b2297eb1bec5f9c46f0cd92fc637d879897731c045dc4bef954e21da5f6c6310cf92fae318868296af0d8c1b88b5712f52fa631c867e97cf17845cd4be58f92267a5f1c8030e2a01f25f0c2330d292f7e577837d04362e243bb4ba1862610445d04bdd8bf61ea25edcbbb10992f6630d87250f752f5e245869297ab08cc5a34bd3965e23c25e8c02b0052009c0948331179f2ef44114bcd85ca02425e5c59f17892f263f188f4978f1acc3ba4bc586fa1de25e1cbbd112d2f062ff862d177f13f43d24b898056009c34e86d117112ef64a888749777254447e4bb98e0601ba5dbc76b176b04a45d9c945176323e44144baf96021e9a5d6c6cb0ee92eae3868684975311ac2b44ba78fc624fa416c94910592e9649f894111312e8e245859297431e1c1dc4b9f8e261e9a5cec07d029e200c417c94b105d2e6e2d28986971b2e344394b998bf62e4a5cbc5fb172b1c343d24b938ed62e4659887a8971f15ec28387a4971b1fac4ac87a897170f9c1dc4b8984aa25ea5c3c02d00522e0a5c2c6391286243433f4b838a5a15825c0c30b06fa0d6a5bfc7e510a12df63aa887312b624b25bdc6c50ee91c1e383806e96f31fac4ac87a496ab1b445aa4b778e361ef25bac4910b2d2dce28984ce96e324f45b7c951129d2db6597887296d7166c3bd4af7805a00a457b4b698bde1ea25b3c5430b252d962cf877496c71b4459f4b618f02172259ec6d116792d7e2fa87a896bb00ac0138b0904a92c86590885096b718542cb4b59890a2ac25abc6d10eed21f63f4887c96ab167c3be4b538ac22d465a688d2969f21d45a6c7e1163724f43b5487f90e61fac43f8b1a96971ea44d14b49927a254443a832c968f0c2c1bc835c968b1f9c46c4b438ac2240449588d6968325444694b3f8b3e1dea59ec3870ef52cee55d887896731dbc59bc93b166b1fac4ac8afa96671e9c598c93b165f256c4ac4b298c622ca2596c67d16572ba449d4b29805a00ac32e8b27958a1db2592c6130b2d2c8e318865c964324ac4a14b1f92b21fac58ec93b0ed5089e18b83150045000e4b7800312ce01f41138805108f24e44234b1b87860e7a58cc39f162f1fac43f4b1592e225a4207840d01212c4e17e875496231ad438d8698961f0bfc586c02b00520cb2585c48b15e92c2642887e512861db2583c5a50ee92c1623e857b0a1219f2581c8e1160325044af4aff89161a5a459c93911652bf63f5892d0c721d5257dc70d0f4d180e29b860308fa15ea57cc4750cf92bde297856095eb150c2cc859295e71c6c3a54af18eda2b0e561887495df0c2c1be835c95db11f431c870f0cf92bae17f83cf06512ba64ad890695cf18c432d4ae58a86166c2c84ae385860a12570c8b91292229256fc6710cde13c437f806e95ab146c56a4add8c661bac36f4adb8c661bac55786df15b3253456bc95b12352b56174809095a71f1c3dd4ad18c96008a567c6330dcd2b3614583be959713b43cb43ad8ec20eb42e44ac98c8e1d8a563c7210f8a1eea562c8fd1587254449e490d92562432555caab001d2b0619481ed0ce52afe0b085c8957b11d428f4abb8fca2402559c00f03f62aca55cc8030fa701743e987f6956f1f340074ab5801e2ace02e87cd12921fd2558c75f15352abe1eb8790955b122c2c74aab80fa1f444a588029553200c03e4aa78fc6254a552c92d12b624ea551c37f02812a862a6854f00452a7e0878592953b122c54dc2330d2d2a662378670952f03b42b74a9588de15a2549c031017205f40b1807f00dd) (q (ReplayFast.packedGroup 6 0xc0c55b4c3787f60eda5a1cb430cb130c62bd856108ea30c255bc7cf156d30ce06a832a9863115c25a4c2f9676196a45cc94911710fd622284eb08e50fce1fa806907e5309e0ed8351068930962a285c8984708cc1394bbf8e3e08dc34a480b8926202a5b3c54d09221a4c2cb871f0e3a045c0484b5d8e3e1d2a5a9c06100c6028c384874c96a3190c3384b4b8efe1e0454785f514f12ca62c8849f0b2d236628b850d0e951a3e39085270e9510762448692845316745b34003845225ec5c48003083a25fc1b9802d005600a43b5893d0fc221d447e8331161e0cb41e083d713061d444cf87830f321ba437d8bbe883b08a44bd8b8906e600044bb80fb12e225a4613841d131623644cb8c2f130e169c076868f027a1dbc49e87e111fa1ad45ae871f0e3a02440d0830b06b51a3e5c4800112ee169c076868e91b32e24000897712d200943518b2911b2264c4c3846f0b4e03b42b787610a92151c1a28207004510766138b89045225ec1b9800112ee03ec01680290b4210744cb8b0b0916261c2c9852b16a51076114897b17121a8c20e48518d6a1a5220ec22912f62e2407d802b004e1da44a1830b0fca10741ae468f92d2009434e8c22883b214410d8254845308a44bf8b890d1e262c0008977083a169c4c38b8711a61f8449e8af786d21daa550cac50ecd1076114897f000225dc02680fb184a050409f818117120da44b881c1011a1072347c97101f600044bb85a1009a30940a0813f03020094114868f01ee153c61885908d1f00044bb804d184a00044bb80fb0b4205042a18591034604fc0c08971038108a65c4800112ee08a44c58aa10b4e1a3a550cb890452262c0008977070a013407d813f01da1a3e4c38b8711a61f8449e8767000225dc1c28c32845300044bb8385009a03ec2d0813f01da261c11485930a9617444c742298d1e00044bb80fb009a0e142d0813f01da261c5c480df04521f8449e87668453122c4cb88d311fa2bdc591808b13261b24114468f800225dc07d804d070a168409f80ed028206044b88969004a1a7434784b9096e164c277875d0a9a2a84239820315bd1a3e34e800112ee03ec02683850b4204fc06f814103022e244b88969004a122c2418229132e008c0d1869f040616444c9875d15bd08a64b88969004a121c24180910046080c114827080072e240018b4b1712000c5a8868e986b08ac1ae4b519712000c1b18c3513162d444c38b8711a61f8449e876718671a745c4800112ee03ec4b88969004a0c2c5a38c330466265c34f8993041a0d1406f80e90046191456f4c35800225dc2d0800306c600044bb80fb12e201340a0813f0302037c61a8c310b2930d607d8969004a120c0118c3384562d1a5a8c00317122d2c00089770b4e2d42615c95f174e1d9a5a8c00317121a3c1b18c2a969b0c2c1a24b4b86e625ea347c36912fd000e5c48b5112fe000c4c38b4d0d1d2c56244880b8e3a1a4a001c00317122d444bf80fb005600a4405898b0ed624ec49e87eb0fc2256443a832d161e0bf44c1835b07f610445ee89a290172e245a8897f000225dc07d859d0a86164c2c88519083b2d3c07d802b00520cb45878b1480072e245a8897f000225dc0158029004e0dfc4bd880b13161dac49d893d12861fac3f087e511ba256443a8851065a0cc43a983d7133e1f144d185fb17ba1e945a5857b0332100c20e86a30a0e000a405cb89000225dc07d859d0a86202c2c885ef16972e2407d802b0052009c3b4893b127a250c3f587e10fca256443a8851065a2c3c12a82fd1306086c1b083fb08222d2a618c1a303813096000837f12ed236646c8b8696a32d445c48001184a25da617c76b170e30b65a0893c91b323643b487e712892d466138b89000225dc07d830b06b60fec5a8898b0ed624f449f87e10fc6234c44c8b87130e03b409e834303620f042144b5181f60c2c1ae835b05ca2e24616898716a22bde4b88969005a00a42b08af70a56263c2c985910c2a14640484c2d800225dc07d80ed0a8604fc2b7849d0b2530ae000897701f603b4614c04d027d309e000837b12ed30963b5893d0fc2234c612898b170e169c4c34c25800216844bb4b5d805a00ac61289930d4a19745ae862f04361a52612c969004a190c23786930ce215bc24282070a92008a611c6a50d46264c4cb864308de19c42b782070a92151c0114c218b560d8c3bc4c1f84360d7260ec7eb11ba15ea606c3630eed301e597894c97132e244cd83630d96000460689769713266c5c48c0697e30f045f84c07800225dc5fbc38318252f96362877a9713266c5c4800112ee16ac60e8c0712fe00ac014877b17ee1f0c4d18be505fa0c4c196898310e610043f5895917b92f9607d8be506b91a3e016802b005221d4469868e9713266c4c58c1d000225dc2d18c0712fe03ec3bd869d005600a436286b91712264c4cb821b164624041ae87e505fa21e41964b1585fa260c58a835a97ef00ac014899f07ae2fdc59d8330983b00041c1897698372f7460ccb030af5305e4a088e0982b256c46e4c138b561de2603c0fb180e00044bb8c11871230362d5877a98172ba447d4c0795de2f9610d8b898d3a1b1435c8be517112fde34e86b30d7e2f7e5ef899697cf24043d387e512c12f964cb8c0713252f7e5918992977f197c4c94b9b841a1b0c33740038006) (ReplayFast.packedGroup 6 0x1dac49d893d128a1fac3f087e712b223f441487a90f4a196c09183fb08021c3435280fb13da28041898c4113c932be65787c9140932be65788fd0fc224f4658c3750ed532be3b28c890236047431980a3013a020c03f80630cb6197c34e86a50d3e115c4f28a0118ba12d42d68627090a158c26785c499131f6c37486eb141232745068c890f9228141ba876b12761fac4ac8ca50f39329e26785ce994b1e0c3c089ed13f2328e2008b5e99131f6c37486eb1412327405180a1010602046388c890e9132763bf87c50f311f6e1e08c9d140a329c37486eb14121f6c19e833907ce328c4f68ca5127e1f8c44c8caf10ea2832657c375195b1004655c1bf085121d63bf87c50f2d1f6e64e8a050782046c064811d0c9e018402f897513d203c41b7801d0662085c43a87e1127a1f6c3b74ca7993a28141e080c9023a329c4f4836f19532d3c1984ca78c660cf419c8ca30cb623f43f0893d194b0dd43b64ca38142027434e86a504ea2792650c64d0ec522764b284290fd31fa444e4c9d98fe046c3e48c9d0ee602044d6805f12ea169436886b901f203cc19a801d016e08f41ae4c9d80be25d42d280f906721dda647c70d0cf931fe5048c4f8bc2313a434c5fb0f49047608e87e11046225c4348a05191e07b463f89e503f227a464e85ab13c132764f28c9d019207b41b88c93061603ec1a083c106b60fec0df8371025209242124c9d83da2d32647c869140a323c1be89e8992f1e1c3de4c95954e31aa647c1f919070e044f24c7f814202743668274954f2a9c47f4c7d86fa31fa340c0a1013a1a02434c11d0fc224f44344c778d3e1d9a3edc0a1013a1a7435287db13c931ce34e876698d31c3433f486983da028404e865513ca1d9c34e87db84ea0d8c3b546558d4a1d9a08ec94f0caa27946348a05190604743ed89e103f227a41e086a506c61db449f87e3113224ec3f589070c6631ac50483e713da06fc214842f07f610041208a0d0efe1f143de870b0e3619fc50047db83f20dec4f443938482109a08ecc73023a169c4f0411d8caa27940fc89e903da323c6348a050caa27943528c8306c61db44a287e710520324604865513ca07e46418c7d18d2281463986a506c61db44a287e71052032464a80ff127e1f8c47a889903e207dc49788fd11d218cc4d489710126092408e8c77085a21a41c98a09192e1d543fa85358a722ada1c9c3fb0aae26a44b880930f1a3274316817b09be01743fa87fb0f9e1f6c3e6888b11da003c1f085ed0a6a0e4c64fc4c50b7d32762f785f10bf627e4506878519371f143df486992e2024c1c8830910d21f3c3fa8889192e32660bd83e0992f18cc37583db0cb2138c02e4c9586c6324e0df8122990719544f281f913d207b463f8c7318d2281432a89e50d4a07b40fc89e9192627840f68c82992703b45a64c7398d2281463e865513ca1a940fc89e903e207dc49788fd11a627c463d8c7299131ad43944c7393e215d40f685ad0c6614b458989a912e2024c2f085e3141201743fa87cf0f9a0dec639834108b20f9c00789ed060e1d5263ec9f50b4232344f88c7d190b17845044c7d91fa19544f281f903ee07c463489f5190a32344f88a050d4a27a402f897518fa0ce407980a518f626a44b880931912116400787cd0f9e32463fa85e300b9322631986590dd217443ce878113f131f647e8c69140a19544f286a503da07e40fb89f5190a32344f88c7b13c20d8c4f489a912e2024c644893f128a1f8c3f388991052323c1e08c7d07ce033406989ed037e0174214842f0fea0ffc12487cf024e20640824c8f86160d1a646c59913e9322e22b857099130d8c3b74c85990a16844f04c878a6214cc55a4c858caa27946348a050d4a07e44f481ed18fe320e63e8c8181922d3263fc30b068131f61e08c7698f718cc63cc6ed08b6196263bc377037e1dbc49f89450fc61f9c44c8829085e09240944c698caa27940fc89e9125e234c0f68c6906fa31dc2cf89f498ef31cc6274c758d661f243bb4c738c6614b4589856101920d12638c0a3014231be374874c98db31645004c6b8dd61e42634c65513ca07e44f481f103ee24bc0f68633135225c4049805f12ea167c4fa85a50b5627c422d84590a5a178c02e87f50f9e1f3400780a501e62c4c633c37d068931964d48971012603340698ab498c711d425a4c458f02171232ac655140207b4050809d188931860dd80d10245317e1fd83608fa3252c3e84c5d8146027435e848b0969316e0df842e95732ae403e4c598146028403180610e362bcc62ac7090e8d3146151829d085d313e2d289f08d030e0413a4655929e234c0f686330caa1a046278771140a1d9c49d87eb120e31444f48c55141a1c34050809d0cfe086c367826e98af1b9c37084dd098d31563e28a0918a71bac5574c5186f2313e050809d0d9e09d2340c8d30146028432a86810dd21b3c3a64c4d81a20caa32ac1ed0142027434e869f0caa09d450283870b4a167c2d589e913e227d44f08b8381aa2e0a340c8fd03da18cc32c84570146028404e86cf0e9609bc25a82750e16086c23a83630d02241c3f5893b0eda0e045024c4b86d2312617f83c30651311e36784b495e7028c05087c515e5311635e823304dd310e35e8692988308cc1b04c3f8fea017261dc5ef0bea30ea61ec36f0ed530ee2e289f89873))) (q (q (ReplayFast.packedGroup 6 0x32ca5d7cbaf1215360e2078ad49b030b8c1464d7f8bf218b427c857a9afb01ac03683f09af706bc20d4d798f8e1dd26bbc69f0ed22cac3414d75868a0d040c280f29ae71e143c48a589ae329f43c38a4e9adf00d43384d6d8f8e330a646c6cd191924be49787549ad708143374bcd808a2f326b4c4111a85359e39184130f79359601880350add358e35f86749ac30ad41f84d5f979e0caa6aec5430b3615b259dc1f91676333a6adc9d5012135660d5859688a317242e58451099d20064a4880096772cec1944d57888a133a6aac5a514f1302e33e8c0b0cb1354e0188185177131c63aa8c710af52d5e4ca8b571481354601880350ae1353e6988a0c9a9b01f408188071252207a6a5c2ff065135262088360986330c43e74d478d9634ba6a2c21b0d052406051809d1201350e18983609a2b169468a48d5928223526a0c78919ed23fe4a088fe9a7f239447c89630f4920964a08824999b18c43508ccc9a33166468c4d118d3e27f42cc8d109a7b01fc02f8d3a844f25d44d682269a770c5c0b14d398c8634de18587629a6b0fec3d34d338cfa11d467f4d318f8a1c6c6834d2f814602744d68083097212ec23184949a5b2cc43d24d2b9a1e1ea2694c5f50e1a349e61587a49a4b17d4691c769127f24fc4a0895f172934863868a0096031d543d28b011261347e65c87a49a3b1ae43bd4d1b845a1a5268cc5431559345e38587a69a2b1b146824d138c861a4a688c69d1a09332e1fd84011995343e59887689a1b14dc2f88d0b8af6241c3b74d0988ea15ea683c77f0f75341623780a3013a12ea681c14313c1340637d80a301421f2435f874c99ff150c2c74cfd88021e9a2aac01d0042155267dc6330cb52016402807c99f31aac3364bc98146028434e8bc898db0ddc63689e491ef23e447b4cf786261d8a56ccad90dc133d6242845499d3027c04e85a5071233a2679c5a50ef133c62d3814299df1b2c5834ced982a23c2675c0a3013a1a7435284bb08de27f2674c0ed0285339e3e5874899cb1b2c3bd4ce3813e02740878383028133861fd87bc99a703246694cdf81ce0d1a66ec09f013a0d8c1ba89e1021e16740a04cdb94021ad45794cd981da278266bc475097133562cd8bac99a7115c2b74cd198fe1d8a667c1f915cd33360fc865c999727b418983b89993028c05087c9198f1acc3a54cc58f92330e3658b6499831ba432c4cbf8146027424586b90b3e12e265ec0d5065932ee36889e49973257c65ac941121532be087814099070c2c1dc492d87860e823f5c7eb125a1d5263fc01d003e1932638c8df12a224ba627c0a3013a020c4d6806312ea125423984b498631f0c34e86a10eee27941c583870fc6278406a89e895a326b44ba864915a12f263a5874d0e361bec500869f13f92c4e5e4893e92b30fec3d4491b83f20cc2483cc151275240623a84b291fb01fc02f80c502c9238603f89ad0182046246ec3830ef11f3e319811d0d961f3c32d88fb0fd624b448388dd0c9e028c050809d00c625d43e38c590e962d4c500870b0efe19f423a85a5096a27c423984470a5a1124589876291bb2834365811d0c66193c05180a10bf61f3c32d88fb0fd6256446e874b0e1621a246ec0a30142018c03087c90f4a1c24468c70b0e8d1f962f089f08fc71b2c3f187e50f8631fa3f2c7e311a216944f8852d023a18cc32780a301420274638865b11f624043f587e5120e235c2b08457096a11d462c874b14021c2c33e48d18c9e1a7446887e291a7028404e8381184523463e38c590eee28043508c828fc716944f88a0d0bf61f8c05180a10bc228243e4874b0feb1c2c3d247e38a5a028c04e895912be1fac3f188d111c230c23f0c38106b91f3e3758c710f9228221cdc39b13c216ac1cd89e11236281408e839b13c2169c0648c4f141204dc050809d0f9e1a74352869f13ca308c50047cf93e214b431989a912e2024c3b3893b127a1fac3f088dd12b2234c47e85610cb631ec2f184590dd21bbc02e87f510ea1f3c50688b10bf61e942bd87130e1a1202644c3c10f39313e2f085a713e1246e2d089f487370474644839b1412246c6278a04991b0e1c3bb4c41836e18b248dca0900c6018432787090c66310450687db0c6625c405180a101261a74352869f13ca28043a3870b18da1dac49d893d0fd61f8448d895911fa253c56e86e10f4a197c635843509b20a642d8850102f6017426388b90fe931b6050809d06c6308a620c6330c9e1f6c552c69d0d3e31b23edcaa10cb50e6e1cd87c50fb51f9e3b78ac50cb51f6e3ed839b0efe1e6a3cfc755154a1db21cdcc89141a1f9c31987db188227e42fa879b0f0627b42e889f10ace1e7c041806309a232bc47d87eb11ba246c4968959191a1d643ab8a0d135a25d429b857b0eaa11d417f845513d2039c0118cb50e5632e4500870d07361b8265cc757196f08e434d4cb58146028404180810e961ca4659c2390d2d32be05080a3023a28342fa879b0f0627b42e889f10c66020c040865b0d3a1d2c38587290b3227d429b8caf0fd6246c49689590dc21d541cdc39b0f5932be49d8caf0b4a2812657c69d0146028404e86a50ed6279425a83630d2209ca620c7db0fce20a63c0879a8fcf283464480c9023a20a43c087e697cf2f9c32d4829941a3224064811d195e1f9e4fc85f50c661f245028375037e) (ReplayFast.packedGroup 6 0x187400d4e1b8a22146425c4e199c02113c2c94e1798b6283a70ac4a709561d1a709cb7118d538462ea8a7c9c1f2a143528a369c1b300c0378e0b88e219ca704c2e305ce07aa703c2370d3538166358a809c071ad43494e01808e010c2c94dff8a321252634c63918d137e66fc8dfd8dd62a126fdc1a902c537e65b38a849bef0e6c4fe4df58c6636d637586589adf2a145f7c3c918d52e2e4728b678c66196259dc0331add277604586268c4700cc01883448c3f188c046861e93b30224042862693ab06b408c49d188c612ca4e6c6490d2527262a2856d0ad203bc6ab81630b9927162ea8a7493830c442a48762937b04541ad49b98baa230a4bac01d062225d24dacbef0f2126c60358162935b011c022869a929307744a449ab870628424d0c1f915d526461c18a1a92eb039c4b6c34506860ae410949698b4a34724adc2ff06ca07e419449518b4a2f924a5c1bf06e210ba4a4c2ad042125060fb8ae692731a8459d49378c922d9a011c98d004524c64c48930925f2684497492b933a24aa494c9a5125123e64c088f891df25e447748e9933223a2472c99511c9233e4be88ce919b261446648c39322230a49ac783171502464ba8090917f25d445f48bb92e622ea020c02f008100de4b58036912700944494933806636d2027c02f009d012604a804880970254025404980720122025c039009502464b680908037006c04840198032024200bc0170121008e4e2802292632704011492f93b2008a495c9d5004524a64ee802291f326e401148ef9362008a474c9d1004523964e68022919f26d401148cd937a008a461c9c9004522fe4d68022917726ac0114087810e008a042c0850045011e0238022808b011401140418082008a01bc0370045224e4b480228113022401140438086008a02ec89300b9003e449800e8fe7224c3f9407d91de01f245ac8ef117d205e47788168ff724a43fd47dd92521f723ecc9290fb122ae49488b4914724a445548659252219241cc9391071203649c880c8fab24e43ea483f927220fa40ec9391039204e49c88128fe324e43f84835929620d2450c94b1175215e4a58856907b252c41e4811929620422a0c9490a81223e4a4888e90ab252442a48439292210a40cc949103121ae4a0886a913f2544497444192a21102403c951100d221e4a888e89103254444047ff92b61ffa438c89f110d20ae44f882a906f23e441b40b591f202d2437c8f911c90aa649582a883b324ac0ec4755926e1d52436c9350ea921ae498875490bb24cc3aa4541919a150241cc8cf0a81142e461850a88832284220483791461102184c86f061120d64358308901b21b4184480990e20c22154c85d0551076641c81d8900f20dc0ec47ff906a076205ac80d016901f6404807c8ff7201c03e405d8ffe01723fcc7f900b91f763fd805c801f1f7400747d98fb2003a3eac7d5001d302e3188c0a96cf006c5b34df38efe1d8a668c0c319a11f3601587cc9aef18c46bb4b578df62d5a6a3c5a51a8d31861b38c60984f0c546134b5381422d4a5d5c63917551df61c5877c9b07011c6c14d8d862a36325c5c30d1715333e3508cce97931f145e44bbf8c962efa179c09905e5036e01480da81bb00a406e41fd805607f20ffc02b03fd041601d8104820700ec0814223807a088a112c03d044911fe01f847e890300fc240445f805a117a22ec02d08b92b1e3bf8ac68093009c02445238136148a025c0270095036601480d8875b1d6c1d64df18d8a2cfa6dac2ad1b69338e2d18ce291a71aec4694495808e1252078c03101e103d601880f481e700c407940f7806203da17dc0a105f5070e04f81c2809f010402741c5813e0712571c29515c52b560238ad48233010c08c40f9806203e210cc0330431070604f81c0847b011411e4473806a11ca10bc033042d084e0198212842b00cc10a4211806608426abc4eb1aad35c66b98d7087eb00d41fa4def8d8e1dea3e6c6310c7618f400781ff0f9a252441d4ded8626363a6f5c1bf06ce10a26f4c06d07f1379e249869a9bcb1474288874a9bc71c6c64b4de197a618b2490c92b1241097e12f84b49bbf01340a14ddd963e21a248ec32910ef250443b48038a6e30623fbc95112390f7e2f3871300fa200c4a587f707be1bcc378805c9bb7119422a4dd988da19d26ebc76b129f253c49e4dd583520ee2400c80100f9374e158828c9ba317bc6e7c5210c590f7e3c883df07ba179402e4dcd8c021ea26e5c17906551ff602e88ef0ff937263028dc78a6e15ea6e2c5d514b9370e17682749b8318c452f47d18fa2003a456c8ef11592e165c287689b7f29846dec70d14cd36ee02e845d0ff222a649c88a89b73231c453c94b114d1df636885ab0ef936de23a85809b6b077410b4db3809a04e26d8c2df051936be156828c99af148466b41e583ca078c1db494f92a2253c3c84dad8e161f026d5c5f5172936a62fa8d269b4f11943364da583da09b26d1c6130f8136862a587629b3b11d46ce4d9f836218b25d9cbb3024d367629084b29b3709dc1df4d998a6e29726cbc52709693656236866c9b27257c3d24c038dfe300a668c0c519a122c64a488b09b23196c330863508b9363e119835892172504485867e9b1b08e41b04d8b8a8a1e6c6128d898b8a0af40bf8acb00dd361e24486969b0b183c3d44cb38c96)) (q (ReplayFast.packedGroup 6 0x1c3431c87691286243469941d99c9a17bc6898755151e268c4ed8a0b146e29f4524836d0be617dc68c8a8b0d461da449e81d912853ab631f853d113d076648682ff0c72227c29f853d1d3619fc38888050faa0a0c0f781d89d37087c10e8aaa9c9b344c3aa85431c9a2a3c51b8a4906da0bfc74d8a8b0d461da449e8bbd08de16642b780c91d570f0c1954ea990022292753cd2d0ed1393668987551c9a291c51a8a8d06da3a6c54486a31a453a6e32186af1d3d393674d8e4c9d47257c5d38ea49d373a6c5ca895f12ca21dc65a8ba70fd23a94519840107863a8c1b284270496352a752ce290ed53a8e1e1840114660d942138d4b048309046344e9b8d8210043d4895f12ca21dc5d387e91d36190c7518c4b03da2a62751c3c314660d9437d8d4b03da19ba74dc3c3150e28c474d83691d43312c12584269d3f34645858bd70a3a06b43124e9d8ce219b415d82109d372a1c518836d0ed13a66087835a9d2f0f2c74ac1f506513a4e45888a49a271d542cd8b7a973314fc29e814915552e2645c8c3e8eab1d545cc8e3d171238846898a6f145639bc51e4d13971238846898e4d944a2914711895f174e0dcc3b54d139c422e246898e4d05fe29745168a790a5a0db4580876b14ee24ec3218c15165e15ec3d284750e161a4a726ce2312be2e9c726876b06da394e2e88a28983b307449d4d139ca629146898a3e9ca70bfc729869d14ba29e42968767127a24ec44f8c15165e15ec3d2867b0d5629da729c69d1c46257c5d387671c9b17445314b89971238f653385d114f92e265c48e4d14b52e263628b8917eb394c51d4b899c422e2417f8a5d0a5a2c0453b877706c60e0c50c80d51c46257c46a88770ac20cb422b81ed16a12e2617f8e210a6e2c047108e3d1d1e1ddc1b1853705fe1d942bd857d007e11d45c48bf50e161e944af896510ee21ac3f4843f08020f0c2148d4b065637ac0dc81cf014e398a748c7d9103d3a3e2e88a6097331d547448b989d1b2f746f58e8b8fd22592744c6c5160d3a1e4af895d12ca21dc44087e91d0b0cac1d08deb085205bc054818b1d03053c06d881310612c0631c870d160139e60a38e6a97eb190c356869297331d547108b99148e2a3451a8e6f15212e665fa8a49148a28f471484011731344e34e8da90e1a1aac5214bf59a262a3c5398a7d0a6e0bfc51b836d0ed624f444f862f1cf22fd273fc8b7090139f60c985be9cf318e43578a8a9a2738846898a6f14560db473c895f174e1da434e86a308de39f45364e798f4a1c3473c8a6c9a2738846898e810c5e18e473f8a309d0338846898e2312be2e9c7238e809d0718fc55b4e818c5e18e45438e7f8d5e2fd273dc54708d21152689c2ff1cf628cc516853718e2227c23a893d12ba1d9c3d2869d0cf21c2c6898a309cf70bfc73d889f0a6e14e429d898f138e27dc53c836d0ed6250c49d8b2f0f521e9420484070e161c343898a77100a1aac32187d50d2a07bc141821b03b139ee49e895d1c8e39ea73ec6fb0c8619b273dc7a50e1a2a1c73cc6fb1cef1aac725c64317e51d56710838f1c961d545208a851cee2a0471189650fd210041e18deb143616a44c887789cef28bc737ce271c8d1d561c78e4b0eaa38847378a6f14e628ac4c589f3138628f41b686a51c8e07e417f893d12762eec5de8b2f06521ea43d283cd0796102420386330e2639d632d8aa90dda1f4a737ce211cde2924512897f136e279c5228a3f0d4a14dc31987671b5224f449d8887113e30545978305060e15ec2be87a90a0e0664203839d100a16fc21d87d49cdf388417f86331cde29f44c789c713ee28b453c81f906da1a94723893d12762eec5de8b2f0cb60ca43d487a50e261bb437783cd1ce710242038ab89cdf0bfc29b87eb127639bc5478e47146d39c63af835a9cdf0bfc29b8e3a9c8f0db43b547559c42391c3aa8a7d145a2e3451f4e6b81b61f6440a4e698d661dda3aac75507f614dc7348a49144a2f74319895f12c2305c435857b060a0c1c4bf89b71cd61f544f385d70ba639b615487f89cd711ec72f8a42855307dc1e282f104fa0aa2734c3fb0a6e0bfc31987eb113e21cc4ae87a912b628da733c69d0cb526ae2d488dc8eab14dc3aa8a49144a25fc4db89e70c6610045ee895f12c6259460b886b11ee1fa42be82fd01f60d6c1b189ab020206fc3168d7f085210b41e282ef1002137c0bd8c3e9ccb052c55a47558a6e0bfc3aa8a370c6638ee44f8e3a9cc71f4440d81029cc3204c3fc4e5f8b4a2f1a72ec09b012e18b2725ce4b1cb7292c72cc5d1149d395e5fb8a129cab29ac2f88a7493f327e400d80170032230a729c5d1147d392e7258a5f0ba229d2728c63914fd393e22f800f115d392e7258a2914ba296c51d87558a6e1d52725ce4b1c9b17445344e4b8a5a17445168a3f0eab0bfc31987549c930bfc44f4e4794e628ac5c68a3c9c8b38bc0a64e438faa20c2154c6ef055139061c187769c7f1a8437789409c7b21bc4b18e229c7725747114e39913e25723aac75510fa256a71bc03f09fe120400788b69c6b18e444f4e33913e18c45364e31947e17c451e4b8d88022e344ad4e2f905e2aa2716c5370af938ae5e085df157138a61b983691449389e49d8e25965e388e20087a892b70f0c4ad4e219c4217d42fd8a689c4329cc2f88a7c9c3f175453c4e1d8c36) (ReplayFast.packedGroup 6 0x3b5c5354e2f9c5e102476d4ee98df62652717c5af1dd217fc7174eeb9dd633f44af8c4990ee3122775ceeb19f93bc61ac8eef843631a2775cc0d1dd617fc3008e2f8802257c43b8ed103f216bc77689650fd20f0c21480971c5e1bec4e54eed8f021e5a775c7a512ca1fa477584091db13a0e2ef855b1d053bae2d78c0d0f4a3ba64af895d110225943f48ee29d0730fc741886a9dcf3b743ea4ee58b3e12ea771c8771da20bfc586840107862e346f58d4b06560e840f780cf029e20c476e87d5135e272c770c3830d7e1dda76ec5310c7e21aa606c9e512fa30342f785fb14563b5e2a58d889c9b03546f58bc3065530364d9897b13c60bfc606840107861ea44af895d12ca305c44087e907420e7c6f582cf141e3b541b18ee10ef2168c515852d10d615ec2be81d70a0e10fc7264ed592ca1fa44ae888112be21dc1e184011366278c2d78d4b1db23b5c76a4c0d981a10243d2895d1102257c60b8edd1dc30d8c17f83c306ce0e8450781930ef2168c5158edf8a5a15f276ecc0d08121e9476dc9650fd23b661e18ebd837210a2606c7a512ba220417f8c0d079609f475e4ed787960bfc14b8ebd88020e7a606c7a51d7a1a7460689b313c616bc76ac95f10ee3b444b287e912ba220417f8401078638bc21383a1065601ec432c0a9029e20cc43282f29da714b44354ebd9d7a0d8c1b38c13141d3af63d2895f10ee3b4475e8c489da30bfc1e68ecf81ae0caa75ec95d1102257c43b88ff12f6278c17f85af08020f0c19583a1073e033c0e5814f106220cc41f87dd18f607fa717c9650fd22574440895f10ee0bfc20083c307420e7c19584270152053c1618e2e9b17076475e8d8b1d0e2a42766c01b002e011226ec6e109ba1b9a743ca8d146a16bc7434ecb88de15c2762c6431d831aac3374e8786da281c4eb8a6508023a145ee87a70f5229c428485ef0c0205bc3b486a31a322a226c5c38f0f02362c4d28a0d14ce15143cd87971b120af476083f09b17362c7438a629d8718cc37686e09ceb18cc38a8e749d0f28a41b689bf13de3a1c30085ff0ed605be49e8947177a22043f482ff08020f0c0b74d8b9d860d943c0879b0f2e0af42a28d51071e3b1471185ef1b1630942e2806301062a4c6ab85709d9307e43528af11a953b1e0fc86609d8b16bc7424ec394663a8c2a28d5113ca36242f78e229d7b07642d78ebd14ca28d45488ec30bf629c42cd8eb31d8a1afc5414ec58ef210044ad83c3177a225c6f5838314413b0e51a83651c463a164b287e912ba22044af887705fe10041e18e849d7b0e3c75e8a0d1596299a75ecebd1d8628a25cec2cf173905be19583a1084e37ac21480a902de0bbc06d881310093b0e74385fb1986296a6c4c7810f361e5c6c485c89d0f0bfc2d7840107860d9474387a89d0302a47404ebd871e3af45654ec182fe06142e685711d7f14546ab4ebd8f021e6c3cb82bd071e017c1f84acb8f021e6c3cb82bd0a8a35446c58ebd030a01bc56585cd017237ea75ec5450eab16942b641d983b21d545fa4ebb918a148a757c6af16a139be43889649323257c711475583b238f40ec8755044a26441b68e6f0bea18042ff8a5d131e271c4fb876b127a24ec5de8b2f1d5e2aa475b8eb98bc6177c3e94eb786da3a5e17f8e969d630cb42aec74f0aba1972737ce6f044926464c88e230bea330c53c4eaf880e394e38a87a6990f07bc0fa8c869c9b2aa405687d09c2f168c46e4991932234ae5318c9f8ba229e24c8c9910bea327a4c8c991193f297464f8a7516f7167c5bd4d298a6214cc55b4c9f85fe18cc0fc895f12ba227c2cf887711fe1dd43bc869d06c619742ae832c93232e344b287e908020f0c6f589910b46174450a49918eea1de435f8990844b394c51641d983b21d547268225148228fc2fa8a251986291435287670d4a18cc4f389b712fe155c49e893b17762cbc3d487a50812101c38988051152327c00681f10cb61974376845c993f221c4228753060e0e7464f87d4908b3ab444f88078a7e1f522a0c40106e634aa112ce4d03b21d542a08a2f13ca28b4112869d1d6628cc34f8a310b3234645858e9f035a192432586251d62233a112c5f5044a28cc2cd8779100e2f1c518480786c6166c31989b312f60bfc2a1870d16021e9429f853d12be25744b28cb51d5e1fa463481f30fa221141b1822307060b141e18e16844b26cc4bd89e31a5236a43b38eb70e2a211c112893d0c660bfc44f8ead0a7e1f540f98283100d3ade2fa8da90ece1c54389893b100a2cbc66ac4090f51150672681d90eaa0bfc2a1854119aa17bc2fa8a7514f218cc0fc859b1d66163c3bc869d08ea0d8c7578909191e3ad668c8a769d67166c3ba4cd58a822e3466a4e2793fe273c55c4cd599aa2a022a0c2ff0aae15d41b68e270bea29d44c789f70c6607e43528769127a2eec5de889f0cb61974194832d01561bb43778437079a150461f4e278b32389c34e86a50d4633ac53f8d1916163a7c0d686490c9618944728eb19c3604240274e2786da389c3b44e4d83b21d5453e8a491c9a33545474eaf97762ef432e8cd30659393617f8a85146e07e450589a30aae383c1b68769127a2eec5de8329079a0f2c3198ead0cb619743768dba9a67150c2ce8d13821e16420ecce4d0bde344c3aa81d90bea28b451f8a7906da34642cc8a770d46)))) (q (q (ReplayFast.packedGroup 6 0x3b52003c365000d2c6605480da9073006449546dd9e52287a003cf350b5e0bfc1e785e71e2e00144a9894d10ee2c5c5978b0d065626841d0839f17ba1e9c3d480a90c02053c418881301b61c3436e886b1072001c79f89f313f627fc3568eb2800b179c17f83cf0f22179458c80050f52257c4ae896310ee220447b8b0d0742397470b4bd191020e82002c62b0bf617bc17f83cf17a2001404a89f31a66357457289df019203ec6af8126800b18ac2fd86010bde0f3c3c88b190bca179c17f8f3b0fba001401d8039138620cc699814f135e0e84093882511053c5e2d782ff079e3c5c4a9894d104a21dc58b8b2f161a0cac1d0839f17ba1e9c3d480a90c02053c4188813103a036c08286dd10d620e40038f3f012e02540934f178b5e0bfc1e787910bca2c6478b8f410f52257c4ae896310ee220447b8b0d0742385e3e98e17118e01e40c58f438a4618b27a0c3cf0bde17ec3158f4117a32f444c58d3312ed3d067998f3b1e731dac4e94f359e6a0d944df89ef130e16bc7428bdd0f523ce42f38f3f8bfe180417f83cf1e76254c4a68877162e2cbc19583a1073e1e9c79ec0cb17393cee2ff860105fe0f3c3c885e516321f4c55487150f4e257c4ae88771102385c1d04b1985fe2c62730ce6101b53ce62d78f210bde3cde74287a89e6b27bc4c385af14c60db43b58f3385fe0f3c49e893b177a220459785e707421ea42f286011c2d3cc62c0857b0162040a797c5ef0bf634cc5154f2d954e1e42795c0a70a7615f2794c5ef0bf634cc5374f278e262002792c59b0b52285a791c029004e00040924f21942a3c1452d4f1f88de19d278ec46f0add3c6e087813e9e3315147654f1785fe0f3c50189ef1d9215144fd8f158ed624f45de8f1186563c360648eca9db7352c74b81ef15693b5e29d80ad0af938be23485689c2f0bfc74b832b0fba02a4419814e9b172d3c75b4cc38bc2076258cce9705362c644394c19873e1b5c3d34c1381ae0cba5c7c60d171d2d5e283857a9597183460c8c009323156c3fc87d50c7e1faa0ecc38f03b226445248a25130227a45238781182628ec2a28acb1b121e6c3cb8a450bde15043528b569827291c5128edb148a100476b8a4119860d8c1b88c131421330e3c08cc30f5225943f48d8b147a385c50881bf1c5e10a26c5c52d1e1a330c3d4895f11fe362c0f881f70f021e5c47f89e7136e27a44bf89810dd22ee40b6863318f619644358c3f08b23c42789c45b15713c461838ab69b171e046c58796998717ec6618a3c9e1b1e046618a3d17ba25943f48e2f1e193b5e41483c11e263b5c3d489650fd210a40df8f109daf27a44c085ef0bf63b5c51e4f1386e23c467708a109e1b1a7421481bf1c82284276dca4713ce26dc4bf8a2508023b6c3528767128624ec4a38b7f165e1fa43d387a917ba14242f78601147a152c7148f0d03ee329c177842d1dd63c3e0df8a109e1b279c4db897f1dd23bac50881bf08520f146534f0b8d6a2f5a76dc78113d238a43b5893b165e1ea45ee85ef1db61e5a784c7130f493c1e31b86350fa1362e3748cfa984317ec76f499185fe07646c58991146a2a446108a2106d6100477f4ee38a6214cc3e84d458faa064c418814e984328d46a2836d18422a326a2ca350b5e351454684011c2e29c42fd8bdd12be25744b288810fd23b647714f058a96168c6894d45940e275c3b5893d177a10045f1cbe3189526466c5899103b12fde06b80cf187e1fe455b87f1043a012412a4991932228dc1b282ff1a8a2fdc5118eff87863932748c52d14e5351651b8d45151e282c4ed89a305fe330c539852d17ee288c06a83c307fa0ffc0df832b10e621ec5de8c1511ee225c6bf894b0bc6177c40082f1187d2fde51b8d4517ee2a3a6a2ca0b13460bfc2d7836d0ed624f44a38bbd11021fa47688e9707860cac0678eff1a8a3b640a783a09a8b0db43b5893d177a0bfc50589db13460f0c19580d5019e312c0f78e97127630541fe83ff1a8a329c53985f90a5a15f42bd810308ee3a4277fc8330bbe1f726a2c54b06da1dac49e8bbd05fe1e041e1832b01aa288c4a1890d07f6043c5d185a11516164c3518475090630343b183610c5e3512606c315062e24a24c8c991181a3bfc7148a329e07043c5d14f018bde17ec7798a2a9dff0d946064efd8a963be411c85970c223b325d1c5a117453bee3868a869df308e42498ecc9ddb025404c82589dd30b2416982529dab0b3c55c4be38ed624ec59787a90bfe18043d381f500563ae45f144398872227a653ceb9155130364c88c0d1daa17ec2f7878105fe10041e18e4d1dda1ba47748ec912b624e450f8a6f10e62a1c2a5810f162e165c1d08491092605143808ca69dd30e3c7744ef7974e220a774c7811dd23b6a77aca6f1de7152c775c10f1dcf16842c84ed58b5e338c7114e2f87821e6a671c95f10ee3b4417f8b0d12ca1fa44ae8881174e10041e18ed9084e0e841cf8d4b0656092c0e580cf0ece053c4e98ee71061303617f85af13c626cc519840107863b543b587a70f5224f430085ff177a2204768832b07420e7c0678b9c932330341b289909893278467189f4932330347758e2f0f0226443d18c4911321e6c1e0862b085126466068e2f18922642717ce2f03f21e041c78e230bde17ec7748edb1dd93ba602f806107e21e6a76dc6fb1dd2) (q (ReplayFast.packedGroup 6 0x3e061b58c4d1d2e1f4a7afc16f0f92001a7a7c0db101e3ab455b4f3d8aae16bc2008f4f1ee61ea45ee85ef14e23e043d48601173e1e9c50389d70b5e0bfc1b583c31ee23d7c44c889710ee2204626832b1e7a0e7a7a7c40102de3e0c2d78557071e3dcc7a74f679bf617327a7c7810a8a1ea45ee85ef1e4a1714612856d0ad2362c07580e1088a0e0c7b381630046069c0d28f4e9f071e042d785571ee63d7c3d481450bde30927bec5ef0bf63df27c0cd3314413dfe2d28a949efb3c145384f7b8b362b9467f8b73822a166c2a28d5d0ad2362c07884430b8e01ac5b94f699ed217120b7c00702de3a8e3c687ca84831c34518416f82de3a8c51983650481338e2978b00848309040b78ea314c6327c0b782411d46298c51985af19c53c062968b00902f154c18b876284830e3c12085ef0bea17ec40b8a8d14f23c04537424182de205c5198a8d1ef62a1c1b289650fd2257c65a887708020f0c2138d4b049609027bdca3312be21dc1e18365171a352c54081ed1ef31aac32186fb0cdd3dde3198a809eeb25943f48f7188023a861e18dea902f05bc4af8ba71ee230f42ab8ea1145a25943f4895d1102257c43b82ff1c5210041e18c4b07420e7c213832b053a051c0a582c305e6036c40b88669d4305bc4af8ba712ca1fa443b836d0ed20db420083c31d413dc60b78f710aae16bc5198f7386ca3a127b8c95f174e2bda7b3c5450b3a15b407080eb0ad21e047b38d329edf18fc44f416f82de388a7b6c1030b05372e3218dca9ed71c345444eff8e263bfa7b4c1a90b993d9e3088dfb1ecb355c2e64f6389be18b27b0c23b0d353a1e11a83589b1705f405c80f08797362c3b5416f879605bc7438a8c9ebf0bfc1e18deb07423d6e44088969d0f17bc2fa8a790bf629bc1c78f0082df0f2c0b785f514f6155c743416f8bf617d42f783cb071e05bc5168a2b1e0316647ad416f9e020dbc3b5893d0bfe18042fa83cb0aae10047af89c713ee05ba7afc8810bde0bfc3c08c25028a24b27adc5450f0215a42b68c250b8a3d660be80b902c63d5622284eb1eb53c062fd85ef07963d542fa85ef1eb217ec2f78f5f1e02277c69989f29ebf17bc3c08c250a8a17142fd838f1456283c2ce85690ada111427580eb01c2058c7adc08d099d25ee17f897a9eb338846998a189eab28846998a709e0317ec2f78f01135e34cc4e14f0186da391c2ff86010aae05ba77fc1f90d4a39d26e5c6af17ad2f8e31b863509ce2ad25cec2ff06560e841cf80cf032e2e721e5c3cb17c6388a6c5c94511ee39725f1c5f5138e27dc5168a5d14f210045f143cb8796388a4bdc3cd1b950f2e17f85ef0c0217fc2fd8d8b146a278c4bd89b3146628a451587810a9617240a28f01141e0dbc61e80d5127a2ef4440832b07963ae47ac87a7074e0e8414c82cf194d362e2ff86011dfe362a70bc4e70fa5362e2fd85ef1c2e17ec2f78d8b1eaa277c77989f29eab17ec2f7840117c626bc77989c297c70db4723893d177a2f8a784c1ef06593aae1b78c3d01aa24f45de8eaa9dff0dac77f89ef137e298c0b78c3c989b0bfc1e68c4c9dff0dac2008ef585fe3bfa70bca151de6296a6c5cef5143d26ae1b6876b15863b420ecc36d1b15001e0ec80071356175451f49ab800e076452485e11e12385c4d5896499e70f443c8829b073d26ae3f48a3b135628447aa8cf29eb310242038aa89c2f001c0ec8a490bc228ec78485451c4617bc2fd8e1714793d5e37b89409eab0d8c7a6c4011e953c2600381d91492178451d8a25148a3c244af8ba71e9a28447a9c3770ed53d365228f4d0a8a28942a086a51ea93d3651285ef0bf628f43b386a31ead3c260038a4503b229242f08a3b13ce26dc4bf8a251e9a0ddc3b5893d16de3d643d485e70812101c2f28f531e1229227acca2506ee1dac49e888116de16bc4f389b712fe17bc30085ff0bf628f42f285e71eb61e9c7ac8aa9105e1f4c1e8879105363d761cf83a3060e053a7adc9e7136e25fc2038f539ea62aa27acc7191eaf34645214f559482169c54a4f4d9422178451d8f4d1c453d4e3e983d11ea31bcc3c84f4f862a0d6a7a6c5ef0bf634cc51e4f4b879232aa7a4c9e9002e006c00c88f89e671bac520400783b2001c708800703b23ccc7a44e259c4a2532799c365000e07647998f498baa28b27a3c46f16a13cce00381d9080217544c789f71e661dac53c85d513ee271c4c785e7198626ac50c8f3f0f5225745b78004998717543aac5e114b9001e6618007146e299c3aa836d06d62a3c4d58a229e83064c056814e8eab330c00381d914ce28dc2a28f11151e0f3c3aa88791576299c2d28f409e8b066c2fc8aa89e8315a422b8a95178e2a146668a8a9e7718c4350865c8eab0bfc19580c90ea93c465a783cf14ce3b2454282ff1e213cd6417814e9abf21dc4414007998616bc0ec8401000e28a42a28d5f06c638a46798a329e5f006c00b8f298032233a78bcf2f141d357e4bd89e305fe0f3c2f38d5f0f52257c4ae887716de22046a5839f052e072c2f28ed58ff220fc63581fe9abf179c4d989e305fe0f3c30085ff1abe254c4a68877162e2cbc19583a1073e1e9c0548b9c9abf17ec51585ff0c0217bc2f389b312f6278c1e787910bca357c3b58a331c2f166c7598569093633fa6afc2ff127a24ec5de8881165e352c1cf87a7054a) (ReplayFast.packedGroup 6 0x24ec3df8c150bde3b7a7f7c313130a16ce2008015002600440eb892b06d20bf44b9896b0ed624f449d8bbd11022cbc76883a10f4e1ea45cf85b317393f9676f898c96cb1c8c7f7483b9a5220ec0fe41d783ae3fc2199c6350c6e2ada0ebc011002600547fb892f0f92075c5b28011002600547fb892f03ae1d6c2cf86c50da21ae43bc8995119e23a40fc8fe5120a333c37483330f313f961b181d71fca262417e887d1fea0cb278dc031005e3c6a7fac0d51fe93fde0eb8fe51fd926d64da832a9fcf0c4c46643338666019c0328fe69feb0e0c4bc4ff386961efa0cfc143027e067c0e04ff1861626021a9c3530d353fbe390809083af1d8400a8013002235440eb892f1fdb17844c44fe988b6116455a41d7931a3fa44d285fb0ec235444c482fd12d60054009802500220c2c18988f9130a0f0c2008bdd1dea257c4ae8881073e075c1d04feb8a2a17327f4c75b00ce01943e1879b06163f9e18983f09fcb1d842cd8d649fc7167c0114fe183421efa7efc1a3038133ee0fd8cfa9fbb03b41a14fdb80d601a4384442585de0b54774842503da3f661e083469faf1b2c25d4fd5889a143c24a4fd388f611f45554fd187da0fbc0374fcf92a61e427e6c44309293f2e1dc82af077d3f2616581d105093f1e64183bd05c2374a7e2c20d0cdd3f0e1eb836503f23efa7e0c62f0eba3e7432c4fbf91fe21dc7dec65b1f771d441944fb986fa2bbc1ac80b7081e04627dbc78708220eda7dac4d908b93e267c486589f6718dc180886a956707cc55943dd87ba1bdc3c84fb18c6e0c0444f4faf86fa0d627d6c03f0fa63ea27d5c61b0e4a1f027d4c50503362aa27d3c0cb06060caa7d2c6a50ed13e8e2358f369f43006400d80428c1318246004ec986da3b227cfc031006a15ca7cec4570ad13e6e2388cf89f3318243d24f97816e03c27cac93d0ed13e4e37d8a749f23035461e8ac395860caa7c7c52d0afa3066483876a91cf220c4af8c18905720ac4734f8d8296051c06d4c3386ce30ca7c5c457019215827c4cabb10b93e1e01c803d139607e412a47078e0a1c1a788ceed03f227ea609c03f007615fa4d0c2ff079a304a0ecc95b14e9001e0ec8a49000e26847c385ef0bea17ec51f8a3d0a961004788859f0f4e163c24589aa9f0f100478887a89f0319f43a7857a9e2f0dc47a64f1192ba2dbc2ea8a3f0bc228ec2a283c91efe31ac5204e87862a3a1a779c3d10f21001e0ec8007148e1f244d04e6b860e0e82725c371037e10b24d0c1d9148a38a40ec8a4514921dac49d8b2f1342284420087a917ba17bc2fa8a3d1de628fa4d0c1d9148a268451d876b128e1fa449d8b2f1492279c4db897f144a10040df8cad0f522e7c21683c50c020bbc6534e118c7a087433f49a183b2291451289a114821a940ec8a49144a38a420085410ed217bc2fd893b147a2cbc68c87a713571c3452149a183b2291471481d91492291458f846f1e6e28f42008bdc83b3001451b81d906ca28dc4d58a85134221f44ab8d6e935728dc4d58a8f1c22178453385451efd33fe2f08a6693570db42f08a671c22151478841d9800a001c54887c903b126463f887f889bf06fc06d41d989be001451b8a8f1c8e24f45de893b14ce268c17f836d07860cac06789ab141607644ed8c4b03de177c4c844df800a28dc547836d15220f0c7648a850df6392c49e8bbd09be0f0c17f8a37151e0db419580c91efa3b2a26fc005146e2a3c1b68a9107863b2454286fb1c9624f45de855713b6268c26f8a231e2e33fc53e8e6b14e5392e3b4869d0d46392c5454cff8b3a150c51b8a8f06da0f0c7648a8505fe33fc1954e6b87860db417f8af70a6e24f449d87eb177a3054625832b0bae15ec0f78f2b087e39aa78bc3c306da0bfc5118af7127a2ef419580c91e7d137e1b683c31d922a1450589db13460bfc61e81bf127a24ec4a28947177a30545d888f70fd2312c1958c4d0c5a10a44a580c90196137c1fe83ff04923c5c76d8f81024e14f440d8aa91afe04127b9c46f1e6d3cfe2d38e849e6f150c2cc85689e33362c7654f179e3229f2742c5450ad93a0e2cc856c99ff032478e416f8b562f92002ce83000a05bc572c5e1145105be0028e8302de10042ea8a2d1d0a1ea45ee85ef14563c5c2cd8cff02362b92742c557079e25747428b6f06c60d9c50785a90ef61afc6358a2e800b3a0c0b780050802178479b85d506ca3a143d48f2197ba17bc7904f378bc20dac2ea8f3706d63a042f385d5130e26fc79f4f3d86d630ca790cf2114b93a062f089ee800b3a0c1e7816f05fe155c79e85f50c0210047b983650bce00144a9894d10ee2c5c1958e8107413dce2fa836b1ee600127bec5430a8a38827b9c36b12ae1fa47a54f3d8aae10042ea8f730f512dce29c857a95cb2dcc5724e8382de001c74187c914693bd61b38ef49cc704fc0a081810381075e60b82ff0a5a15ec76b8edf10d610fc0c981d71cc53a5e29b889e9d0705bc0038f3d0f92299420083651dea288474185f51efa29ea741c36508020f0c4cf8a0713ae0bfc3d4895f12ba21dc4408e971da2352c19583a103de02a474145a38b461dea7c2c0fb1dbd3e0e296857a9ebf16ac68e4f4f8b3e2ab279ec2ff0aae3cf47af89d7133e29ec2fa840107860d943d4895f12ba259443b88810fd2352c19583a11ee207bc0a3814b1e9d))) (q (q (ReplayFast.packedGroup 6 0x23e48048365119d4026804899d0da20d8c81a503998a624ba81bc015002600442f785f10f7e1e1446146238392188a81ac015002600443bb87c9205f1784497500986c60724018803320114046296857ea0130da4803c3451301063e0c781910f513fe628b84ce98cf1f0439887be816700d401980b3133a319c37d8d629fe70b9411e4de5837e03540914c679bca26940088013002a24bc059899d18ce23e40e4806700ca00d40198d630d7e0fe4374867116a22abc317875711d225544a6870d12422cbc67e86e10f4e40444664de581662674033803500661f1c35f87770ce22d441c087572012105c20c82fb01222d946f28ad298cf0724018803318cd3abe3c8884596de225a059c0b3133200cc01a8eae816700540098011200e233c7f98ff9039200d40188033016619cc37486fb125e1da449e8b6f0f222abc1e08347130102ce3ae862f0cee00540098011200e233c7f98ff9039225cc4b5803500620094019876f128624ec4a3890d165e1fa40598981068a0d1c1bd83c111de21144d2870d0f4e1e946478cfd080a100c28288cd100240b44978dd70de61bc461f85710bd62622422c75d002a004c00888cf1fe621141c9c3c107f632aa059c0150026004480388cf1fe63fe43b789470fd224f44408bbd0eba1d5c317867712e625ac0128393131a40d44d2902f07f6104420b8419130a02441e18c4b05fe0e8427a839f174a109c0f7889f0166062c1618539155540d649d8b2f1286243449e862f002a004c0089007119e3fe44b9896b004a1c343d387a5191e31a420285770a0a11ec74d90338606227a817c75d108b2114804c7570392004c3de87bf16ca1c8c0d68d51847a0d82422c015002600443e28845125d0e4e49e8015002600444678ff307261c2c38689a520121ef43e087c50c2624bc6a88cc2a01322045b78015002600441fd8411082e10644c2809107860bfc30d839f158e1b5c557892e87270c744a1890d002a004c00888cf0eca072433f821b07260d641b0810f07190e4e4a387e912762cbc49e8bbd07f61e9c4d28411130a0f0c1c98c4a9fe707241b1836d1fe5401e0098011002a402447c8369200d40260e4803100660de41a25007802a004400981c9006200cc80383c1068e23e41eb892f0df64022803c035006640bc3749006a0630b441628426a05f0054009801120121bec6eb892ea05b0724018803320570f9c1a350298f922f1a74ac3d31d29409e1e98329053b0a74213502587aa06f45d250238d6e1a52800c59d20014086282867ca03f0f5c2134ecf87aa3b3a5d2c76b174a10a280ec7830f392f8e4b9896b004a19845f1865c8ca319443b4501b8c6223a280cc6bb0ef53ffe3e88fa89acb150c2cc8d649373005400980111ffe26e280bcbb1113540562cd9000a02716947cf4ff9806a00cc34e86a31ff1404613b8c36a01f22943f6804901aa1172806c76b2017241c2bf5009806a00cc803c6c30ce9401601a8031200715142b8488b8fba222a800c5431ac93ffe00a801300221784422854512613ff63758dd68a07140c7fdc435098d3fe65a889989fef169c09d4ff58fd624ea7f9c62313013fbe36486709db30ffc76c4fe581f6043c7f24409881237327c8c36f1f213f9e0bd8fe182ee10a278dc13912f116ce1e78dd683933fbc4c48011002600540e489a506160c4c47c8985078616ca74bc1fb07a60ca25c5c4011fcd211600a80130022211259dcd51126107260e48011002600543e2892f0ec2211601a80310bc23f820ebc71b1e15072678d81c90eb6075c7fb89a483af072400a801300221d7c4b98035004a00cc422893d128624ec5b787f7121a2cbc59d81d7132a19c433986c30d561ba437d88cf11d224bc63486390e1a1b7c3c883d90f4a087c64787a707b6136c7d641d79e36211449e8bbd002a004c00881d712560d8c17e830b062623e44c28fef0786256c4c4897d1f220dfc4bc4b3b802a004c00881d712561d7c34e8b3b132a1a7c352899917c225f2422cf1b06c63fd20e4cf1b06c63fd400a8013002207244d2870b12762cbc67e8fe683933c6c1b18015002600440eb892b0eb60bf43af803500661c6c391872111d2024431c81c90ce6265434f8769127a3fcc00a80130022187430c898d1d2e230a0e4c7230e4202440c480150022004c38d88e903ae24ac385875f0dd21cac3978b3b132a1a7c3b6893d17762e2c00a80130022075c495875f1676265434f86390eda250c486867f127a2eec57381c90cfa1fdc17e897312d600947fc86e10dbe10dc16584ff09b22aa440288a1108a131a7fcc015002600440eb892b0ebe2cec4ca869f05fa00d4017885d121a318c33e4ff786961ef27fac015002600440eb8ff18ed624aa7f7c03500621d842b84f1b806a00c43b08011002a004c78d8fe18ae224c278dc0150026004418588f91e360f0c7f347e78d4a07e43f34f1b8026004400a830b11f2075c495836905fa3c6c7c888ee9e37004c0088015061623e47f789a503ae24ac1b4875b00ca00c40178f1b1fe2008c7fa81391fbe3f840e04ff58eb616240868b650f753fc600a80130022075c495875b00ca00c4017876b1276251c60a87e91fe204e407d8edf0bde0d543df4ff18eb606c421483fb1fbe1efa78dc015002600440eb892b0eb600c4017813f01f63c6c4c6876b06aa) (ReplayFast.packedGroup 6 0x2d944c680150026004446780b3132a00d4017899d0aae14b44268b3b125631dc49e893b128a2eec60a88f717ee23bc2d681bf0e6615ec6ce862c8e6700540088013016626544678b65131a267459d892b18ee213449e8bbb17ee23bc2ab85ad006a00bc2f785fb0be2269446188370f0a11d425984b70e7e1ccc3dd4b3b96ca26344ce852d002a004c00888cf00ca40241be838311f223bc06a81bf183e237c47987730bc217ec49789a51fda1f0c81b477380ca00d4017857b0c5a11d429084b30ee612d24cec011002a004c59d484d816626543508065201200540098011109a2dfc4a1876f133a0df41c188f911de035460f4bf78166265400a80130022233c350863100ca40241c1837b125623e463b87e703f224f479d8bbd17ed359617881f704a52f8e059899512e625ac01282f105de09247898be2906f2d944c6852d0166265400a80130022233c350863118ee250c486893b182a2c1449e8bbb128a40244b9896b004a15fc6bb867d020203fc74d8459106e1b5432c4b6596ca35942a58015002600444678065201200d40178dad11f23f8c4ce8383202a23bc4c481bf01aa307c41188f31bca167c2c88dd11fad3f8e0598995002a004c00888cf16ca36b447c81f90d4218c403290090eca31dc3f3838d127a250c8008bbb177a2dfc4c48f3b17ef307c272845917ee02447f14dad802a004c008902d209535462438596983f02cc4ca81f917762ef46678f3b06620cb415383d5201d2d966b280b3132a00540098011119e19dc0329009130a40d460f898106fa0dec49588ef18ee251c3f48d51134a184c3c28b649aa340d46564b65837e10a41fd8d5116ca1f0260fc985201202cc4ca86a112b62ef449e876f133a00540088013206a167c032838311de225c43c890d207a307c65689a4983f152c05989950c62307c309858f0b2211d41a78dad0cf940d61e1904d1301359600a80130022230c6b29034a09b072401880331fb141065978fe4a07b0f0c17f8938a06b17444c4500f816626544b9802509ca401e22c8091187d35460e480130116045c6a84fe588022bea78dc11706c1307e0598995002a004c008877f0dd624ba3bcc60d1801188e29b8f1a867f14841768746812325ac012830306022ada032c065130a004c00880150c4623e41e182ff0ef224ac0598995207a262480481c901220cfc820835b06b224f45de895b065625f406a822f209a25e219fc9850026004400a862311f20f0c8038779125602cc4ca9009005e00cc1fd876b1d92251c4be87e904ea04b617684268123401c00a801300221de4495903d1312402401a802f0a4e12d423a848709122634474852d0ed6241c60f4065a00e072401a8031005e005400980110066019419f88f9025a008c7f280910a4e121c25a4fe5802a004c0088779125640f44c49009039241041ad894517623792048c40f081a0242096d03d1312005400980110ef224ac804876b127630542969007039204b423a857f183e03ec4cc835b06ba08ec244840f012104b62ba838f131200d4018802f096a12dc29385ad025a04e407d810b1fca30840d080910bde26946b88723081a1f0260fd009016626540e4857f1aee03ec60f406587820724807878300ca269420887c506b61ef43df81ad16c901960098011002a40b403288f89e3718142be4065a07a26248048015002600443bc892b0ed6251c3f48945176224ec60a806501f6379481a406583920194018802f06b60fec2078deb03823c6a6f2c0150026004407d810f1bca23ba807c3c1002a004c0088779125602cc4ca90091ffa24ba803c1c9006200cc8079006a09b042c048500fa012005400980110ef224ac34e876f12862dfc49e8bbd177640f44c4900f0d9e25f281dcbbd168225cc4b580250ac21d4c69484e71d9e30fa807c69d016626544b9896b002a004c012801103f21ad44748ccf1e76116c22c8fe306060c0455b87d517ee0cc41e983d50ff12fde059899508b2116c0fc897312d6009406a900f17ee0a8412c4fe3816626540fc897312d600941968e9501aa2fda3bcd04d1fc626940098011002a188c47c903d1312072408d8fed06b6178449787c30efe1de42cf89d50f7d3fb61fd84111dea26127f1c0130022005431188f9207a26240e48fed0ef21ddc81d88ef1fc60d6c1ae86d10d723fca7f1c1bf01aa402400a8013002203ec0918821182a30847f1504d92f240ee2d5903a9fdb005400980111fda1f244974feda07a3fb2825c9b9125d40f6809903ca093104464b5047880a2ae281fc6050f5140f600a8011002624ac81f88ef2012072401a8031005e06fc81e8d65131a1dac49d8945182a23dc4dc892f200a230c29b85f10af618b423a85210ae21d641ad84b507f62e941e090458f3a1ce43cd503d80220054009903d208735940114c9b8efe326a820d009016626540e4876f18ee1a944cc8d8f12f940f607d801300220054804876b1276305481e503f8026004400a862311f200c4017903b0b3a263457b893b182a04b409c80fb207b068480288c2834314dc2f8857c825b0724032812d038206841ad503b80ca00c4017819ea0130054009801106c64024498903b1256188c1b488f8a0770d8c00a80130022188c47c903b00ca00c401785a9033d40ee1b388eea06b30844c650098026004400a83630c46)) (q (ReplayFast.packedGroup 6 0x1d7c022804708ae12ac32c869720350eb67fa8766845300443ad80850086011c04487970f3a21d43e483c1125224ac5c588c3075a189c11488ef12d70dd40df8ba4875b1d6c3b085c9075a23ce0bf8162918724a45c588c30bea1ea44af8ba715ee0c2c47c48d78c7221aa426c70b0d351576238857087271ee42cb425386c60d7a0e4c45b08b22aca069c63100ca00cc06981c880672b9c4a0803283933a6c554825305421f4a069c21f1dd219fa059c1010afa0644091406583ee00ce0f88ab4806314b42b081f9004a116419683310ea20c0c0bd865b0faa0a9c3fc402f8022011402182fd05fe3524466402583e60c041964015985a1582009c11706b50046059899512e625ac00a8013004a00448048065005e25e41c1837b06fe24ac47c88cf03f21a943b7893d12762eec4438b2f182a00c44d286330fce1bbc0198931200a40044618e21131a36a40d087a90a6e1b540cc85bf02e63bfa019cbbb0166265432e884d0aba035c807889e8063004400a801301662654032802f12f20dec47c837f119e07e41c1892b20121a943b7893d177a312c4668b6f01a626642088de30f8a40e2017c1bf00ca00bc4c088d7205a261481a9009002a004c008837d125602cc4ca8379119e1a943b789470fd210a420089a511ae1dfc0178981039200c4019834720120054009801100ca0df449580b3132a0de446786a50ede251c3f480d313321c6c1c988db8f8a1ef246bc02f1302072401880331fb200440098015125e4024032802f13020df449580b3132a0de446786a50e6f384c3b747338dee00d61ec8790805f004400a8013006a24c4069899920121ccc497802f174e3fc400880150026235c4984067834a0462017c011002a004c01a89310e6624bc032873707820f0c4668783005e3e7c3b8879a805f00440098015023600d44988733125e1e0c44c831d00ca0e340df80d3133208cc80481c900ce00bc00980330d6e09bc17682f7085a0a3461b473780220054009803512621ccc49780d313321cdc46bc5a520511cde44c811b063a034c4cc8065201200bc019838d04661adc13782ed18b51cce059899507ae1ccc4a98c6a8e67402400a801300222e9c8098ff083771adc5f0403581aa02cc4ca9009002a004c008803507a620dc5de8897127a1ccc467809185e2252a01ac0d50166265418e811b00ca40244b980150026009400881bb047e07e41c6803511ae236c55d887d12b60cb419888cd0ea20f041ea83d7125e1e0c39b80b3132a197c37487c90f3100d6069899901aa06ec032831d023608fc1c680350122158201ac0150026004429680350045024680480d5016626540dd81f9109a225c4118065063a046c11f838d01a626644b9896b002a004c012801108b61164048832d10f22aec01a898d0bc630fc4798771137206fc2e8892f0252048c46180ff0f022adc3cd87970c6e0f04374842f049e196a479c1bb01a62664032831d023608fc1c680150022004c2f09029125d00d635c8035005e122c2cf84b6812325cc012809119212136059899512e600945a08bbd065a0cc43a983d50ac21cde22d90068377034c4cc900912fa1ccc49e8945176206ea399c015002600440328381125640243b541bb92fa0354059899512e600945a08bbd03760cb476781f3109a2d045dd82330166265401a802f002a004c00880330ac240ec3a7852d0cb2008c34e848b04de12d439b869881a7019480480b3132a0054009801101a608fc1c0837f06f224ac47788f918ee24f44a28b41177a2ec4399898901aa20dc0dd832d00220054009806501a60de447c838112560dfc4778733131202cc4ca9009047e31dc49e8b41128a2ec45de80d5106e06ec7678bbb0d3e18c40f988f320761962479c0b3132a25cc012884d88b61f4c3f7804b181106ee06a80b3132a25cc01287530ac2116c22c80910fda30fc02581bb025120de1e981fb06611dce29b85f10af51cce00a80130022410c008801500264014461806501a60dfc47781bf016626541c0892b18ee251447b893b182a00d401785370be215ec31684750a42311a069c011002a004c39987731262151446180d30a562d944c68035005e17c441b857b08ea169436584b6906f004400a80130e661dcc498854511860194069837d11f21d6446780b3132a237c5dd8ccf0dd217547cf892f0ee21e5a3b9c0150022004c03280d3070623bc1be88f90e661d642958b65131a02cc4ca88cf0d4218c480480d5183e208c46f88f3121206fc09187730af217bc2fd867d134a1c2c7f687c0884b03ec1b040d38e6614ac0598995002a004c00888cf0d4218c45b2898d125631dc4a1890d1276305458289470fd225145d88b7f127a2eec0329009039200c401984250be217f4461854513122fdc477838d037e20dc1a385790782048c093894b01a603345f144258e6614ac0598995002a004c00888cf0d4218c45b2898d125631dc4a1890d1276305458289470fd22dfc03290090af615f423d884d12621514461842512f2169c7cf44258166265400a80130022233c3508631039225cc4b58031004a046c0df810101fe0e342eb85d31d3619fc6b284251571213600a8011002602cc4ca892b18ee24ec60a8b65131a1ccc295857b08ea251447b894316fe24f45dd8035005e155c5fb88ef0b5a06fc6e784b28e67) (ReplayFast.packedGroup 6 0x8347cec6c904e931763c68c5d13fa2eb4502862f023a36d637587da98bb27f45d68a050d3a1a7c5008f9d0f962d4a550cbad140a18bc03f808300c636d45508fc113fa402408e86eb0fb61a944f286270b323fb462e5009975a28146da8a0d1f8227f42f78a01127f24fc63b4fc1975a281450685ef0146028404080830c863f0439487a512be2e9c3b3869d201e1d1a7e0c6431a412a866da80a3014202040418aa113fa190c360900f1fe12a863c6868b80c2018c32786eb0e121a2c5508fc10fc92a865d68aa114091a2e5d68a050146028404e869d0d3e1d1c25c868b140136d63c6806100c636d48048709201f028c04e86450d82199425a84bb0b0e37fa804c06100c6190c3844f9d8c8631626dacdb51f3a1d7436085e113e2401e2b48df70ae1400646385229b6b115c5d68a050c5e40044fe8f9d0d3a1ad45008c77127a2eec6da500595421962800c6631f3b028c05087470f621d325d6c0a3013a020c5d68f9d13fa190c322859f0d8a125425a866520013fae2f785f11fd5400605180a10102020c3a3874d0f8e1ca27cecbad0b4a3e743278bad014602740318fed0b3e1b2c8004f9d8c9e2eb4051809d00c61acc62a85a50d163e7262ac0a3014201840318cc918a94006627844f09693e767f684b499970f041984bad8eba3e744f88569175a028c050808101061f1c66589fd0c86198c3328ff099972eb43e38a0d0f9228243ae8f9d13e215b4365877b06c6400456886eb19954006031864f0d962eb43e387c901460284040806101061c247f8c7290e8d332e5048757010201fc030805f010602e407080e713c23d241fc81bf07ae2abc665884508513e76051809d00c6155c7ce8fd71fdb11242394c3b8eba1d5c61d4feb8b8a27e27cec643175a028c050809d0102020c3e386bf0e521d1c3328fd69e1305842e64c319e1228046b689f51a0230c44fe4f098e363322682c5371c7240fa681c0a1013a08cc1bf8272988b027c04e837b028124061808f0886131f6418441439202050c35a8a008287240462285fb13fa280405180a1013a018c25c84bb08ea110c22b847302861dac49e893b17762cbc60a857b0b021d3c07d87a50f521c2c1fd822706c208cc4f286a516ca19620a1c0a1013e0274040807f01060d8c63689e10282050c05b80ed117e08e47a4827306da2792622c9011402028c04f809d0d5e341425c84bb13e211d422b852d188a237c4378b41128a15843b580c906c631b46814c458a5a17ec2bd4901814602742fd8c45127630544808f9d13e214b42bd84750d8212e27cec6770aea1b046974c458aea1d9c33b80a3013a020c34e8fd0920317ec4fe8c771276305449e8bbb0aea1e84041807f0c4e1a7c62289e1088e3e7404f809d0a562e2c2be890101f615947fb4f9d8c623e7432e8feb0cee15d40fc89e50d9e34ba622c9fd18ee24ec60a87a10aea01fc0418627088e3fb47f88f9d023631dc4a288f712762cbc49e8bbb0d3e18c44d48093010201fc4b880830cb2197437482a5188a27e48008a0910d2179c37a87790e3201743e988cb1552063c7a150018f020184031879d184a2a4c1f38d8a988b31dc49d8c15165e24f434f86311352024c4b88537207e188c6d4889f0af60b5408080ff039a3f4a223c08100fe020c03189f10a5a15ec480847307ea111c2f085d1141231144fc4ff193fa15b47f6cc7712763054597869f1352024c040807f12e2020c29585490a8a151c5c5857d117e27e408080ff038e40fc6d482d51fa53fae4f48fe381da15b27ecc65d0ea20cb27eac5ef17293f4625c8fcd09753e865b78c529f3f1b341c087769f030f9c18683b69e270d747f9835a9dfb3d6c1cf4e45868a0d040c28e449df30c341a08ee987c60f940374ecd861e191c1a283410cde19c40c284f11c8b0af40374e198bf61e942bd8507090138365748c151f01380602784b49bcb150c2cd8568900f14f44034dd1860a227a6e7c5bf032a05cc7224dbb8f061e6c3cb83eb131136b647f88771f7619726cec6b704621a526c4c62b174935d63d38b9f031e0b245544d49805a00ac3304c9192ee277c3fe4c5b8d2a1a4c2428239008d311e07380ef02c930de2a28feb184930b606089d491df278400c801b002e23ba60fc76106b20d740d5811881eb12ec7ea84b6817b02f407a4c03830a03c25fbc345017a26325f1c457177315c41cd856896e710cc5b94b8b810201fc041852b0a8a15ec2f889f896cb1ba43a3401180223f4259dc0111f411c1e008870695bf00446c44ab580223be2559c0111d9927660088efc9373004470640878022021a4d6c01113b10216008808480870044021408980220222022c011008926960088e00808f0044023499d802226b24ccc0111c3126560088c02931b00446ba498980222ee24c0c01115bd01be008806e92fb024c4b887ef81aa06fc41b81291d721fbc02548c3913e179c21b85e50bc236ea114c0110eb61d843af8045008e010445f82290dd225f4472898113121a5c47485a512561a7c63b893d1776230c2b884b51aa61cec3cd4989930208a43ad8761117e26243cd84ab1aa615c24c4c739045126060088229117e26045dc498592861d9a4c0c01104521d842b6875b008e01040c2879b13021ce425c49818e7608a24bec6fb045125e630287a492e7169c07848c38022))))) (q (q (q (ReplayFast.packedGroup 6 0x279406a85df00614166189845b0ec6020403f808310d2415e4fa854b20ad3ee67dc89f497cf2f9c2a1905aa0af27e4624c5f50f492f9e189845b11fa1d8c599c78320b123f6189807f0eb215142a4854711fa22fc1df81e306b20d841c1811892fb15144fc444797ce28043188b33140a31244fa85fb0f56257c47f8825109e21dc60b8cb50cfa19fc23e847b04361e84041807f0c4e27d450084471a8e27c2223c5fb0c9e26a4049808100fe25c404185570a5a308407d85e3088e2bbc2d58f4913c20d9c66e80ff0bbe034c4be4c49966628145f38a010c6215d462487a712be259465a87e90cfe086c7dc905720b7116c82a8cf720b3413c50450578f42020403f89ed08363dc44f48faf86163eba82ac78319ed3ee6040807f0106152c2a189f90ba227c2674c54b19ed2f9e5f389e511a62814599cb330ecd2f9e3d0864f00c208fc3d3895f12ba2e9c5b790430caa28145f38a090dd62abc3c885e113d20f041e489f106fa34741a0834313da33a42cd821303b63ee2829c6eb0c6631ac32d9051878207b41a0504f810201fc0418789209b17544fc504b83b6084a5f3c7a712be2e9c32a8be71409410e189830b000e27b281dc9610f4d40e64af8c171dbd2f9e05180a10d661f24814874d023a1ba43198be6a06f40b43b150358d6a1d1a816c5530aa222fa13ac0a1013a09d40ed8272a01f00740b14e2b8f5237de0cc857c9a9f0e247af4cc78146028438d8cc69a7b078c1df4cdd8202183c2be4b578a122d5a5c7cc15165e2e3a636c55302c21e242e44c63840e0d1a61dc4030e321e9a5dcc45b0b921d8c1868d3c975b030c69e8319117d2b461e4879095431ac454d48d197c22792345c1f91e91116e345845b1402018c55088d11fda028c04e84bb0d0e12ca345c0630106116c5008649099e1a2c5048ad10bde30ec6a74ad197722784550845b140237dc6368ad10eba2e8c5d68a051542116c5008df717722784636876b1276305403188d11fda27c4051809d13ea14b435a8c630af52b4622d8a0115a223444f88bad140a03ec0848f8f13e931b622d8a01201e2b425dcc45b1402018c55088d11fda2eb4051809d023616b424586b50969116e3458a0908b628344e48aa113fa2eb4502869f18da337222dcaa113fa2eb4502869f19ba1d9c49e8bbb17722eb45028cdd08b61a2c5048aa113fa1a7c46889f10ece24ec597894511ee178c2d089e106ea06fc4a387e90eae26a404989710dd21e741e08429085e100c20282a11c5537461a280b7131933763178aa113fa2eb4502869f11a21d9c4a1890d00c63fb4051809d096611d433e8cdd11a227c422d808100fe020c3868a0d0c26336266ec45b0eba163c227875711a227c43ae808100fe020c03184cf0b8a33662e889f898bf1f1468349c98dd221d222dc0830cee272455089fd175a281434f88d113e227d43b3893b182a14b40318fed0146027425a84b308b603ec2be8aa113fa2eb4502869f0ece24f45dd868b14121d5c62f87970dd22ee262fc7c50bf628324e4c44f0929116e33b875f08b60d8c1ae835b03ce1b3c7f9445b954227f45d68a050d3e27d431789c919b233744f4845b023a406a22dccd90eae1a2c5048aa10dd21e741e089fd175a281434f88d113e227d43b389470fd20f9c4f68c5f084e0a8449e8fe70c5e14b422d8307113d317e3af8c5e88b723444f88aa113fa116422d87570d162824374879d07ce27b45d68a050d3e27d43b3893d0a5a18bc4d4809312e21fe46e887d499bb1d5c3458a0915421ba43ce83c113fa2eb4502869f11a227c43b389470fd224f45de852d0ebe18bc4d4809312e2337480d833108b611647d880d7019e1f541b087f907f64016150842699bb2a8408e89fc99b32a844fe8bad140a1a7c636c767127a2eec5dcc11d15cd272633b808103ce1b3c11e426586c209941ad48d198da27d44e48aa113fa2eb450288d10146027425c848b14021a7c23a8bb9121a250c66e876897732a844fe8bad140a1a7c3458a090c5e028c0508c8f0cfa283438587c50e95272663689f50eba23442b68bb9175a281434e849b15ea163c05b86cf13ca272455d89430ed20db41bb8cd913d127264688bb908ae2a844fe868b14121d5c317807f0106196432e86e903f21e7443a89e90c4a0f9c4e44c6d91a22ee422b8bad140a2a844fe868b141218bc0a18a0d179221d4374900491a32a845dc8457175a28144fe868b141218bc25585990b4e27d44f0811d20361a7c5008c6d0ed624f449d8bbb165e197c37488d117922832468c0a3014217ec46887a4a0371d9c562865c97732a844fe875d1771405679b8494a027028c04e846f09692a863458a090c861b0405180a10102020c37d87470e9a1f14394468b95421e342f089f120261a2c4fe50138eba2a52804c5d913f13176375865a95432a843ae8757010201fc041806318ba191432384cf117e17144fc900913c217644f880e11d95403e04f809d06c6041c09c500998ba2eb450280a1013a402403f808101061d5c3ae8aa100c6317432284cf0b8a27e480789f50a6e2eb450286431402191c45f8061051a1e343af805f0ed6176449e89f11c6a11bc2b880b901ce3d2417f89ed07f20ef2807c07f0102020c3ab875d1542018c62e8645099e17144fc85d90b3227c2804c36306de0ddc4f489e51f83) (q (ReplayFast.packedGroup 6 0x253c3b4422782ce04744fe845b12fa23741138315061611a43558e9c91bb281422d8763209e27b43b3893d16de2b4213ac6af0d29059e08e8d1513f9047613a8a0d023a1f1c0b347cf87162fea0b3c11d04ea28346b689f5198e28040b389e1178a279435087cf11b92f1608e81670efa2782552c1dd042523861f3879c823b09d4506811d0f8a2382445c88b07c127a62d3856c91c328243758a0511c21d9c49e8b6f010201fc04189e918a63d224f4ca0511c22f8c3b348e1940a09d4506864f154904765028275141a047434e8bc911c10476502811d141227a45e289e506e61dbc3758be3927a2dbc56889ed061a09d4506878708b625f43b14b258a962c925e2c6eb02ce27841c2830b0ece24f45b7816713c21e441e085e11fba27c24f4ca090dd6020403f80831e920f5c482c94f0ecd23f6005845c90fb0f5c7e18fce823b047450247e384560d62259c3850b4e03b46ef444d97762ef47de411d84ea283408e8cda86d70dcc3b7411d8cee09d450686330efe059c4f080a3013a1d9c49e893b177630545e289f10f2e1ba432c865b08ae047425984bb089a1b3c4f28ccf13d2043c622416782ce282413a8a0d010201fc041836b0baa25f44fc87e307ae3d223f1c78508b634da1b5c16714121bac79687e282cf1f8c55d894302ce280463b8a0506d621f2469c37d0eed21f65f18275141a059c50087e31576250c63b8a050efe24143f481bf0f36234c1e0842907f621f4040807f00c2017c0418f4907e223f40fc8c0913c923f622d832906620bf406a876313e2150c47e4c099f3e2f8e3f18abb1286059c5008275141a31dc3e38a0492fb020403f80830bc217544be89f08fc7059c500863104ea28345f18a090fc630243e38a050d3e36d2604ca090dd6399c4704b53885210bc16382f29283218417947e3823a2f8c50486eb1282059c50086310c9e028c04e80831a421f8c470869d16a619623f1cbe314121bac0b38a010c6209d450687c7140a1a7c3f1865897c725040b38bc584ea28343e2877f0f2e1ba45008bc5023a1694502869f15cd2f165e28275141a1f143bf87970dd2280431880a3013a35e425d8d2f140a115c6888658978b193c13a8a0d1a421f143bf87970dd2280431880a3013a020c34e8ae70cb204745a9c457202a12ca4a0c9f10d02059c500863116a628141ba869f0eda25145d88943121a31ec051809d178a2b9c32c811d08ae116425d84b30d9e11d44f28683128207c41218c6518112f1613a89c914192d4e13a8a0d18622c9e3658d7891c3193c5a947e3810201fc04185e10baa27c44fc854517c50dae13a8a0d0efe1f0c0b3811b08b60c2c1be8bc50ec61ddc3f18aef0da23c4c2d2801d06d5234e3e183630eee0dc465d47e38b0a2382226c9f50a5a11d4040807f010627d424a857b089a112c7f541678d6a059a1b5c1db1319059e1b5816704ea283408d864f0e362c9a1b5c8d302ce1f8c064836b13d2193c681823906160df44b64b2788b6028c04e80630d262f5c24285ad08e612ea1b5c16713e2035413a8a0d0c9e1f8c502836b13ca1af462c47e38c9e028c04e8063197e1ae44fa87e318aa12ea1b5c36b0d4a2c9a0b3c08100fe020c68e8a051a060dd411c823313ca1a940b38f49164f2c9c0fc863304ea283405180a10cb61ba438d903482cf09d4506864f08b601fc02f830b1a4222fc2a489751382039c1a887870f0a059c0634d218a8e118c8034d1d84ea331c5064bad8b9a2eb43b14cc78f8e331a681c45b04ea2834664c71b10a13216457845c989f1c643d382d117cd0e6e00f80f084eb0e6c62789f5190a09d262ac4b9088611ca627c575073609d43858c4f1a8e193c62a4c4f84ea0e6c38587a108b6020403f808313e233248218c4f06fa001c4f685e10ba228244fc870d0f0628043b186b90aa6316a664c8d31a41313e664857504ea0e6c38587a10c9e410c6278c558d723152627c07f0d96313c00f802102323c4a664c27507361c2c1c18d031402332450485e113e216a468e4d03873615d4051809d010619dc2d586cb1fae3f3425c4c85997e34821cdc27507363482599c2a1054e10ba54ec5ef1a31234614f82f287370e6c4fa82750e16116c785439b940a050c13a870b07361ad450280a301421d1c374811d088f18cc3ed439b88b61a7435288d084eb116c223869d153a27d413a8a050d4a1a7c0a189e51402340c11989e10b5a1a5c1ba839b08ea12643b58571127630545c54275888e2a744fa85fb0d3a020403f808304ea32147a48b3313e216943d2902912ba3e845044b33888e1a7454e89f504ea020c040807f190a3d24599838313c203542f08a090fc640a2642c37d16671ddc4b487c90d0332144f84275888e2a7434e864f00c2280435089e507021a046a3827513e2085c64687c919092a7634e864f00c22ccc54e8a051f72280435089e507021a0413a82169f732a7465f8a04953b1a7422d86a50d3e279454e8a0096671a74050809d16662814352869f13ca28041bc8c2296671a741be8b3e9353029c1954447888e10044f689a9140a1d9c49d8b2f1666416a5f3c6310cfd2cce040807f0106415c2fd8d269353111c20089ed16660c4c1fd845b1352024c040807f12e2020c5f389f10ec641644af88ff11aa21dc60b8fb9184203ec5c0835b1e920d8c1c1838113c2) (ReplayFast.packedGroup 6 0x8c3b0902d06ba307c0768fc1205140b6115902986e628aa80aca4314c228c42598a1ca00b0a9c802429d85460a72598cb3119f927a607089e8a027404c51786a314fd404e34f86a51461391654186a51469017e02f8e449df3017c77c4e0180be38026ddc05f1b753b3602f8ecc8023017c0084b3b80be2cea383c05f0e0d2b7e02f8ade956b017c55a49d980be27624dcc05f1371006602f8018802f017c00b401b80be006a70ec05f1c39265602f89949b07017c6c14d5380be354a49bc05f126d262602f89889303017c4c0404f80be013a56ac05f15a901be02f806e9feb14b47fa876aa00f1a7c0fd8ae7054e0ca27f7c6b50e3a3fae24486989fa7017c04080170036006402386989f9b18c434f8658995f0dfc6574fc18ec2151c2a483450406010a7dec0ed03063f743b0856c9f731dfc3c08a7c98bb18cc62e4fb7877e05fc0b24fb586fe3a627d4c3671f4d20e602f801b10713e86065832a9ab7017c30b86191ab53e763de8c5906c13e6e02f820d1f8a19c42788e449f172c7c81f4ee980be3ba2797c2bd05760d22422cf4d108a2b425ecc05f0f7a1eec5ec81af082e3cba7c0c05f0aa201bc26585c49e53017c00d8f289eaf017c00886fb1b29319602f835d0d2e319434a4f538a2e3cb62a585c49bab06bc6ea4e9b8f5632e45f34e9580be006400b801b119939ee37d879695ff1af457f4e67822a0d8271bc2051c11389e00f81189c4b1c9c3e04cfb834a33ea703c3570d3536d60d78db49bbf30fc38a88009b6b069c5b04da1890e163a60dc52d1835345620c8d149b3b1c843dd411382260212135c05f04d6013a6b6c2770dc1359e67e8c0715a1351e44f895d0f5934be15c83b69a4330fc42a82849a3b08ec34a4d15882e3d22688ce2515a1340e17284190101340652881f9144d33ee05f816299e3017c3df8c650f7533ae02f80171675336e2f08a6099b30fd42e24cc7845e0d62614c0d506ce324a0c0c1c1038606046144cbf830a0fe265dc381077e078c11e4ca580be006400d8017125d323e25b84b909de11ca643cef5144131960d58ad498b30b9c0404c55822e1642040c05f0101311602f861d1c3a006400b804500860d82002c31d000930c63778cfa937b0c5c4de4c0980be05f40374065805601920e4c02b03912f8e01f8fd2979b00ac64340058f4200125dcc03d1d351f9e1b687e695e7265c7134ab386ca40f2506c3651d29282637e8f9a940b10ec71b4a018c72323a4ccc75d133127f63508f5693eb1c7c6ce49e1807e3ea245fc64b1c0d1f963c38d6688b71e0c7c04435886a3ed220ec3131f6d04763228e7a8147017c00c8017003623a2050c41d013d019e05f8066813f017c00b801b0032267204eca3304662a1a041c05f1799020600c8ab280ff29945488c2114e1017e08e89fd0d82020c040807f013a3d2402f836906ce281445f89e080bf04744fe805f1412027c6808a04813f027c17e876b12762cbc02f8a0908b6028c050808100fe020c500874d0e8e1f143858a0d0f4a17ec2fa89f5027227e204fc7e500be282408e89fd08b6028c0508a010e9a19b43e28a0d0ed624f449d8bbd165e329404f47e5823a27f422d87e493cb17f40cc8ede8fcb2804337409f8106020403f809d1e9204744fe81ed0cd63224194405f80be1ba43f2811d13fa116c5f9409d813e3024502809d06e6279204ec09f06c604744fe80a1013a3f024f8c4750d0318e4341409f813e04744fe846f08b62804360866c813f027c34041438e36372a04fc11d13fa1b044f8830b08b6020403f8083013e27d466c81398f02368204fcc09140a15d418580a3013a020c04f837b0b5a050c25d84b9141a2bcc7e6409f93e228143b5893d168224ec60a852d023a27f4051809f013a2f8c6188207177215ec76f847501f612d47c58138986304744fe845b0ce23e2c1a24be393e204745f189fc98130c2c08e89fd1a2a0df44f8816f17c72f8c5fdc01d040e26325f1c45b010201fc04185e10ba228244fc8781206d2ee62fd8bb914192f2618c87629773020403f80830bde17c44fc8785205a2ee25e2c31308220d625d6cb0317b92e2e185810f06f60d72078c01d01e1280608e89fd0dd21bec5004a93861626346e8801d1e25280602f8a08936b007c0b1497d879e26d245fc11d13fa089e1c1816e80bf1f9408e89fd044e020403f808312fa3d2402f809313c101862ff8c0080bf01841bf811d13fa017c0308a93040a22fc0708a009527018408e89fd014202741bf8f9c9403027c04e8cf093db03b41c2834492fb04744fe846f023a27f4030820d08b63fba02fc11d13fa11a4030845b00be08347f7405f823a27f423485470ae215a400f805f12e525c65d38c3c82cf0f3c3c84093987a24f45b78aae80c71e1c3b14061823a27f422d808100fe020c03189e501261a744b88a0102ce2814675846f2026122c2d38475090a27d44f084cf1ea624ec60a8b8b0baa15c44fc8bad00fe018404180630f0a1e243138a930b8d25c608e89fd0d46089e68a8a04812727940b38a05044e28044be8092929f24ec46ecb2f172d024e22d88dd0ec61d9c049808100fe25c4041893d128624ec5b7890d165e1e442f285e70baa27e43c28789141a27b463483d10c721c3410f867d0f4a3eb43d348dd810201fc0418313061627b47a4836d079e))) (q (q (ReplayFast.packedGroup 6 0x43467548919122102a864c6430d621a52732c1471cc941ee245907a9c0f187470350c789161a62855c77f20cf1f145be4e078c360202622c64320cd1ec6083838c8d0f0c5c18a8228855f06a418983bf1baa0abc146448d891a187430d86870f6a1ec46f38c450ebe027a6f3c61d0c362f6411d8de70ebe0c54857869a9bcf08ec1b090ab0b1a22fa5ecc317002e08ec7334687891a186c30e8687022a0c5c00b8af1882e3e72343c48d0c36187438d87bd17b2104420b8d1521760db474a8de7013e3f4c321869d11ca2bc44ad448d8d0e123438d87ba8d0f007484c8687082e10648474687a1320c5c3e086911ccd123624687c11c4a41cc6c690af0b2e38743b0804506c1123620b84190f66379c847868701121924703848c8d0f2cec34350c5862a0212861ceeb143943061df82df06c1236e3bf872311b542fe23185689b4316646d050bd845e0d8285dc4170832006a5acc6bd16b142ce1bf90b2a1731af47f5426d8d7a09b2856d0990c3a42b285bc31504563c6a246c01b091a387285ac41902220d827f5c7251fd50e4e35e823309162bfc6598ab10d321d748559073072542ce20c90b182160d7a811c71b204542be2488046a0e7045c83950ada132186c00b50ab9e360d847339073210242940214f1b88323c6a854c3d70851427e2498d83081a103c343509ba136427a853cc590d2d2a863218aa0a14b124434d50a39616428608a908093a334642cc851113a1427e0d7851d05d2427600b801b1251426e28e81af05d2006284cc1150a9e165a84bc71d0e3e33aa15bc74b0e860adc17d5095907e1fe2849c61d022e10640458d8d0d2238742cb854f010935b66b683b6a1230c2c1bc8d8ea11f12442498017008d379e11c864b00321c946f340238036005c00c80228d0f3f4c04f86870eba165a846c23b156a165a845c0a70209368e3c28da2a1131c8c3908b3aa10f013c25c508586160de4663508388e215a2840c64b0c92010a83fc98d01e601a4109507d8d2a08ec050507b8d7a1a6283cc23b082e38943ab8694a0ef081c1a250758476105c1ac50738e4a1c9c6754e1d9c3a15342cb507188221e1c3e0506d85ee1d1a834c311061e24a2793c7151e4d402e296900b0ecd41763f287bd0e4233aa82dc3e711c20d0c0748988a03f08cc1ae4e178e821ce415f417787ae22644a9895f203e10a455782a11aea05dc70b505997860ca2827c3830702013a368c6d10b4a40b61c0877a9c670de4185805e9c1716945934ddf87820f0c5d08a529a3f08143384c2f8e1a347c6344b7d8f361e5c54cc701002106c62a181b120b229c2328c1ad035e363214cc417003106c62a18ddf14d6151414c8a4d0a92151c011875903621c044c48651147a0044834879b04061f147108a2b14e61a942a046518a86377c53581b10c661c0c3748299149a15242a380230a560bfc6178a990d4a19445158b7d1c1530be52683c306d218cc2958e330ca207b46178c4a8ca329341e182ff0ec214ac3ae81eb04ee0a3c70482e1205a29cc200865111060e7a816c75911b538ce17f8ec90ed228ac49e822d1c6506c62a187591bbe29ac2a28a69053229342a4854700461d8429588750f3a29cc1e0840116be257c4b28877174e1fa432a8a2b1c16194451e81b106c60dd41a280ed142d06c62008cad0852285c0d884b28ca32e9c43b82ff06d2312c328886a9c1707b41018c4b1479377e2a18299149a15242a380231bbe081410386fb10ea001a6efc543053229344dc8a3d0eba1bec43a866f14e61b0c00249b993720fb41f78e0a93731d6483487070f390a662a1854514d227cc4e1898b205a24f449d8b6f165e0a64535905b14e641b41e089b907f60ea43d38b9f0f5241743058a710f22139c2ee86f31bbd26e6816893d12762cbc2a1829914d6416c539906d0782250c4868b6f0a92151c01189f313161d843ac875d137205b41f5817f14e20efc3c881dd0dd2139c3378ec50de61a743618a6d0fa628ac3868c6914022bec3d2821f13c126e6816893b165e150c14c8a6b20b6151453485490a8e008c4dc905d209d26e63ae81dd051226e2836c54314e641b41fd8f7d0f5141be2068018a0db150c2a28a690a92151c01187610eb20edc0ee904f0df64192835c5ef0a321e9434d870d14d941a63b080ef068d419e35780a0a0cb1d643ae867308e2418e3ce906187d60fa4037505f897e2ae2705c75d00de21463838e0a8533150c82d8a730a8a29a4428902d12762cbc49e87f716de27cc4e1898b0a921d843ac905d14e231ac1e083bd076e069c1fd81650f4e2e7c3d4816d0c1618cc37587150bb616c440086e5053230fa82ec54314e6151453485490a8e008c3b087591c422d7c3d283fb076e0efc1f581650e1a06946c68a6ca0b7150c82d904314e1416e2a190598a8a415e2ea8a6890a3150c2a28a6910a2413e2ea8a7090a3150c4288a7320871f146dd503788222f143e0836106fe2752428d02d12762cbc81b875d0e16150c2a485470046078c386885114d940f66238346a06f1e847be87a495b318cc63586eb15b12a662a1903714da1a742a4854700461d740ed822d14561a9454c8a6aa05b40b43b550378d3a150c2a4854700461d74351869f145629ac1028a98a06b1d643ae87250f82146434d502d8a8640b41b48a3ca05b0d8c2a185490a8e) (ReplayFast.packedGroup 6 0x337a89fca55148a0bfc1d050e5949a001451e4f2381c6031a71ccf2312ed054e3608152925b0bfc4964d6f8c7238e457d4b0f94ce29645398a8b14922a3c17f8369136318e47fa43b1961e260a0a9c9b10a8a43943c481531eca05848a485c507561e741d88d6f0d3a1e2420684110a8a44fc3b18449135a166c4d2513f88ae44fc23189aca27f17bc1fd8611010633ac89f835ca293355c2228088a28f0e847ad8caca27f0d8c6fc51359a0228e2883d10721cd44a6308801b002e2692883c7a912be23fc5d38767220d439687289b11ade054c20d9129011e189c24d846315ea04540434f179e2e388a6b7c08d1add44a64d88545011e022c6ab85c7224f447c88d50e593621e147b281a7223e151488d49b182a60fd44d88789224e439489487b50f3a0eac89a85510b9944f65428633207544d61fa84ab226a152c2a989aca26b1e242e68161134a26b2894c7890f2d449e0a989b10d9610441fd84570d3a44f43c483f508ae1a7455f85c50aa224bc495912191ca1d9c881cac51be937e68948df90f52257c5d38769220d26c61fa912702a6448489f910308360fd48939145136244d42e3510387ea449c20d83f5228a26c488151458c2e17148a1c5510aa60222881d1030036005c65291418bc224c289fd121227e1e140d3841a9363006c00b89b108e544fe3c2912107ea35ec2e3513d8bde439c3d4895f174e1d9c89dca6322731784546513791e61e7289ac7b50f2d448689081532269447e05c911ea26b44ac20b808b011e0fd42e2862709560fd42e6849b0b2602fc1aa804308921d8a899c95515a144c63da87caa25715442a980869ae71e043c28d73224b2a446fe8df9154e2b42890c6cb224137e66fc8a90a2430ba416d87810f0a12a467343f78eb6414a1d4c06b00da0fda0a9c153075235bc8374b9187ae29020a9c3a902a635bc00c846f172135be0d781a722652e46365815301160b9417084ab224a00741d48d57224244d4895854508ae44c434e83fb03da17bc7288b9107f635bc54251258a8a00748988757224944862a291210b8d3c5e7458f16a26b0ba424d88bea26315b488f8f64a2570ea414c41538752054c89586470cd244c400c815f035e44ce6ab85c6a2630c64172912f851607aa896c413082a0062895c15307520fd489581af20dd438e5488a8521c63d9a895c5c702be41ba886c65514553d9e32a8a3682a7008400e81530eae1d74331847307ea01ac7b385c482a70ea489586691aae44340a981af0032020c170831503d5054e2e381530032020c17081eb0ec21d6c2e2512b875212a4010847307ea449c035801d02c6171c14c912b0b9a152c313512b80320ba416d912a9adf35bc32e4bff97fe2a3a895c7810d96339a6b7c78111f62aec59789550f5235cc6b78a90a25323ec55d8b2f12861ea43b48a8ea21b4434893c1af034e171e2e387590b95443600c8083221a0b84892c75b03d5443600e80190106058c17085cd0ec207aa14cc41905310ea61d4910d22470234047841aa24315b488fc17d02c544760038a56a21b44342a283a9011a00743c28c3702c605f488dc4ab0ad9259e17f8966802b00543b351198c72298288bc54b0b1d44566178a60a22729342968a4aa22312ac24d858ea21b1b041d4808f011a008400e847307ea01ac0b191030835442e2f08a5ea2071e1430b85caa2031e1488643a98f120c641d4854515921b2c3678789075230dc1d5910308221844288851d2201441e5408df5151944063ce808f08ae1a7487f806d0d6a4402881c3a90f1230dc1d5841102b2151434e85c50992145c28686b50d9e01bc22b8da122031e741fd87cb0e920acc8738bff22022ffc1d9893d12762eec597910315f62a22881c7a71bea13ba880cef906c644043b74bff95022a1c5468afb17fe37d2880c93b165e2bec87987a8a1cf2a3c548876721c72b146fc4b919ca24444277901b1df513be3868a7e87531b2c36083a8876738a43b743a98f12023c01084570d3a11cc1fa806d09de1ad436791030eba44341d9851d0752086447090fe8753147404791010bde394418c83fb075207ac10d90ff11c240ec5c88767185e2a1a81dd10714910ece010878907ea443434e845708e601ac03684ef0d6a1b3c881875d1ca20fec87385cb21c60ecc1d5870b207607b488591118f4e257c47f8ba70cba1d9c540503b9ca20c6400e83fb21f607ac10d90fd2076243433f910f99b62a2287ed0fd1521443630b872121c5440e3c485cd0b8a0eac30b851d2205442e5479109a0362a12882ca871462441453f5107951e28dc542910583f2406a881c08f22031e7487fc2fb19cd43f65478a37150a37f43f38a48a1f70d041a3837b01e543e61c38340a1ef2a442fd8a70a1eb17ec53550f38bf629b2728c6331ca143c65488c2f151133a63c48ce8a1df17ec53750ed98561ea2875c64b0ec543a6319901aa1cf1e2487284c920c543963c485cb07561e72871c5c50a8a11cc277849b0a3d43860d88a94a1bf24c47c888eea1bb06ac0d283bea1b707e41b2825496571a7c5f38b2b0ed143663608bf2957f154c55f50d7843e4356388867ea13b006484e502b861a40aa7b2c545186e3d925a7c57101922d3c195446188c212d42748454a1a71b0c7cd50d1860e1faa867c75f068943360d8859d1fc5432e2c785910926)) (q (ReplayFast.packedGroup 6 0x12be3c488e11e1211cc817806d00d6473c3c488e1095e172c3ae91910b89172e3c488e1095e1f2c22b91d11e120c3470485cb21f5382600c912f1c120b643a445cb87821e2404790ff0e1614742e583af03d6086c64a8a8d146a2a241b98b2aa20319a40a9813b23921a7422b878911c23c248178e512202465c8e981ed0e8247328e9d1d1203644ea8e6c019061a47328e8d10b150540be8178930a39f0c343c48213209607741db833706b1473611a912fa25e00628e5c3731d4d19a609d815323923c24334830d0f1211b47748c8302b243ea8e4c30d0f1213ac1fa8ee90cd20edc641914f02c230241449148a38f308453649dd811e27728e2c23b06b1470e8c78f12a383412c1d483409eb315144de8f591ec946fe046911e82771b2c09d51bd933a29c28ddc5e11511150652b8a9114e228d42fd8540a3730f241eb8a38a36f042c67546878d0e1d8a8dac199155104ae1ac812b06c146ce49d8b2f0f4a1c3488751afa35e1ea28d8c08119d60d7a8d7c70d230946b605f804296b7152c5ad51ab94ae46a62f08a4aa34b06b48d251a7a1de2a3a8d2c1a50b8d3a467488a66a2d333f48b44b4396860d840d685caa34710048d0c5fb1499467e1b48a48a33b0c2c1bc8340a3371e142e485cd0c2e355a8ccc5e11475465e30c878502a6319a8cacb0d12fd04ee360813aa12b1e14633499d8bc2296a331c6630ec522fe84a81fc802b05e400a409f813e22fc4ce4ac395861da28c7c0b700852e0e5388a65148e2e0c510518d840207aa8c5c15d0109431618b90c4a3071f0488acd7d0b893f7e10483409bf337e45ff4c278956309a7aac30f21d535f628b8d56984f1e147aa8f650ada186488f4b43834a05741b081e301091ec61b083590f62010a59dce291d4d26f62e291930b9925d600b8b3b06c11a2e67d83608277054c22b869d0d1604ec29587590ec215142a5855308e612a41fa806b09ae1ad43678e5112ea1e741e08d7d137a171c2f78c271686086c742c76106c20d641bd8c2c984f282c4ed8a8514b22a3c5458a3714ce29cc7b39109127a24ec44f85e3182a0c1c8c18064937b058c67d8189010a071c1b0835b04360d8c1bd89bd16872d0c5438a6f0bf630ba5a1c767128624346348a3114a643cc2a049bd9416268c5428a8f1516299c5398a23165635dc00a896b019a0b545f1497580da01ac4ba90e30bde39444d68447137a0d6c1ac821b184e4454064918f15022a343758b4292eb172c0b184af811a022c39490fe827725d48bf84ab0d6a1a2c367849b095e054c34e87811d0a0fd42e6847300d637ec05c801d035233ec2f7918b0b26189c047823d06be0d8c3ce8fdf0782463409d8a55143e388c7458cac9d0b1e047b28e85232706a488f518d8bde1e0422b847307ea01ac26b85cd035233ec2c9862709ea1d9c49d8b2f0f521e948c3870d21d227fc4e7899714c228c452981f70bc639ca8c5ca590f02001c3ce801107de13ac2e68cd11bf5460e23d857aa2ff1e048c1517d9bf20d8c1a48e289bf337e43b49187127a24ec5dd8b2f1bea3dac3d247f5965e1fd2743c23b06c125d68be868b02a61a748c684ab093612a435a86cf0bde115c8c99195137a25d47f18446937b462c5ff497588ae26f48bf844712ea26b44ea835f03b60d140778dfb1ec926f630886150b2626f46758e871349462e1b18769127a24ec5dd8b2f0f4a462c277519588ae438e8718a8ea32711cc1fa85cd00d601b467d81a90b264646313808f0a3a43fa8c6c68b22fa1a7435a918c992b32546fa518f8ece005449e852d177629ac6fa8a70a31b17bc22b8d7317fe1d9c49e893b17762cbc3d487a5230e462e3868df51511462652891350c6619728c3c40114a146162008a52a2fb45f48c1cf5519b145f6367868b22221a7422b8d730eb6054c25586b522fa111a8c0c40114ad45f622b8bff22fa15b47f180ef01ce1d9c49d8b2f2302295c7f28a88a303115c8c18d57011a04648c051838b8e33ec8c0c361043646025ffca5508022ffa8c0c93d12862eec4868df518d229fa8bec45708e60fd403585c719f60d841ad821b06c645f45418a89151a1c34595468b82a6115c34e87850d1615142a58c6710ea1ad43679127225639443b08e87046a0d848be8c2d15062a3451a837b2305455e0fc8a46a24f185c30c91569eab17147aa91268d17054c3c286b518ce186430b87410d9e115c34e918111b6356c00c8081002e3ca467588e506c243a4185868a8e8319340f4801903ce1c8c3de874105d5460e52381f922b546063c2869d08ae1d8c8bfd153062a0c5c4958087010a4484497517da21644ce3758df51576250c899876714a945ee0fc90e8a2e70c348b94d41889215446a051798ec60c6c18c89a4a2ef18cc535517595f643ca8b9c319042945c6309916f15aa1eea8b7c613222d453e186914ea2db0c343b1516b835633aa8b4c8691499459e0038a58a2cb29942968a70a2c7299c57d8a60969b0de45a651619496299c0028a3aa2bf0dec1a0515d86f62d328add01b150545660d581a7010a0c5c0634447800e294452b8a55226a1bac2235157994a356c890c01b0032005c890515599a2058a8a9c315062e02228a8c3550ec5453e7748346a253152c89451278a8a449c2e4514d8f122afc8a485c4a297005c28a8f098f12154c7844cdf8622) (ReplayFast.packedGroup 6 0x278c514880100fa31ec61f884901ae00941114d9398620b442828f1108021f9c0fc8d929c130ecc49d8b2f15f60fec4a1890d140211d4634821b0e1a2cec2f78e511c12461c88b831306b216841c648a78ed224ec5978943121a3a9c33e87a713c210cc453845c9adb3a9c6b6867ca3231c34484895d14021e946b6c4750bde35b2461cbbb16de30c46fa8c5d18d60c8c4614e098e1a264c4fd8a2f1482297c535836d0ece3fd42968ea7128624ec1818b8f0c1e24346348a0108f62ee2666c1f918b90fde3608e510d3a16bc66683b3127a250c5dd87f7121a0fdc5038a891506460451a8e091ed6291c6348a0122060e3c2018c310fce14146c9c9e10cba1bb442b88a108663f242638ace87ef0fdc34e86c1076624ec5978943121a24f45b78c530e1a280459d84750bde35b46c9878922d1364e2f78545088e43d26b6c599222d111e3fb8d9315b90fde34e86c1076624ec597893d16de314c3868cfd0d821a741d9893d16de2eec6298ccd07ee111c3c49187226a31721fbcbbb05fa0c4c71a83f70ab2292a223c69d0d820ecc49e8b6f128624346298c6904361c3459d87f7199a0fec728835906c20e34087844721ea31ac3758d6c98a7290c6298a7ea2fb045424180469c6738cc1d4919ca2f70dcc1ba8a0ea2e71c34529515781ce400a89bccfd149544ce4908960952f169c54b5127820e010a892c63b0cf92a5e2a28a968947165c2518590a2231514883c0ef0ae144161e782ff073d43f63fb86dea1cf133c784506f82b20fe2777c6171b39385e207906e9bf70c641df82eb02be00626fcc5510b9217140ac84cb00dd364e25e85c49adb0f046b64d7384ee0eda4b9c5450ae225cc2b44839802e20e2697cd2f0421348e84c8d229a83133400d4d2397fe165a666ce29076624ec5d38b2f1999339e64183bd05c20a32666c7a713562bec4ff89cf132e05dc544415383ca054a5ffc6450c8e010a5a1ca01150d19a65438a3315023334522454187ae29120a9c15304790afe8a7830d055a19a20a9c2df057d04ee365813b088a15440a985c50f021e14010914d08ae1a7436091110d9e439c2a08a55151a2a0487786eb1a2115063b38541127a2eec1fb91071bea43d23a4c75b06f20d0a1fbd1871bea4602129c38d06b5054e09d84450aa2007c3a481530f0217347b4913682a704ec3a48b430eb61e1423285ef02a6115c34e86b50d9e35cc2e58bff1bf224ac129836312be25741ac88ff16de086c1fb90f096872d0c09d8551088a184c3a4801f0b9a37ec0b6843108ae1a7423284630d6a1b3c72891d323a200ac8998a5713ae281c5468a65146a29c40fb81f106e6177c61f8ab7060e3fd25a1c13b0e92111423285510b9a007c6fd80691ed223cc4de85ef0042115c34e86b50d9e2d0c109917d17fd2d0e8928a58925746bc3d248f9947607e451446638cc6385a15fc2d9057d1d266a0813a8cd33ba41db4663a2e60eda255c22f05d512a6288851d0e910fa63e387e482771b2c367813a843306f45a9413b843204ec3c483e90d6a19a436084ab0d3a1e742f78457078244f41298a4514662a043318a8684a70ecc49e8bbb1ca22cec2e589ab0cba07e412042198d9e19a436084ab02761e2410c83e91d7e17340ac85ef0d6a094c18c8e5102a6115c34e90fd09520edc144806f08d6474c8e891b322061d9c474c5e114c512a672890fd0bde115c1e085cb11d2325454643e98cd204ec129831904321e240a985c511f212a46be8289076e0fa415a8ce691d30ecc49e8bbb1ca2172c6fa91030cb919a609d821904a61b0425581530d3a23a443a919b02b20c643c48457224e1c8c14583b707f20bd433448e9827608643c481532305094e35a82190276054c34e914d0bde3afc784892b11d2094c5a18d2312512d0e09d82190d82453475f8f09010e115c34e8875224d23e63c485c50b9213ac0ac806e84a7010c02282528a3f43a45b386eb2205126e28c851d0d3508de18c864b225e08dc00c42198d96154c2a2876102761e24255815308ae1a74360847309520fd424d806d0d6a455c3cb879d078221d43678731043223e428f815f077e078c5a1451f8a96147c728903b14662a045228a87234e198e0fc83650e1a36b46c9451f9ca2152c81d876712762cbc28f8a3d135621a228fc54b0ece250c486893b1ca21d84295875d0f124414777851f0b820efc0f184250cc53bbe3b0875d1dde44ba47cc92b11f223948bd88cea2af1b0435a854509561b3c29584570d3a39448e891d3220637d447d87eb23320c8c64a5103a2ae28d287fca8d150229141eb8c94a0d71fdc37046638bde2cbc60a857d20d629ca257c1bf143912ae25590ff0d7212bc2a2856d02761e240a980ef0cc60c342358ee900de0edc3b182890c99198e1868662a1ff12ac87f510188e2453a87fc13b0f122384257854502a61a742b680ef01ce43fc69c830d0f12115c2358ee900de0edc6418289050e057c495892f0112448287fc4af0a8a15b407380ef02761e24470815308ae1a74237846b061a3ba403783b7051224ac472892f11d2440c63b44af8d9612ba334c23505d512be35a866902761e2447084a902a64724784830d08ae1a74367902f220212bc2a585c51ed217bc308801905160edc1e090e30b963254704ca8d146a2a2438691ca8b972a0451784ef2395)))) (q (q (ReplayFast.packedGroup 6 0x3d9a7cacc3912110b8617083b89de70bfc3f54eb18f02332e3cd87971312354c0bf8f65200532e60fc836d1f2a30e65dd8bbd1d62227a09cc6cf02712e3663f831b0ec52db60a2892c96870f0c1b484268fc70c543f148279c4628e2334c3270ac115de6188aa707b90f8e1f18209061a0d02282c6f71de5087e04484ce82731b0409c8a87150228cc10f86e90e7215dc3c087010e1a14143d2895f11fe333c52280110f3514162bb821f0e7204e4360869d0bde36ec28288270a8a45fa10fc13914662a1c360869d027615dc3c0870d0cd2295441387a512ca1fa410f85450f3a15a41e085a7143e0dc4656421f950e1c343d2895f196a2d0c47f8a33185e087410f8a551502298c63d8a630e1a1e944b188f712be23544b08a0313a6266c5c682a90bc630fc3ee87f91a52205458083070faa116423c856118820362413c5051e6e469a282ca5514662a045318a870e1a18c450189d3133633f44af896112ca23fc43b8cb505521fa463d895b168631a486b8a450a0a086c8d3860117162aa450f87d306e20f1c656466982722a1c38685770f0204ec51986c1150219a44708f37148a43bc0fc83650f4a2db4665466982722a1c386857714661b0434e8827185e1e9410e895f11fe21dc5318a8118f628cc50189d3133632e4522866903f20d9461884590bc630fc2af8c38904f17bc360813914c62a1c2bb8a810c6228cc50189d313361a7465c8a4503f20d948d3854b094603ec0878a1f01aa30a4411882710422eec5de890d165e19a465e80251686435c57d845906063ffa65cc78111c115de09c86c115022a3489d85450b5e1a742bb85ef0dd62a1c3868d6714aa1e24223919121dd15de543870d1406266c2bb87a519722d0a1fbc40307ed310602e87d311963102823c71708fa19f2620caa90a463102794cb7308b93b0e207840d10713af64fe8aa70e6538262a2911101de446a6fdc097013210b26b9c00714a135b600b8f289a4f13e433e4cc18a5213ca648c0110f3931e62ff86011552179c3e94c2b843e1c645f34b8998f229925b0c4e70cb12a964a387e907b63f82453cbbb0dea138c7e6488d807e00f434148358d3a115c660813a8b971f4c4458ebd15510ab61568aa487ef17ac82343918f1237ea09cc3f70d821a741c88a3114fe04e444685cb151220d43d4895f174e1952446c93d0ca9172e4cb89cf13fe2eec5b78c5d1bea31ac0fb84e302f630ac61f87a50f521014793413994fe265c4e789ff1ca21a742d78767127a24ec5dd85cb165e2a2441a87a7173e1c545c48a6121e6180409c8aa903e2196c3778eb88273394453f8767127a24ec597883514c20c2c3d38715177617bc2a58139111a31fc32d88a703da14cc44f830714a60f9c87d815916c12e263c08b7d0e7204ec79b90f2914f2e7c4cb89cf13fe2d9c22c87d50c022012446c7a70e2a2e7c4cb89cf13fe1bbc3008ca6906b1e041fd9185126a05644c488e08b971bac4cb89ff17762dbc3fb8c5d1bea31ac15181f109c605ec3fe805d10b6230421e8add0dca1c541e48284887b14047fd439187ee1b04728869d0e1a172c1c8843d1a4d15de3d2895d0fee2dbc4af88ff18ba37d46358add09c60a8c0bd84ff17123fea21ec9e3136610f41ba8a0f0ece250c4868c6904362e2c2fd8a2a887b1c343b48b2b127a250c49d890d165e280457d85050806066c03e8805109222cc111843d03a6227a1c8ce5106e60e421f0cbbb16de414a1c8c70d063a16bc3b48b2b1d4e24f44a1893b128a251c5bf890d165e2ec43f48a0107221e342bb805300a2025c02a809501323bb4217830b19fa07b41e083e113d640ac1a0888d01920dec0948c908aef2bec0cd85050fee087410f803d0e1a27844028857116633f421e8577113d0e463b4893b165e2bec4a1890d140224f44a387e90e1a2cac10e821f1d4e0c746b688a70a8a17bc2d78391140e33f4223878913d50e460cd85050fee2dbc01e89e1100a215c459843d113e0e442bbc83500b60a14761443d8a0a15dc21e847e9adb2bec0cd850517762c8c10e821f0e1a31ec1fd87f7007a0c742d78d6d1552025c04c8a07085e0c2c67e86eb078227ac37087891ae535b63fb8b6f007a3b8c44f883507230e3c1c88c6b230120d645088571069229e3b4893d17761c3453289ef1bea138c45345cb8e1a0fdc3608e510d3a16bc4fd8a2f1ada172c1b98769127a250c49d87f7121a2cbc50090d715f614141fd89e1230e228422d82770dce137421d84c69adb1b04517870d1ca21a748e883730ed23a9c4a1890d1ada43d26c9c5e1150530e661c832c96770f5421443f78d820fdc728869d167628c45218a7f0fce07e41b686e90dde1da409d893d177a332c5308a4314620db453f81f91b25332e3c090030f3a03246654d938ed224ec597893d177a2eec4cb89cf13fe38243898d930f52101473a80d707aa0cc26c9c7130e2a18046c94e098ed224ec5978ea70f4e066c20185ff1b27265c4e789ff194d2cee38683f70d821a7459d85ef1b26151456f8b610e7204ec2b490030b4e362a6c9c3b312862434634893b165e2bec168870d16762804282803d16fe24f43fb8bbd177638a472885af1c122c8c6c989e7144a28ec4f08e11080231ec42b88a11dc6227c41ac8350016131c36f86e70dde3f226c9c2d10336141401e8c311b26) (q (ReplayFast.packedGroup 6 0x54e71486130bde054c4cf8a07148e29c451a910318621f9c8ad86ed16e61174457805d12eb0f540bc833082a70c4c30c86170f0a31ac62e83c103da0ee420e85c302b213cc0378153050e25d241ac1390e6241c439547bb98ba178447c472b827239b43dd86cf0e5617bc30b86190c261a743b3893d177a1e146658e51106a38a454c8e290ece251447b8e5d127a2ef45a08bbb14a2260c4dd8a4d1496289c51c918918f600c62af8030953332e417f8a9914be3fd45354a999c522a6265ccf49184f105c46d4a9985fe309c7fa8a98984f0bfc52d8cb914552a664ad8a288e5704e4736872b0f75128e3c2854b21a2128c7778c670e4645aa41ac87515324112395cd070e5621d23ddce6d1ca204e43c2869d0f761d9c49e894312762dbc4868c15232e267c4eb8a0715122a0c52b8a65106a46f429686cf160a28d486b82a91dde329c0c48ca515e31c8c4fec4170f7920d63c2854b0c2643446338eef0e46442465247bb9cda394409c87850d3a151488d89fd1506295c3b3893d17762ef441a86cf146a256c7778a47152e0c2c3b18c7f0f7618644ea8af119491eee3dd8c6717df1c8c20c8ca493fb1a743b386cf184e17bc09c8e6d22361514728869d127a250c4a28bbb16de243447b8eb71f0239745f7869d13f9309e09c8545184e464288dc5450f0a184c63391090b3245c2884c6130356128a736ce5102721a743e291090bde184c88d8767127a250c49d894517762dbc60a88f7232e46f472e899f13ae2a245418a5714ca14b45c485e30fd615ec3678305060e11ec51a87d51cd9446e09c91090f6a186430b87c50e7204ec3c2854518e624f45b7913d223645fe18587630ae21d0422989bca237295c5418bbd223544f609c91090c2617bc39c813b1ca21a7475b86cf152e1d9c49e8943128a2eec48688f71cba27f45f7c99314fe294450d8ad10de6349a4fece5d17de260c5298a27142627f46934eb79ca21a7436783b31c5224f449d8bbd182a44f44c989fb139628bc5288a6b14823adc1e18c4b0bce179417f832b03de30fc44f8f2b0a6944f65f78bbb1bea00b451c89eb1185442609c87c51ca21e1434e913d18e624f44a1893b128a251c5dd8b6f121a305447b87e9232e267c4eb8a0715122a0c52b8a6518f644248de852d160a319c1fd86cf146a0dcc86b82a91fce329c3e985fd0372231c7a1510982721f1489e8c73127a2dbc8cb869d17762a0c53289451762442472887850a96172463384a3034e03ec05f911f11e61b3c51a810f069e0dcc5108349037e07b4091855f0cb944f688481390e7204ec3c29111184a455c8bf8162a21304e43e287390276442449e8b6f177a464489e9197a3562fbc8854b4f94ae291c1e1836905fe2d3a8c8c785184a400c88f917f834e319a89eca8314ae446e523895b0d9e28d2884c69d0d9e0eca704ce0900dd43463c286130f7541a620a912d0036005c49841098212010a81dc9bd20053ffe44e8afa9d53058404444fd8b4e15a223cc36914851106104919c82731b3c09c86c1151e11e47ff8a370f0217bc5428a8b0c62276c505869d06e61da449e8943127625144a38bbb121a30545d888f70fd220d422085570a8a15c48228f370ad203241e08a730b4e288c0df896b12963d8c3168129024606641638249048a197433f8b7309fa3aa422e44418d8204e45428a8b0c622a3c51b83730d3a3ffc3b4893d177620d45de878114ce40ec52c916712b641141e0801118f611043808529097a13ca81dc1390d82299c2f18a8b20d22a3c5428a370c6229243f3869d207613941b98769127a2ef45dd89a3141630c489e87f8a0d33ffc3c0911a9fff1b3c3608139146e2a4423c85ef150a2a2c3188a8f1346282c34e8fff1ece0dcc47a893d12862eec5de890d106a27f467f85451a4e288c54b85a714920f5c0fc8331019215aa693c1bf0bca179c31687d3118e148c27e8d269f03169c7f14db59a52434455b4d2188ea2faa23cc1390d822a148c8917f14b20f04547847914923b243678a3688f304e4690919122fe1e0400883ed07de1c047c0813b20d211e42a28c25200633ec88f83391b6a0d6a23cd1911a42004409c86c1151645fc380813b0f021e5c39f84f3097a135c18e8a5907822a3c220c69d14ce1d9c4a387e91286243449e8b41150a18c44ed89a314161b3c51b83730552435c2f18eb9187e1fe44099197221207c46948561113e0c1c03280d9088206fc23c842907fe2aa28cbc4590ab2227c1838305156d45fe8c88d2102721b048bf8d2123220fac3c08abf20c21c0409d83e712e545fe54783e7233e45fa8c8cd210f0241128bfca490d3a2a145478769127a2eec6188bbd1346282c5338c7b0bc61fe4367913d94922a144ed89a3146e44f40fc84590abe240419683030fa9446e47087391b7534867ff895302722a443608a851a422fbc52c50fb80120c140e590ef873e438e1d283ff029d348636081391ffe254c5488dfd0f2205ec1ec8789071e247c5428a8b0c622a3c4d18a0b0d3a438c2a285c5097a2b7437287db0bca1c440e58d20a1c72a441c789a314161a742d78a670bd230fc42a88b90d9e2a143188a8f146e3d9c8718943121a435a871ca910bd237f45428631151e3d9c871893d08b2156471a87db039a0a1437086e50e1e131a7ffc6c102722a145478ba70d9e) (ReplayFast.packedGroup 6 0x2cfa239c4a70e9909ae05687c91f8639043e487810f2e2b7c3cd89890e0215440bf877708e6171c22888d90a26143413584b4a2e33bcc4394b3f8f0239ea056cb3f06fa02b288dcecd19b617845258a15079210040df8ffe815b02b42cf8fc30eea2cfc3e3911b14ae29945238a91223a46048b8511b967e0e0485dcecd223600148d44ecd9a8a299a59fc0ad1be22cfa6e1ca4b14c228545338dbd0792100467e81bf1ffe25941b887e9145210ac1068dc29a8b17845484c11841a467229ac53b0a692fee1038ecc815b304485d8a9114ae43dc711895f182e01fc07d80ad167e3f0c1be830b044e2e04577898d17f62e248e58ff2815b30445328a710a5a2a244eb899f14ae16bc52382ff21762a4487b91811c46257c4ae8c1710d622042f1807f0c7618f449680ad1a8942ee608878515a61f1c390874080f70f2452d8a67147610042fd85e70bca01ec5ee8d1105362574440910498233f0c59f90bb239217846088a4b1e2e0df4185898d1712472e7cd87570b9147268d590bb1f86001c8da85ab07161dea46bc953129a2cbc7c28e9111ad46d62f091b394b6299c51d8a1508023dc48d7ce8b17b9466e1c4816ea323106474a50bb8f0a1f1c3df8ad30e421c8c14c90bb0832005c8a04c1f9ca2227a59fcb3f0f0a1f1c7778ad30e822cfc3e38fc30eee0df459f87850f8e1efc569870b1ca2307c8cb51898832008a60fc3fb0f0a17844a68b1712aa24845258a3b15ba24b477984bd028a14ac2e74add95ba297a59fd10f167e307c52b8a65152246041be8a47223a45c677a838b14412cfe8b8910f167e307c52b8a6515062a4453890f7148e18c48bfc52d22b7388c724895c967f443c7e18b3f22b52e260798343068a0ea45c451719f862cfa8adc5af183e295c4cf89d7140e29945418a9114e243dc8c086310a5a388c4af895d182e21ac44085df00fe15ec18283070bc603ec23d847d17022bbc3ec87d505ca20cc3fc841b1e820f140c483a304f6201260fc5e11ea501ee4c389ef00ba232c3fe886714ce46f42fd8e2312ca1fa44b188f7080216ac78b8a15047e06fc316842b0a4601ec179498d8616154c2a88c1f1f3a2632079c0b902fa03ca8a9c6a118b9321e5489181190d3c5e5328a671452296c78b8a14a27b1e043e48b7ca237001c51c510994ae29945488a21148e43468c08ef4a12b0c3c5fd505da31e25b228fc0170a3d32060f68c809f871b2c0184f178bf63c5a7cec1db00893e1638691689ea729945258a5f14ce36f43758d669e530bf444f4ed38e1a29ca75bc9ab149139b62778a849c131c143cb4d3b904630a2693ced314dd332e5188639145228ac512852d1de532e65258a391852284a64acd3b22a601ac2674c73841a2d325f7c3ed08812e2615c817f00dd2d867a48c4b1d292c8e2718b60953329043188a4291871e147a948359f0a0d723ddc63b0c7a1f445f18f450af51d065f787be8cc724f45b791968b97045c67540318d8200c22b5c7850e561ef2251c785157e02120a9c723236104e66129003034e447a018c1390ad6410c01881390ad6172c30c8617151a1e14251830d11d2198c0a944a3951a2a04375869d148a2abc4a98fc30945172e09c87850b9615aa281cbbb16de1fdc281456b806204e42b58741212a236c6ad4741806204e42b587c50e5515ae0188a8d0ad623a239fc7230f791cae3c28419082e3bbc41c456b8d3a00c45468a8114aa0f24635895310ee325422b854502721e142b590950c2e18643678a3312b645fc522456b8d3a00c45468a8114aa0f24635895312ae1fa443b8c9508ae0fec3678a3312b6291454b8a1f06e23d2a251c6cf146504ae1898152806304e43c2812b0e5600c4186873f0c2e18640a9c41120ba3e72018c1390256128c3958e510d3a054c36780308a3f006400d88e48063410c2b58a83076624f45de8b41177638a42b5851f133e275c5038a65148e29c451a8b890061128e30984a282a704e439f86190c2e04ac3c28ccb0e56054c3f28ca482a71a7409c812b0d9e446c2ab83b3127a1cfc2f7894511ee250c4868b6f0a8a39446298153132627ec5208aaf0dd21bcc09d8d2709fa286a0a9c3b3128a23dc49d8c1502a624f239fc1390f0a1cac2e5c41118cd04ae395838f1ca204e43c2869d0b5e1f1441a85ef0c261ed4095831d061a198c3b3893d128624ec4a2894717762dbc3fb890d182a23dc3f48e5d0d9e1cfc4cf89d715122a0c5328a71171228d42f1852d1dbe0dcc86b8b051c7e1f4c8da85ca8e7f4744281cdf518d61bac62e802d09c60f040bd82a3076e30fc13b88b90dc2140c3724663861a04e43da86190c2e1ce409d873f0f0a15143b1874108a6006c27986cf1c123ba41438662825704e441a86130bde1f14728869d02561d9c49e894517762d045de88f71cba1b3c714856b133e275c5418a65148e29c45c48a350062147a2b5c767127a2eec3dd910a825704e441a87b50f8a1ce409d873f0e56394434e8c73127a250c49d894517762dbc5de890d182a23dc367812a82a72dbc5dd8e5118a637d46358b2309c605ec5b78c6b177631741518df51cba230c3fc8a3d11523ca2095ce290a8a155c30985ef0626054c4c989fb139629fc5178a8314d629041eb8aaf0bce1bcc37887f91a4e286c2d3856b019204ac480832b04360c0c341847b0fa9))) (q (q (ReplayFast.packedGroup 6 0x29bc54791a7150e298c29684011c4625744af8c170af630842f189650fd216bc13d456b8df61e047ab879c84f711ec4408a630a5a274c501899b0bbe227c1838305156e1f5461f8831078a3d041d1829504f610ac0dc8be280f705bc03d8a450ad62a343bec78520cd15ae474816f80f605bc5218a61227a46ea0b7c07b02de15ac51c463b9a7e30822b5d13d235505be03d856b02dd16ce40780d88ad702b42b585b3227a39322d9c9dd1af617bc7d08b8101f606b467585110a3a16cc5388a9123022eb403f45b397023ebc185837d133a14b407d86cb0ef616ac2be8dd111be076c5b7823d15a2096c5b2456b815a186430b87850ad61e1405686170c321df4675808115dd15ae7a48d150e7d05be03d8a3b0ad644f40b744ad84363eba0b7c5b314be1afc532837d0ef605bc78b8dc3041a12b47198d628b67193c7a9456b815a186430b8c2702a501ee03d8a6314aa16cc2d7831d0c7617845468d5b0e461f142b54e579866288a643cc33143501ee03d8c870c72443a643c8d91ca131be2f08ca480f716cc03d8a6d14c214b452985ef18de456c5454c6f8c32185c0518c278f0a1df620b873e82a7005c00d81528e7f1f1c39f4153803224c203dc5b300f617bc0a98a570f021f2446c8a510efa395c5258a4d14b21f244f58983222626ec1b381bf0f3645cc1e087a515963ffc4af8f9f080a100c47f8a271c7e329a3beca570c2e18646138e9482a716cc0a9807b0bde0c746378007190e3b6c3e4877c9db729c48bf8a90990f0c746438e4d800e332e3e48f9e98df16cc0a9807b0f0a185c30c87c719961afc46c8d790b5631ba665c5b300f6054c46b87c70c32185c3c28c6f05fe0f0c6658023142e236c1fd8e4c99970bfc3e383c30f0a14b46388ccb145e286c8b88f3c99973384439831d0f2e1ba45598cca99c30f0c17f8c3312b6283a638c7c71f3d31be17f8a21194a0f0c726872319c1054e03d8a6511b2297c3c08c6f02a61f2418e877d000d31be46c878114be054c46bc6cb0b5635e20a9c7c907860bfc50a83671f3e28a449c86e90f2d01ee3c691ab063a054c00391b5071617843c682ff11ae465c18e800700f637ba0a9c5ef0f0a185c30c87c702a6178435f877706c60bfc52d8c711dc226fc4c389ef079228540df8f9f18de28a42f385e51f4e3b6a638c53908f631c2637c3c910f62ef443b88f7112e254c316842f155e14841768c6e82a70bfc3c6919712a625344ab887710d61fa40a9852d2379054e3e3831d0792297c4ad8ccb0efa1f1c50a83811bd60fec0a987bca25f0ffc49645b3863a16ca3ddc74f0f7500ce350803287bf1c541ef50378f0e40da4c6c54b131944a630a91289bcf105c6f342af835e0aba82dc78320b53d5e3608f56992b431464a4df98f1237e283cc72720f13cb63c28f2ca16b0c5c85a4e67862e399a069c6a101a51fbe1b387ee973b14245ce4c419cba310273ac7131ce900ce6a48032a1af1a9443e4d75813235d2726c3671c9936466a48d90959711f4565483b805620ea673c30d19cd379e3938de6855f022c157505b861a416a866c69f189d3f1e1868fc6992b0c4c64a412b8f0e04aa615c6a118550afe03682bea1370c6489749d1890e274283bc63921ad3cb63098f2c92fb0bfc4be502586d240924ecc23b13b13bbe3c28eee9a471d746914ffb8f0a45127f2d14b18d927a62a489e8996f192c65b4ed78a86368213ac64304e939ee34f876c9c6f15d48664e098c8e38da480c36d12012ad611d8ab489b31e04704443d89b210f2737c30f20ed390e3c188e09a0f13647fd4a098c862822616c7b921352c3e2c58c2c93630ffc0dc8ba49283025c04c842e8c77266c4e98a8714c629bc5228a8f234e14b417f83c30802388c4af895d182e21ac4408c210c7618f489f85e31e823b5c72145b38b6602b44a08a5314aa293451c8af712762cbc5cb8a590f8a2b1c6838c9b0e4646424a0c5b3128216bc4d88b0f148625fc4db8a3d0c7214b47208a49000e3adc20085fb047e33f4580895f12ba25941828307182e2e9c3fb87e9184215ec658847d08f61f44007881b10c223040818c5700ee06e413e83951cc30bcc2154e41958e345464d4b0f93620bfc1e183690ed624f449d8bbd165e0cac587840122ea388a587c0ad0ed624f417f8b0f14da18e42ad889e961f0bfc7fa8b0f1ca21f1459f49b1815a2a1c5378a450a5a0bfc31c889f12ba26c47f28a8e936302b4395c7c50e56326a4a0c5b3015a298c5308a3b22322bdc17f893d1276227c597894114ce10048b1494194b62bdc49e8bbd05fe0f0c1b4832b137e261c3c087c51282046c4d88e7b14bd26c629d8af7127a2ef462589470fd22eec1e182ff06d23b2480381f30a6a203c42f821901b5250650a896b07f6326a2d9c9412356046c05685b31f420bfc89c83690bc22a244d88a708b67298c5328a61130e27bc52d8a3b06d22bdc2d983c905fe24f437886f3177a38d42f3832b0a7639824a0c0ad235625047378e411f431784523494194c629944c389ef137e296c51d8a1522320da461e85b3079225ac0df82ff127a251c37886f307fa2ef444f87e90bce3e8429c842f0fa63b6c4a04e4185fe3902737c5e1144139062f083c31f222a3256fc40119fa39bc49647958f2a3764008426b8b3e16448be858e815b02b413588d98f92) (ReplayFast.packedGroup 6 0x2b42f7816f11b230d41c5911d232e2664766438b8d9a0e2a61accc502dd2f263af836091b305bc07c86bf11b20e2c85d911c87170e2c88485e1223628541b38a3a971b0f5c6b14999929a2cbc5ca8cda85c3191c5e4426b85c20ef207cc16f0b3e1b2c3bd8ce70f12152c1898ce906fa413c07c8c71171a121c24180471c2e26642c685c519b2133c2748ee481f30c4c2cf854b0c8a191c4d2826b01f230d23a6c74d0e860b7417d4d698c8a191c4984d638f223516375910a954f2a9c32f45a381aa04a21c5c38b0b4532ee65d8aee99cf05bc663c59f17f932ee0418b8096ab0e045aa4999933232360f3836098e312dc2248c8e986b184430a801922512f4e189840d198d23a63168bd3172903e60b087890a9623a408a840d018e0ee40c280f897ff0e046f74bcf979e30a256ec40d081e02041ae4abf857a0fe248bc10f186923a61898f05021e0e0c74c86111c2e3c4a456c043008a0d72414c4670cd9093681c8b9482df09348de913d02dd09363b2807b02de0c34126913d122e20a45308a5f14ca28a447486a114ce2e5c1be83e112b920a63b2807b115a20a23ddc7890f7520a60b7913d049a1d9403d838f221e16bc4144917849a05bc89e8e510eca01ec1868abf122e29844c389ef14be299c6de8a6510d21bac4af895d0bca179c47f8b6f0fee1e443998add07821fe487c88a903da2e0e21a865e957f1f1c646491782de44f488785af0eca01ec1c7816f049a44f47cf87c7105320a4728831d0bc214b44cf8a9121ee275c7b58b01172e257c4ae8c170fee30842bd86e1015e11ec0ea83089053364c728831d0dd614b44cf8a9121ee281c7b58acb0f4a2c0437786ed12be257460b87f7184215ec2f180af08f61fe461f880d1172075462b44a38c32128a126c76500f605bc126830d0f120df42088bc5170220a4322864717fe463c0b082bf1b620efa414c16f0eca01ec1be878919ee089c4c6424d849a05ba40bc069041e260226ccee90f1201bc0ac8ce6870f1bf46ca424d8d7e1d9403d830d0f120df45fd824d0c8a0e1c26c820d041e199c0278f1300ce2ffc6738abf1dd237fc363c5290969136677c86fd08da358a1c3c6bf06fa2fec12686450eba0c341c3820d09b23c4a1c3c3870dfa1afc1be8bfb22ba358c06f89ad229909361be830d0f12093467b88171e26154402143878712091a126c6c7070e3e6a123c30d1dd23be41a1820f01d201ba09dc673027619ba0b7c16f105246f20b7c16f048e236488742478eca01ec0b7824d11b2091c48b85e117052ee60408ceb1ad12e0e385878907d21f1c5698eef0c32329248bc2470bc205bc12688d91ed62a4248acfcb05190936126876500f622b63c484110f8e3bbc3df861902550936123824d1052257c4348d44905323640b747e188f64492354c7ed187e01240fa825889b3041c5ff424d848e05bc48a84d90fc2091c2f0816f048e1aa4113864f11b214b460b8c1311aa2e1c1b28877104a01fc87b8a21170603fc5b980d5037e177c22f8129114a093455b830119791aa6113864f0eca236460b88d521ee2e0c5b985df0d52117c456891689b3091c0b7876500f613642f0878907d21f1c7778ca50c321d0456947e182de089c123852d11aa2e1c41487e102de178446c8c1711aa281c03f90f714422e0c51a810101fe15ec5b9847d177243c2414c76500f61e24414816f044e1d9403d816f048e136441287890bc228841f487c718523bbc07d8ca50822057c65d491591b23e823f0c24718e205bc3b2807b11b2178460b807f21ee03ec3f0821b21e120a61f487c71dde3d243ddc619082a1efa123c76500f605bc1238a6089b31f0c41484d920c1091e51d88e914ce091c4af8dbd10d1091e4748dbd196a305c43b88e914ce17ec46c8a6507ae26fc4f78987071e16bc434895d12c625945b787f711ee1fa455785e70bca245451483651b86089c50a81bf1f4e252c6f5862d16660bbc123840518821eec6fcc4f90d09370e65a85fb13de261c6e182f1044e252c50a491591b229944748a6710d225745b785e50bce2abc3278df90de608fc4f789870eca1f4c48a86a89bf3236453288e914ce21a44ae8b6f0bca179c55787f7196a17ec4f78987071e16bc3798dc38ffa017442d88c10c7230bc50090471f9211ec62b48e98f120fa43e38eef11d2054c30c87be9a2b06e4316482b985220ac76f47e186261f8263fcc7f102d309e41288770fdd1f3e2d587ce91d3104c834416f8eca01ec0b7827b8f9236ea0b7cd15184e05bc13d8a8314ca29c487b85e30a5a2a243188a0713ae267c54884f50b5e177c7b587a51602257c4ae83010606305c3fb88e8984f05bc3b2807b0f12309c31389dd035206b40d78cbb86260d6c65d8360984f309c68acfa11475309e0b7827b1506299453890f70bc62a24548876500f6309c4af8b96984f31b453285df062618c4538852d140e275c4cf88d510ee305c7d9886b00fe15ec18180fb08f62adc61f82931bf224bc70b835b06c60e0c41b855f170509ee8de816f19fe442c88785fb04f52eb61c18b658b5633920b7c76500f61e241f487c71dde05bc30c8c6f02a505be3e383e90f7e10540b78ca491d315ec23d87d5117a1fe426386ef0dbd09ee1eb8b95180e31aa0b7c7c707d21efc8968415002e006c8a0407b82de2954543807b0c72)) (q (ReplayFast.packedGroup 6 0x22417682fb04560d741b190a7056a29025a7c46f22a904b623789bd0ada38a4752893d128e2dbc3f490bb0dd21e3c0968e1495873bdc5464a97935a1e140b78f591e7d27a62cc8c548a2f1dac23c851718ee29024dec2331fd526b6049914c92e715047ad8a1e8a2f31dc61e8a1a82df05bc04990af0a8a1e142e285c902be350415e8ff90a2e01b46f480190fcf0a3420e42bd812641c20b7c09301871e143918f528127024c30b8619002e05bc3c287231d7e030c2358f651e1237fc0ab806f05ea0af470a43b3892e1d1a129c6b50061030e30b86190126005c0b787851eca02fc0618e0b13d2094a0b7c09322ae024c1d986170c32005c3608723003e00742a2878502de400c07289bd132a133c33a806d0a5241b41084253882e094a1d9c0930c2e186400b8785200602dc05d8e8718fd05be00f90af0f0a0584784831b08260ee46f484ce8127186430b90af1c1605bc22b846f08c6024c6ad8081194a0064890851f008e1a7c58880a2812705bc0498463010e184c2a28f81076505be04986190c2e382c888816f1e2e020400c80471e0a2c4401884b50a5201bc88e87e6919f083c33a47e78a8a1e1484c8d3682df024c8018a970c2627542a2878502de26f469b823508a6021a0b7c413061a0d6c1b0833905be0eda049c6190c2e42bc705809308ae11bc0b78d5b194a448428f869d0d3e26b4051416f8126118c043861302de0ece4ea8235882e08d418a8360856b1a7c6fa416f81261e1423180871d7e169c6ff87230c2e42bc209828b046a0ad2049c6190c2e42bc70585450f0a05bc6ad8f17194a00640238f050126147c36084b50a52133c2e6897302fa400a049c0191e0a011c7a486330dd61f9c46786cf096e169c04988ee82df185c2a2878507661b046748a950ce20e1c0b785a72006362c60185cd099e008410886170f0a15148018d8b0b9a133c0108ac305221c8c20b84aa9587362c5d0497d86fe013407c4253a2c6094a225c9e71e22278a1d9c7230c2e42bc70585450f0a15a44b991332006169c03480c9180605f42e684cf0042114c2258ba105223d841d98a4514aa2a348348a1f06ce25f21d9c723169e105c3b182fd0956404c71483b3127a2dbc85d878f0dd62b0c52044ab85ee12aa15ec2bd0576337a8b7ca8317da2a2268fc6c91a3d458e20b90bc9def3bdc523515b8d5e190c0b7514d8f0a13f2896c06b099602140b144fd8a8a13f48964b4996921da28a5cd7d20e14516321806295c310d45708d06a1e33ba48784eef8c663bbc779514194ae3bcc523513d8c662a0a899c06b08d625ca896c5450b92362c801512986f60d6a892c3d71bad447610786ff0ce93d6e522913f1eb637aa88dc15f1771429e853878f084d41fe83f8a469def41fc77b8af6a1f331dc5628fcca1e30c6400c828b225a0eda875c3851f35426630c86171e2e00643264dc38c261e1404784932132370a873ca83148e1f9c51a50bb95a2294451390d7147142be3e28eb0a14f2dbc4408aaf20ff24b452b506f863208a2247c649091d41a654086eb1519419e0fc8a44a07308c434c502f837e286a734c7c71cd12b4e38d8ad29d0f105c7434fe5862a43aa6e1c5c51a82370c10f4fa780ce0d827a9c4170f81283e1b28a0e9e830c545644f3d8c2e18643da91b1045e0d7c1ac831713a93c5e30b861900353c1600b801b00813bbe0f985349bff15144de856c99db33b43164bd98d6626b258ac5c30722173a3e1c233070231946c747bba0fe25b21f4c78904f60fa40468619082a057c3dd87c309460c646ff44a382be18643c484a30aa217221f4c27b015a1acc3e383e91dde26b638d8fd28ca31c9c04384851399123e392848f0d2509ee3c480ad162a1944324864b04f6057c0d78eda84f709ec05686510c96192458a89ad0c22393400b840d17b126b64ee8fe513593b9611d86989dc337a48734edb8116021418d891498db2efc00c4651962a02b435985c318da2efc328801898db1e240568b15055e1acc2e18ad51db6011400b8c6d18093b6e35985c3003e3b6a2e1c5190a3a1a4a22ac5c308a93b6e31390af1b25245648a83be9d530b7416c869498db0b7c1718694962b02b413d8b1518da393258ac0ad0d663aa45df8b15011a3b6a228c4511bd301ac6f44ea9815a1acc3c48ee1162a1c741c886930b9e123c7544b15962a02b4359840f15a93b862a8855300892b566c9808315aa1a526f7c6df22661e9a58ac27b18da02b43598e4d162a37ba76dc71d01413936324864b205d37be13d80ad0d661e246f78319177e00640af8dff9f960ee41df81e31bfe01ac2284dff9f5e0fe26f7cc6d015a1acc02285511bdd011602280470d2d37be3c485c50b92057c6c9844b008d370e28b8513196d36f618c90ea8717006c00c838a813f429c04f4db194be29ac54290f51f05364e34b8c590d250e4628b85130d250ad618c878907220edc1df82b520dd30163c48c049ac72afc1db4cf18c721b82674c6450c8e021a673c6450c8e0222602c31b1809331617d82ab056a0eda65dc2bb042d30d60b7866d09da01ba4ccc18f085105be33882bb0cd902b60b7854b015a184c3c2859f22de16443e38cf091b3264c4e589fb15710e2e02380430b2d09ce20d91b081f30bdc1178272815b0e2c0b780f9015a1854308837d19761624672438b81f2) (ReplayFast.packedGroup 6 0xc1c18285df0bc6198c7228a3505523ae461f87f91b6a204c22c8b670ac21ba406c8e4b05da0bbc3a38aa90a42063210fc37506d20dcc5108a47146a2f54309912682a70ad422880930b5e261c4f789bf14b6299452581531f86298488c85e50bce170410f837508ab0da41b98a15147628a41858494843f0f243b58dd708aa1bcc10f8d88892b0834875915d01be35a20a9c09314ca292c1e480c300f61e1438d87c107f610644b58153142a1254251864304ea0e4411c8ffa894726b42558bd517c2041c84044958d561adc255445181260ad4061807b0f0a41c420883130f7e1cc438d87211772128c0af872b00420efc22883e5092a07740f181e9117626045e285ad06f2013c64749fd841a19d2395c78502be10541dc42b580f61cac061807b056a326c5639188856b27f403d8ac705691df63b3893d177631ec4a387e9128624341b982a91fce017446582bd20ee329a15ec52303190ad615a8639012601ec0618ac30a5a2b343be8e411936106474a82bd15ed2b362088c9a9587326c563841902a50ad603d809314c2410c29687c50efa390415a8af6952f08341c283408ca311f432849fd80f634c2499c3c112d522ee18588ba831b251447b893b182a17f476f818d0c59236e11990c89177042c894473f807e00ec80889c28cc708cc85c46518bf23e0a30cc03f0076402c4e14617850a1b92309c64b045a361a061c07b018517065328a5f0cc631da281d11f0b9113b64c0820b00dd0b5e1e287d280f7024c30b861900f60b5c5ec80ac89b31ab43218d9285af186430b807b0126054c637807b0c2e186416b80a31ab6006478b80171176224c01b86130046024c0a985ef17723a543be8f4905fe2bdc1b483c3127a24ec4a389b11f222ef460a87e906563b7c7c180cf08fa353408183fd1036409c75c449f9e922d1c6b642d780f6185c30c80191e2e005c023829181022c42129c03b1a9907be0278c7080f7024c3c2872300f602b439f87c70d660b9416d8bc70d32127c5ae407b8c26024c03d82d7237901ee129861301260a4403d80310bde16bc16b81ef09b213b43b587670a061a8c65885e1146a25f4510450399620dcc50e897d146113b649e893b128a24cc60a88f7221e3b7c72e8b41170e14b431c889f0bc202bc17e80fb0582295c182841717c60d6c080837b144113664c389ef137e44645308a4b14ca11543b5837306ea28a44be8a1488ab0f2449e893b16de220460a85e715a21bcc3788c3f08aa227c2bd8307060a170222ac82d0ea614ec29a828321dd07be04982d704a6184c148807b00621c8c2f7878503de14b42098ea50ed60d8c4be8f3d13f9104e49d910f0c7217848a042d78e461e143e289fc856b24f45218a5305fe2cfc60f42918126410c89d80932086184c8de80932086184c12980310e4617bc3c285af056a0b5c26c84130ece0a44809441388260c34276852d1ca224f44a1893b128a2eec5a08b7f182a23dc5c38f831dbe304c28191bb1cba1154885450381f60b045448a830bc611f434f8c7b22c60d6c1b08a3506c60dec10d8d6518822882276c9ef223229845328a5f18ee115449e44d985ae186430b878519d20e1c40b90f109b1115634f8502856b184c12980310c32185c15a8ea50ed60d8c095897d1e790ad604985ef04a6410c0f785e104a6410c04985ef03de24f45a08b87127630547c1852d1826251447b8e5d1dbe03ec23a8bbb0582291c54485e308fa1944541861709da1e1420982b5062608d446d8361010e0b7c2328455077d194634f8c7b186201743e988cb1552148c68a41ef930e27bc4df911914c228ec53283d706d22bdc6eb893d1276251c37986f1177a30543f485e70fba1ff461f881510ce07bc3f5857b06060c042e0c47b156d07be3a9853b0a6a0ca419581ef01b606fc5a944ed91b633a2148c313045e40da129c72304a61aac2e042538126184c2f782910efa094c5df865106220b5c2769139047641d4588836308ea1dac499c93b182a3e0c8de44ed949629941e482eb06c641d216bc7230f0a104c0b08c0519060b5c77485290e8e13b478444ab94c6292c52f8a2914ca0dcc1e48ffc85d7298c52f8ffd14c90a4630b8253177e194400f88db052208ec20b83170f610a465df872305ee08c415882eb04de128420b84ab05221d1a175c7231266085c17582bb0f6a1d1246dc01f0f0a104c0b0831b11b63b8413549ad94c6297c51d8a6506d21bac892497387063d7a2e0c6431a390af6779893a85631af481c429185620a4215ac7610b822b34895421f8fa60ff47a241399f9a2b44541412da0261da2049c12d0126382c12985450f0a17142e4813908de355c046821f1eb20ad4668914911e60c2c69b81e1068d0ad63c28f590a8a17247c085c51aae368403385131afa11bc65b8bd51fd6460c185834d12d9087e2a280930f0a17148a581398a8a04b47c08785012617242e28e0b04a6455c8888f3700ce0ad438d87230e42446c09c82bd186a191c322912d043d0af61858d3706c2114c0f3864c856b1e1404982bd02721f02096c9ad012615143c29115025905be0268ff6825b26b43c2816f1eb242bc231846f08ae382c04982530a8a17142e48d57028a023404785271b422a5c0338c9523060fec5618973025a145c49e894717762dbc3f48c53169e01a47ed81570e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c03d8bd90f8e04ac01789f90146233429783c318662bf443948ad8706235c139c01b0032005c456831304e526962a189a499b31dac1b98c0386d2127a25bc6fb10e90106237804700821b0461a86fb096e12d43ab875d0b4e14a42b8879d1922300a1ddc5391edd0ed61dd875b076933461858f9a997f16340d68d92992b170c6c981ad0b2512b61fd84ac8b97013c25d434b869a0d2c4408bbd07f6312c1e182ff03da0e7c19582770192456432581ea808b2a8424882330d62190c6c388db1cce011418a8d8d1c12172a63ac1b10ad92e26261870f0dbd2b4e2a384690ae12b16352876d158a31724eec9f700f6282a4eccfbf1f9d275662d807b11a50b5e1e382d6931b2a442fa8a7a8f773fbc675439186fa25a41c8477da0ae29c21c8cd4f06fa31d459f83e91cd20c2c3598c0f09b22e244c6877d072227542c4861513b20d721c8c6b3181e0df41858c75167e0fa45c4898d0efa13642e485c70eae0e444ee835d04721eec00f8ad300da47024eec30b06fa136435989dd18da08e40d58fae93bb25b405b87ba93ab0c2c1be89dd1af63ebc5c0823920ba007c4ea477d8efa407c2e485cd0b1214545664c818eae3d6260dc5fb183531fe748807b138327044798a5a98e329446358a5698b737f454848d394ea1bac53d44d989b21acc1be8bfa89b3190c35984d9003e316c46984d90e5a31c24e0c8f31b31234e35988d289b31acc26c88d28d233aa45ae44d98f921acc321804509b2270418887630aa62cfa26cc6430d6601143ac84d90d22044463f46918c861acc40b8c9489b3190c359804509b21a446404c95932a36540374c818d2a361c38f801689b3140c38e84d88d231acc321804506fa1a4432183110d66028417291c498ff0c440a88f2298e3190c3598da6833b3f2c65f83b88307060c0ce81c0983f1e0c8308c1f077131567ef806e98a7083c0374aff84662bfa61ac6fb21b1307e18d906e980b15bc25d875d0a86152439a8c5b01e919c623785a51efe15cc3ae80c90ce22f1e0f68330969f22a4006845c967f330c4d64b2d8ba22992592cbbd113e3ec41988303162b2adc1ea8c3e962311ac2b94af999021582569c391099d2b360d6862095871f7c45b852d1dbe15ec6a6800b09012a6e03787071b29233e29488cf0e3a13c43a349ad94ca174453d49298c621f6a310c62100f6189a479c52f0a5a29a2467c4890a4a12d2138c203045609c2461c649090a2a6a3c2c7590eae118624284608efb1d6c3ab8d8f04663192395c2ef07fa392a37fc64319f1129e2a3854912510b76239866d05ba129c3a1447388e619b2331c381203202b2309c5a50ad117063cd872d0f39145e03d8a4e8a1b190c3b1449f99d6020424f44a38d623f12209c6f10de61fe20aec4110f7d030e17f8f9081270f04141839e80f71e1403d80c301262b4c056413990de15fa061c15d0126298c89c807b158e057409c80c300f620e42518c9a82c7424c78d415d8272152c03d878502ba230c6d18163090e2c94691915084d31bfc3a341638b8201ec09c815d1186368c209854b0f0a184c7e183fb012602340618cd9090e2c9479690ad021e0d3c28684b50b92013c0a2911f11e6058c7ed874704d20d2428b893d16de22048cb907e8c2702342a58dc309923cb22e0c15d00f61c8483845038c86114635586928827057403d8ac6845b08b4811438b821a3b9a0aec07b018604e42a5838b0f0a128c6d187bf08a23f0c3968117164a1644209848309321724862867502ba3e741b04413827201ec061854b0716045c59284750f0a128c6d184510126104c3858e51090617240ae8047216e404c88784ab965a1d9a228c07b0272030c2a5838b08a2128e2a58785034e17221c5c017071512560af85c888a31e140c6441380f6326a15eca3b1d42285215ac52b113d04e604982b5027244ea0c6c71b0f81054e38d90708273054c2f0845100f606347e182b501861e1454484950e421f0409c876b18ee32c457b8373150628845238a35095631cc06f8ce682731e1403d85af01860ad40498153031a29c42288a57092a1c843e083fb09ea0234544852d1f8624f42098b410bbe178c09c82bd0946115c2b080c909561d7433385c522ba144c28685ad210d12ae18587851a6e205c8a1828f040e2fec1a681ea89471e14251875d19ce17242e2815709922654467806e89471e1469b8671040e450a15ec30b06f23e6c639875d0a0504e62968639127a227c182830712763bcc5b78bbb13ae267c5038a830d3e1df415e813920361bbc45f42bd927a1fdc22c84a3001e232c15e44a388b2003c3e888c11552341c1408711159d125615a80c3194a106424a8cb115ee288445d8a46892b1e1403d80c3056a024c0a9818d14e2114465284190f7e1f0439a872d0e1614b45448fc31286104c486830b117616b424a8d570b8a46944c6836106f2086c51a86a317d1125624a86750cda081c1068645125e08f485a4495951218e4541869f15f212c20c6c093056a46f40a985e10319087e325896c831b054c15a8451018601ec3c2871b0d6a1f041fd8419194a123c10f876b127a22040c6864304ea08e48a18d39162a051483f418d8d6a030c3c2807b0e361f0420c8ca5091e087c3b589470fd224f45a08bbb1276250c27a83fb14ae275c4cf8a070a5a44f45418ff505fe) (q (ReplayFast.packedGroup 6 0x420408890970d3211d4547811514e602fc05b864b0eba1d5c07d89151f960bdc10b826f094a12742b78c7f20190a3e606836101f62a3c34b869508ea224c08b81a5035a29cc147900d0a5614dc53e8d710b910a3e5398a850c660bfc1e1828f027231fc29b8fb90a561a1a09cc13910d90a3e5fb8a8e8403230c606810704da0e04547837f06c62a14524863304661adc1fd89330d2e1a546c389f515aa1c2c6c18c2d034e296417f83c3056a0d2c25384e118960cac72b81ed0192299c8ac81eb051e0804252849d0ad1138623a86331416276c4d1887910e621dc4908b1712a60e841cf8c6b050609f41408a9109c229f47dc85c889c32e6429e85bb0b7a142c73284e10dbd129e1e182ff07f621ac3f5888310e60e7c625832b04ee07b406481eb22b10d2e1e182ff0a5621ac3f5888310e60e7c6258e5704ee07b453381eb094d0ad617f8363056a0d2a499c3fb11863034083826d07022a3c1bf8a2306c62a14524863304661d5c3ae864b1fde24cc00b840d14b20f0c4b54933a2b2103c0d381af019229642e482ff078629f419588731de614dc2978a7314ce1664556426d84661adc6c7901f0356319484b864b04661adc34c8fef002e0bdc07c826d094232ec3a341079186303411986b706f22f54848839107f631945479081020e02dc511893306852fde5488c5b1bad230e35b88c2964b0dfc85840dd824e04a405380dc953f0d940fc86a10c622eec5de8ccf0cba20dc19684e508b21d4c592448389062a7a5f8cb610a192ee618683bc96c3153c2a6808495632ac480f461d8c3a005a072c0e5010913c6185837d1e26022c0d5823d1f5d017e3218b510cde13c402f44078e32101c3d34afd8a92151c042875d134b11bc68f4201840226948c644b1890a118c25849f98b2632fc2c749bd8cde19b4107847100dd24c62a48547010a081c7a3492f85d20d82477c6430d5e239215dc2bb042523962e18d92810f1ac404348d78ec22fda2a9cd49132515462a98551010902260d78d58810f190c7cd4085810a02240438016919b176453348938e3e1c7400b48398912380a401c61b0c3a122c15880168f9b0dec74c47998eb215a42b6846b01de01ba3b8c6fb1735147e81f8b030c45127e3e88ee308661582148c417083226f400b4181809a344c0878caf03460602114c605100507663d282d50f51070e20c8016810331fc3f58873063a0f0c194808119c223e2051c1d9145902066438a5e808f05ac0e18186808313c42b4402f86fa0d0a011c3bd04d6006e0ee8dae80330fb43cc4017805e427400c801b002e011c0118291014500be04f883919b224ec59780170102006400d8ceb004600bc05140378d4a3332017c0470ee21c2c35a86988047006c00c801719d60204011909d18de027c41c80371ada0dcc351802316724272011cceb00f627e404f8839006e35b4351801b0032005c020876d127a00bc29b80230a5e24c40238af4808300dc6b6809f06e620e2017c49f0036006400b804111ca18c48558f49005e227a020c09f107200dc6b680190036005c35187670a3e24bc1b9877f128e1fa433b8ceb0102010418583611e260fec1bd88ef037e10a43e28bf08083006400d8017008224c404f8839006e35b43518767127a01ec4fc852f0451147e00c801b002e0104498807b20110106020849f98663292114cf49005e38d2020c01b0032005c02040378032006c00b80470102224c28f88ad0146127c1148c0315fa427400d8019002e00bc04f88390ed6251c3f4893d177a409c440831d00f627e411f803711ae14dc5dc88cd16c20f0c496889f065602a43e648ad8d6222b224fc23f093d300e11f809f180620e2449cafd213a006400d80171126329404f883919b224f45b78ce715a2337a673c8930dd6329246bc0190036005c46b8931008e33ac57a802291272bf484e801b0032005c46b877f0f8a2df47a4802f013e20e41b4879b078208a403d89f9112600dc82188cd0c661dac49e8947177a220444f8ead0fd20cac19483a10a7e37ac0f98e7891af2bf484e807b13f214bc04f8839045208fc00d8019002e00dc67580811772233424f8b4706d200bc1e1876b127a251c5de889f0fd22d84195902711ae033c6734229847e127c57e909d0032006c00b822919bf2ee4466422995fa427400d8019002e00bc04f883919be24bc1fd8ceb01020f0c1af836106fe08a486f4ce78f9a028a66fcafd213a30ce03d904c95fb2bf449d8b2f19be2bec61980a299bf006c00c801719d60204637c3fb0802350c4664c3395fa24ec59780190036005c02380810d6e2f6668b869895fb027c66c8838934b0aac13744478a961e2422348d78c5e006400d8017008e020434b86b10c662392456c6430d2d1dc667e88cd062609ce69a83608257188c3028d3e813f027c70588ad11de06fc00b80190036027c46b802319d602045778f4906ce427413983810ee204ac497822915f9235e2cd89a48ee309cc1c0909d115a23bc0df809f19d602045778f4906ce006c00c80170f921dc465289a5004604ae00288cd06260d841fd8bdd1d1642a204fc01b0032005c498809f0f9231ba04fc0190036005c498812b19d6020402388d70d66027c3af8e4d15fb0d846dd841a91af02b44fc80190036005c2e88930825733ac0408aef1e9222b4477801b0032) (ReplayFast.packedGroup 6 0x292c0408a570baa293c2a286130ef21acc6708a4b19d20e440408a570baa293c243875b0f86151422b8f7f14ae46e4528863318e244d43758aa699d3020452b85d5149e338452585450ef20e4451c862f0c8629445a286eb226a2abc4a985a511fe15a422b865e890f1514359876301ce121c2228612890f15147b484870b8a110c4724ce783b60842670c557010246aa66fc6011a2932ee35c854b0b751de63bc8cba99a703ec2c147798da21de411385a51d1211bc362804f097712ec39d8bf30eba3dfa665ccd118e62fec605c64501091de63bc8e0b19751de665d85a519be02046658a53197629646058a4d0102295c2a287791f86303a3bcca511d7a1a8411f898313d626ec51c9135237221f41b286f50ef221dc6d68cd306611de62fd895f0bce1de461681d91571302e0408c0b1997332c5274cdf97fa289a66cc37d17e9332e2ea8a56981732ec2cd8bfd1976166c528808114ae294c52c8631144e1a848b986eb1bca115c32c8c0b11f62cbc23a8fd5222d32ee0408a57015a293c2ec8a4a8ef716a43bd491783e6245c7d84caf846605941b045178bfe17cc28b8a588a1314241648800994b0c441a3445f88be36e429149b99372081c09e4c9f8bd617a461f83f71e4e1e9a619c8a7219a2ae2616c4051b092e7620187a6909b17bc2c6884d0f492e261bf85a103012d6618180cf0659245e3a787531871235e324864b231d1f362cc8a948f63010c0a880c68b2b3b445ce45858f1a30b22a7c78d232d152607387b0890f151481d43f3862241721a5c63917110c5e18a89168533056c76d41c186160d2a0b5c30b0f9905a62a38e2e82cb2d64073413d8a8e0592073c31502790216073808482ab0554042415182a202120adc15b0109045608a808481c3038404240df81be02120b0c161010902ee05d8084818b031404241658a92021205cc0b9010904f618b80848183030404240a5814a021200fc01f02c9007600e8168823300740b240f7803a0462061c30b0f9a043c5c58419082e020c70380c2808f1d842a1854f16c215342c2835d06b608d47ce82991c0e011c46b80c3890e16842ca404796c21d842c2835d06b6011c20c854f00f610440b582351c0e08ac11c85430a5637c407b81c10186168409e40c380f634ac4fc807b01861dac31c893b1cb63bcc51f8e41017b175452340478ec216141ad84190a9e01ec208835d16c208d470382990a9a3e742a183f30682121c2ca85a1017a011a1f9c7610b0a0d745b082351c0e0d6c14c84110a9e15347ce8185068a2b1c1f9458596c2153c3b0875900f6045c2c28411178a078c7db81e48b0b16145b08543021e42546198543149601ec72c4c33822e153c0878b0f0eb230cc84487c098672d842a18299186628542f08ac7144130ce03d8c33193e28fc2ea8ac7148d327e17f8eaa986701ec5638c328b0b16142a18be514c601ec64f40c394862a1c5308a1d1bbe030c5294aa3809a2a8a643ca7b0be229c2637c1bf144130ce6e28a64985b2b448d5415782ae021260ec52d183a1daa18cc52d171d041e18c8106978f1e7433a83c1178d30367b18f4298131d7c1ae81e71e25300e076915c97ef15142b4856d1eca11ac6044bf58b4a33925ebc59b20592f0e0de862c968b09ec2d28b06962b224c34c46639492316c55744958f12125213dc27b0b56198a2ddc5bb17ad09ee6638081162a01ec13d91090bc246cc5254b178bc2285258ac39101592c1e1c0901895ab08cc34c43f18922273219ec18505720cf41f84ab39aaa2972556c415002d283e1de826b051927e64368a0f142121b61b3837114491f2630d8d9c8eef0a642498cb68d1f032463944738986417a040c6cb0101099e17f886c81031f243ba85a5010104464ad8bc31ee102063e4877706fa02043e487830f021dfc7cf81111f7208962e88a668103099c3e48dbb16fa1e6c1e08ccb0eee1dd41b189f90b3e16ac04087a11ae618cc87287a1000e28e48898a4b1a0227ac4dd8983142617ec41580d501fe0404198887310f62cbc60a87eb171e2d140ec8f830602127c55441118f42001c72d408199961f245be877708e61dd42d5859f13f20d8c6dd87030dd2099c040807b15e20bec0888e510d1e396c5fa822515663a3c53b408194922a1452c8633010127e63e48b069267100452748c397ba28aa063c0c7010922d63198a408d1f2904528808185fe0202313ca5905fe2922088caf10e3634c43478017035e1ef2021c111008511ce3e4879684cf1f2437d86270d7e1f243ba84730d7e1bec33787c90eee099c15944738df61afc3e488b508e61dd245ac6fb0f92189e3ab8796856711cc159866e8b77167c35c848b1e9e14744fc443d8a020a1442d88b500fa182c21e43878d820e1a285c6eb145d138616f8914894f009441b8b15066112963028e2285bb28f471885fb00f62922159c2dd05660bea24ec2fb0e8d0c46187831101090d2e074837b0685038e071808486370abc310428f88ea2a82137c0fb0255085e28e8620840317d4474413998a60d02083c31b010902fe28c81ad002d02de35b8a85046618cc4618c0d020e29241368363070208041b080fb051e1d5c3ae9081022a044405f8a73212e1a6423a80b714b20bfc09c853714fa172428c8626816f08cc35b88c3181a08041b08107149209b41b18381051e))) (q (q (ReplayFast.packedGroup 6 0x19724ccc60b10023c9c7cc49019b160672477c787141d1efe3df83448e6b2c2c24584b906a21cd434c402f861600ba3dfcad306211b363238c0a8d371bec721461d8f0e0efa30dc789077d04365d185a1021a23bc2c7460d818a3282303c2e922d514e650c80d514b912b6324811488330c2c1f0890912ba31a42568afa86372eec66642b5955a1efa021c78d033e41a40218bad19c1010e08d853919f2010c3c6819f20d21b2c70585d51aba379446985a50da2303c0038d8b090e1e247b240438f1a067c834853919f2181c0df8e0b18b60c6c68084190086148447440438f1a067c834853919f2382c36886cb0b4a303c00384870236013c02184b91fa2175446985450f120ad2303c78d033e33bc83445398f1a067c83480430aae02b42ec88d2894314dc30381010af9067e3c684a10636067c49d8b2f18761bc403085130bce34aa289c4051b99067e0cf8d44830316845b08180833f010c3b390130ed60d8c1ba836919c23ccc2d3819e89670dfc0c0419f896601340768fbd033d0b4e34182d30cf9142e202899889630dec7ee44198f1a1f1c57f43538c3618721a6c6f3172a2bec7d68a008637010c36642b58a32144c2e2427b996e04541ab86490d3506de35b8ad481631d7c1a9408984762f247b040438dd2010c38e8c0101121e34250878d0f421f2a044c0430a4e122404486b512e6013c2f084b90b4a33e2021c043056a340404486b50f1a02c43248485139a364c385871b18b606dc1c88d1f000e21a424389630626103c47b835b070633842f081bf19f218b42d28521096106de3c684850d6a273438d8c5b0e160ad4680808919d6377483440b18d6a02c40db88931dca005a0dbc1b719c21e3418d8f33069a09ec83482b50f1a022467586eb1a021e344ea8d4084f709ec243434d8d6a32cc3c6840f05321e246a4431b8d6a32cc07380430f1a0224675839120d20c6c3b5893b165e0d3420c815b05321e244698759018e02142ec8cf88833062415a8d010f1a0224675850b083212866a68c5a883324f45b784e70f1e251c3f4893b165e1e346388e2308021834552842705de34aa1a6c3fb08320d345ec8c5a86371e341c890690d6a32cc0738043056a34040448ceb06b60fec0d78419034e316c3b58f8b1276234c59785510f4e172438587571c0506de35a8cb301ce02240db80df06f625b20dbc043036e1ad465980e70f1a3ccc18d835b06c20e0c11d9069002e1e3457b893d16de17542a788d301c204f48c580c686370ad468080890d6a1e341fd91b90636106462d8bdd000e25745b78c708637224c0418698836f039c0db8add06b506de35a8cb301ce06dc1b0823b002e056c14c8759018e04dc09980e1191d06de1a6840f162902c60738475036e010c15a8d010f1a0224675850b12e6046c3c690690ed624f449d8bbd165e30543b988d300f6316c68f8bdd183a179c2c0857b07f600ec05880030332040c29c835b10360dec40887d11e66036c48041b788ea0ad4680878d011233ac2858ce1063641a43b5893b128a2cbc60a8bb111ee1dcc71c88d300f6316c68f8c1d0bce16042bd81b71cba00ec058874f0a721bdc37a86a500ca0174642901a86370ad43c683911e6609ec2438d450baa234c2a287891b7a058418d85c880870ad4680878d011233ac35a804308ea122424284a100ce2f5c83483911e661e34566827b090e35241f4878918492f5e07d878d0ed6403449d8537182a234c2c0807b15ff347c62d44a1821631b48934043856a1e340448ceb0d6a32cc25080430c92273434b870b0e360d4407d8d010f1a316c68f8d2d02561dac469906917ea350a250c6b519660224374878d1126380c34c89cd0eae08ec89391ad002e013c29384b50e8e0bec0368fed186e352215ac6b5091632cc15a81171a7d0ad65858d4481131ba43c6823302ca128415a8d01022e2bfc24583610eba022215ac2b50e361e3462d870b0dd212840c482b1070241a41bc8f3306fe33841b1876b127625142738b2f17621e9c3d283fb080618346578d2b01f6318215ac78d0dd2128415883791e660f5c1c0906906c6059411981bb0c5e192c32480430ed60d8449e840f16de0ad463844a185620e041198fef0d6a005c44982f70e8a41ec3e5862120f10ac61198fef02ca1ad46c7901f0356005c44982db01f20ac42508746968b1b3c3a3427b8f1a352413d831d00f6001a366c6eb14fd09ee3c686cd1a9e316c5a28d010baa234c5eb827a9a9f1e346a6c07b1a9317544694b459a3e178467c878d0baa234c5a286cd071e0e043bd8ce11eea24aa6a1c07b015a0e441f4827b000e121a6a0c76b128a23dc49d8c15165e06da4eac5fb1caa01ec62d41b78de21bcc4fd89930f1a179c02e8c3f119606dc29184f909f61dcc4ea41b793f6272c3c6862d0baa06dc469807b18b63c9c4344d3f91260fc408a4d3586fe043c558901f0922039a695c6f30dd6236268fc5750dd643d268bcb8b021e08e45b08ba29a2b183c7154d018dd629aa67cc6eb14bd33ae674836319f233ac51a4cf999d20d8c2858ceb86e62d948344ce999d2142c1b88ce099d328d41b88a2099c31bac50d4c018d6a149c3a14aa7954e069408c4aa7a35a069400f47c38156137a3bccc010e2e4082358cc6506b100c635880308c17182c20287a88c2706ac07b448799c2) (ReplayFast.packedGroup 6 0x77c50383d720b225020efc251047e017c0ef8211057200dc355875f1d3a19ac3ad8761193a001c67b89ea806f09444f3805f00a601d402a807300a201c411f88d9006e281c1d281df04290946185805e8277017c1b2830b13cd017e09d82511406017c0f6805300aa01c4039807500a2236435286ac84a30154038807300ea014409d8081140e34ac0408a070722156c4f3413b8276017c13986430d5e1a5c701870b1126076c38d8a0b12f627cc10d8a0303da2a6c30289f70aa21d8c3c489eb19fa07b404c809504a12a6e04c80950f4a09464af884f06e609424bdc11716b62bd4473c9f70ba227ba356c76712862dfc1b98eec827704ec50182738102281c74081518d5e397c56e872d1ced04ee0a88e77132a190c237848b13e61214357805f047e04ec5058cc903b63a74071813d0ae104ee09d85a713be17ec72e837716261daa09dca95027a076c13a870b027505464f7848b13e614b4321805f070e121423a81ed0132025413989e7041e081c03780e306e61dac4a1893b16fe2cbc60a82510afe086c07d848b13e61214321827519921c2c4498a0b02a225e4063855113ed09ce24589f30a5a11d4321805f03da026404a836d1c8e250c49d8b7f165e3054128857f043603ec13a8cc90e1609cc505405f80be279c3568a0311ce281c01b897b13f500de1b681f90d4a00dc5ed8eec92f71ab4501805f13ce0db44738a071d8a1ba489249679126372a473c05f13ce1ab450183a586da014c03a805500e601440388f7911b207e435283a48d5b1ab43e7c081140d1ab602f89e707da156e1eb83650a0f3abc4a043ed80ea01cc038805500a21ba469586430d5a19ba02fc05f0722280a074c377167a025404b83770251017e029805500e201cc03a805100be2364352855b140e0fb432a8507128a0f045d883410192025404b836302520dec4ef405f87da032404a80970c861aac02f83630ed625145d88981025203a44ef455b86e60fb4064805300ea0154039805100e2025404b855b11b219544a2894717621fa409489df22be1b661e089408ab7190c0648095012e1dac4a28bb10252277c07487071d810fb62ad89df06ee1b64503834707820fb41f7894111322e9c7d2876f13f61a743218a9a8db3156c4ef8377068e0f046eb86e91d8a010a2adc3730ed6251c3f4894107820dec1a445079c261d9a25dca0b1cba17ec2cf89f2874b1da45908eec843b29ec6e48a7083ff2a447b5916e832b384410e8beb0a0e11fa0b3c5dd0bb61ff2055c08109763b32018c31d12ee001c0ff823f015600ac018888116de0f3c17f85d502ce0a9427387dd10660e940ca80090396438a1b7c4570ae507fe4bb836f03fe2a3c5de831d233e25ea1d2c0ab110244140e5819486df02ac4408401220a259c0e5817311ce06560558b6f02ce0a941e784e7006200ac76a40ab977a0bfc1e7832f0052352c018888116de059c27381790156156c3ee8833102a1f3c1b7889f0db20e7c1d2819501522bac0a747cf92ee07fc5478b6f079e059c5de82ff01561ba46a5836308020d946b78a3305622a1a2adcb6f0de6059a055c7cf177a0bfc1e7832f16de059c6a581ff00621bcc055855b0a5605e427380c900521f7440a80db06de3b2c5314aeb8bb2036a555c9d313362aaa4e2c5ef0b7d25de4bb807b03fe2ef45b783cf0f1a0bfc0b386e9167e271470f85d506d22bac0f68ec514ee38d42958f1492ef193c3e741ff83fe1f3a25dc6d1097507fe586807b03fe25dc3c685a51d992c364bb878d13f3169459f49778d7e07fc5ff8d7909751f3e5b7804302cd07fe5b78aaf03fe193c02141ff96de2abc17f8881080233cc273803112ce05cc5de87cf161a1ff457591051082072c0ff88e7847e00123e7c31d06c60d942f087cf145227e451785a917c91f3e5b78aaf0bc20d9c440840112ce05cc273910505fe33cc01883cf0f9e26bc50a8a1b12ee2ffc61f8f250506239c36c853510d500c601885d513b900c62f089ef0062280c04c8097177a2dbc1e782ff155e1004374842b112a2cbc64089e319ba0324195836713be16a45fe4cdd9aba2f744f94c81880201d4039807100aa025c0288053079e256c1b289fb15d607b47628fff15e504ee04b809b0bf63784434403180622dbc0cf816680631d942f089ef177a2dbc1e782ff071e17544fb89dd0a8a059c374800500623b2c064832f03da04ec6408674887301ec4e34437886e10e2666cb611e0532861858b8b1fe63a622b7c463073615ba647c37f00cd31c61058f1e98572fec32280de984b26e4076857098171204749845c97b318dc5ebc3050fd52b063af82fd15812f268e291b706b52ebe070856e869b1bc41a6466398561c642018bae897702043318ecd12a211bc74485a50d8a413c25d4663946e2a145e48a490cc62a2c350808115222a1462d887c8cc702047668bc91492020454883d7146e0d9435c8a8503f216944b48e5f18b6198c319895311fe21dc32f833108ae03248278c0497930e441be8bf5015a38f25d1c1bf06e2049a581c3b7081e103400b4aff820203fc5554af985220e040b28d8e95bb09d42d28a9508de04f40ed8b508ef70e0c3bd4ad58ebe192c3248085043d200e4018d1895a730b45818cdc955b19243258084941f2eec5a08af90cb927563c3916c88331a8420c49cd88b2)) (q (ReplayFast.packedGroup 6 0x2434340436b807e00ec2fd8581007a0daa16dc07b13b600f401f82db06d7238c1a2c90d17550b6e03d89db0bf600ec01f8580824f436c4d941218eba191c3228bae821b1ad43488b5d0eae0b6c5bb40e9861608cc848837917aa319446b8342819b023458140a7810229e204dc3532195025e01780271322012a028c02f004e00e455c402f80a2280c04b802f015a239a017c051140600bc36889e2812f03a406689ef005e278c0288a0301d21aec0538097013604344f984bb0a5a18b447a8c17184215ec07d84751561043601789e300a22d8c50140e9805e278c02883811405033602889691405029e0288a03005e278c35d8af9141502665b0848b0219025658f87a480eb1d745b081db0cdd01ce2b8847108d2004465240718d9a15c2029c359191e0d82028c05113ce03a401789e30132025404b876b00a625144a385ef09762ec43f489f3128210b409083c107860fec50389eb06261e0c1dc8fb51b16277c093812901f603544f785430ae215b402ac4990b2d014e07483ca80a3014407483e10616026404b809b128a251c47b87e90c5a250421683c107f612c40b589ef13e617442254051805e278c0748095012e277c02889fb18e603245db405193be0c2c01789e306f203a404a807500e601c402a809700a2014c066836b15e639ec34f8345127a250c4a289f3177624345d88129024e029c1f6436b93be00bc4f1823321222f540d58fef06d50d1618e80e9005e02540398055012e014473d869f0c6224f44a18945177624345d8812901ba03244078815068a210c45181ed0cba1174006847b04462faa066c9df01d200bc4f1809500ea01cc0388055012e014402983e1127a250c4a28bbb121a2ec447b8129024e033407d8bd515e61a7c1f689f31cba12ee2f8844b8bf627721f6c07100e6014c03a805100aa00bc4f180fb17aa2bcc18e89a712de15d40828b471036207c10d883d1e0e22ac5f5847f001a10cc0fe865c87c303a43b543b586f21b24665436b81d200bc4f18095012e005c842822f07f62d1c07d8dfb202e049a074c36913ce00bc4f180e914160dac4ff83a5a1221adc148436b81d2282c03d836913ce0dd44ef836b13e605ac5c584171a06381c5638d33167d0dae07489dd06d2279c1ba89df06c600bc4f18097013617c431688f5174e31dc3b389fb0d3a095e0ef8c2b18e503a61b489e700ea01cc0388055012e014404d805304ae27cc2fd862d11e22cbc1b580e915e50dae01789e312b24242074c0970136095c07489f284e72374478425786ea277c1b1802f13c6060618b818084a30f8449e41df8d92334201bc9ed040604f2017c02f14060dcc01b40e98bf623a201bc1df00e201cc029807500a2015401b8af30e1a01c4039805300ea014402a803715e6026404a802f14061a8c0ef8251140e1da44a18b7f04ae086c4a387e912762cbc3d380e913be0fec200812113d6279c186837b06b103a6038807300a601d40288055006e2bcc0178a030d46077c3b48943121a03a47538095128a2ec404b81270af22802074c1df00e201cc029807500a2015401b8af3005e280c3518251140e1da449d8b2f0f4e0fec04c809512862dfc12b821b128e1fa44f9827313de0dac07489de86d72e2c09089e681d301c4039805300ea014402a803715e6026404a802f14061a8c3b4894316fe095c10d89451762025c074812701aa03ec4f3830b06c109ce038807300a601d40288055006e2bcc04c8095005e280c35181df0ed2250c5bf825713e63a9c2f7893b165e1e9c1fd821b128a2ec43d0823f012e34cc4ef812701f60d84189830b000e27aa128c07100e6014c03a805100aa00dc579802f14061a8c58481df04a2279c038807300a601d40288055006e2bcc13986d907ce225482089ea84e701c4039805300ea014402a803715e602540178a030d460c2c77681ed012e0d041a3837b0192277c5da876e84a3077c038807300a601d40288055006e2bcc0178a030d4608fc18e82511286251c5bf87e908961bec00289eb12821e0c6444251805e280c038807300a601d40288055006e2bcc108c6a30ed1077e0178a0306e601c4039805300ea014402a803715e61a8c3b48211005e280c1b98a0b03be281c038807300a601d40288055006e2bcc351823f1286251c5bf87e908961bec36c8c9c8423282c0ef90ab140d077e0178a0300e201cc029807500a2015401b8af30d460dac0178a0306e6077c4f389470fd225145d8894316fe01c4039805300ea014402a803715e600bc50186a30132025404b825704360c2c21683fb06b20d841bd80fb024e277a0efc9470fd200bc501836d024100be01787ce82430f5c4a0402f805e0d8c1b88210805f077c4f38037047e04844a08dfb07820f241fd89eb061a31f40178faf1702076c11e84f1231e023c16f8b03076a1e240be801e8243077c4f38899113623dc090869d181e1e3425d85a5042b01ec59f4121909e20944f38099012a025c776825703da086c185837d15de0d1407d80c9024208465b289de83bf0f5c1b28941113221dc3c6807100e601d40288055006e156c695813b8d7e19c402fc0ad167d00de02f82fd027609444f380371406020450383d70ab625041f6889903da247201bc25113ce04ec01b81df074a3b1450386e907ae141a0efc25113ce04ec02f82fd03da) (ReplayFast.packedGroup 6 0xe47774413805e104a129c02f04a514d601c85348f9f00e472746a9805e1aa23c9c02f184d1dee01c8db48edf00bc3f7473f807220ea36cc03918810fde01c802f07ed1aee017803918f11ae601c802f1cc905de017803902ed0cce01c83328d5b00e40178f268d2f00bc4454691807200bc6e7468f8072201a342c0391ae9019601c802f00c9072601c802f0391034e017803901a500ce017803900651a0e01789e08ce300bc5f1461980723b8a309c0391a5116560178eb88b0700bc01c8e748af300bc01c85948ab700e40178ca689e300e40178bcc897700bc01c8e72896700bc01c8efe891f00e40178f44801f00e4007444b80721f62223c0390fa110e601c802f17310fb601c87d487bf00e455b43cb807200bc5544377807200bc402436b805e00e44004345807200bc3ef4309807200bc3fd407d807200bc03e42db805e1f7212ac02f0ff90176017805c830300bc3fc413b805e1f4a093c02f187d044e017803907bd026e01c8308813328cc5409153150d011e1ae861306b100fe52a8a4d183a292a01ec6490c96044a01cc039024e274c01e8761007e0dcc1b48375136626dc01b89ae807f00e401e812713a606c4295809a807b00f44ed8047139e00e409389d3027626bc01f836306e60da44d989b704660c2c6018b47216641d41018017224e0b6c247403f8132270c093803f13a504ee01e89db00f6271c04c89c30a6e049c4e98375013730646094099807a276c09389d30132011c4e780390b3a34cc6f3809a807b049c4e9813b13660dcc01e812713a600e40c081b11386011c78189ce8303049c4e9813b13660dcc01fcc19007d04ee02389cf04661af40b2813b091212140c08255135e0dfc5e491270c96319212ac127088d060602389cf02ca049c4e9901f06c60dfc01e413b808e273c35e8233024e274c34b8cb30d321924385813b17aa32bc55889b707f60dfc3d389af12e2257a09dc12713a6449c04c4039824e274c01c809987da26ba01cc099007226cc4df8047139e24ec60a82910e7d026601c89b3024e274c3b58047139e1adc09389d306d226dc1198bd512fa3fbc8db4039824e274c1b58b1d0276049c4e980390d4a272c34e89bf008e273c60a873f091632cc04c413b824e274c1b5803d868a26ba01dc89320f900e64df812713a6186409389d3008e273c01c837706da26bc68b89b68073049c4e98769137e011c4e7803d0072250c5bf825503da00ec4db8f871ef217844eb403b8276276c0c089bb128a2ec449d8b2f08021ea42fa8047139e271c2a58f03007200ec1e54181807225145d8893b165e04ec4ed803b030205ac1e54181808e273c1fd840d081e005c2498893196e09ec5b08b690b2d04ee0c089b30276270c09389d3008e273c1b5814313963e940c089b30276270c02389cf128a2ec435a8047139e122c01c803b196633341e5436b824e0dcc4e942db808e1af44e742918d7a34d20c0c13b1386011c1c989ce827715d44df812713a61cfc43789450ed615d44df812713a61cfc4378945008e273c1b98369136626dc3b390910d3a0a42093c181182a049c4e1803f807600fc2c081a10bf604ea0c0c047139e06041c889b6830306044df8821008e273c01d8c2912e626ba0c0c821008e273c35c803900761b443bd83cb136504ee21c89da824f02042cf89d7008e273c2ea89c70a96122c65d90a10b2504963258114808f011c09d82db1386049c09289cb0d422d544d941278c7200f401c888d1222214c09289cb0302049c1b580468303011c4db813b05b62f2c4e14125808e04ec16d8b7b1385011e22389af13a60b6c4e1804706c60dcc0c089b2808f111c4d789d3024a276c01e803f1aee272c3b58943121a112c16d89c306fe011c5c4444793a60fb61ba8345807200ec0df8bb30ed5049616d89c3024a0fb45b08317068a26ca18bc37f062d0fb609282db138616841a284b313650d161b98344824b04944d989af06ee0d16351803d007e12ea092c9af024a26dc01e803f068a30f2092ccb1128a2ec41ba803d007200ec01f8d77024a1a3c4e543e18dfa376209dc3ed13ae1f1409d89d30ab626cc35182db13860f844db83ed13ae111c4e584f1007a00fc25d89da8ab70b6c4e183e1136e111c4e583ed13ae08348ce87930ab626bc63980c9027613c44e98039007604945d889451961156e6398379062e2d8406f85078c8a34da278c9d306c60dd41b989af13660c5c63980df0c8a1dc2223c13b13a600f401f86310d3e1a0c486898487db0fb44df844702763a8a25dc3450ed1111e03d85d9138d0fb609d878d07c226dc16d89c307da04ec4e9803f007a35dc4e58447128624341f089b7076a112e4d986a308950fb64e98375135e05ac8988d3287c30fb44ed807b138e1f141f0444b8c722232223c13b1e710fb609d803f007a274c1b4876b068b0d144a1413b8f8e276c09d89cb0e1a02044eb863105b6270c01e803f0d0a2424486896119fa1e9424385ef0bea111c4e3413b82761f1c4ed413b87da0dac040803d007e2eac4d989b706ca275c1eb867712122ef409d43ed86fa0b6c6f889c286d70b6c66389c285b70b6c1b589db0102382c4eb85e1137d0f2e5d189ae85b7274c16d89c707960f862ea89d687970f2c34f89cb06d612dc4ed43cb85b6271c29b803d007600fc2f8858311c6)))) (q (q (ReplayFast.packedGroup 6 0x29e30581d9079501460538a7100a22a2407a8a830b3627cc5fe8a350d42089c0278c6f15221b2c08880cb03fe335c47440cb97fa089c6378909121e2eec47b80ca8223166c4f986cb181e089c2f78f7b1319029e2d289f3152203d454180511512089c6378bfd146a198c0538273044e27cc5fe8c6f152217ec065c62d0a42089c0278a3500a22a2407a8a830d963f5c607845722063cea053c5fb11f6240c59788f7185a1392028c227144203d454189f315221acc3688a35009e032c2d2848912d2397c637836306fa1cd4523910314e243dc0888a5700a203242b6875d0a8a04f405382391c2e1a546c6870b04dd0876356812680a329c42c1811114ae0c4c4cf81290246093c07d80511ec623d44788877182e2cbc196802517ba1e940ec875307f61c2c5c7857b1b1a0d8401c8475047610c470180170eae0a62028ca710b06048c08080ff01f604a40888a57133e01444af896312ca21dc60b88f70fd20cb419888371c961d4c1ea84031afe1b62028c31314e2267c5ee81d907f613ec1b0862d047623d400b8877182e12541988837094e08741ea847700a1160e4108825165e23d461681d909c9032e3598227047e013c065859b1d661cd45b540cb93e62a441138c6f21ee032c47d8903165e23dc0ec851309cb18b47b184fa8197267c07a8a83044e288411f804f13e62a446378391148e21b488190f714e216942ab84e501962cbc3d285130b76016c02c85828b77144c3d281d909f618b447a8877141a0ca41ea858289f713ec2dd46c5868a232a065c8f110e618b47b18a0d06520cb429083d501963f5c093845706661972272c7510ea62b4c362865d0cb6115c2728fd70eca14846768b728d8b23ec4818b2f171e23dc0ec862d1ec616ee1b58eba8b3f3d540424381835e020a113c38317e904ce4f98a910266299207ac0f5044e2cfc362854b015a190c2dd422781ea167c2a18a9481eb03d40a8822706fa0e044f9800709b32cfc1f48a56844f27cc07a822714422a444b48a6509b2291c59f813387d2434424340f581ea169405689ac81eb1b14672904f01ea02b459f85a5026527de6398f1293e701ec4fc8b2693ab076c11e44158f0e022c20a89148a9b19142a689d4888b1914222866c93df0c3c63149ed82fe2a9a4f3c0cf01ae1ff20aec78702b9239668c848b0c2a23923b2c75106020c0c32e800f19090486237812121b10db61b6876493c71d742b649cb86fe449c1ae47cd880234123e3c25510cd1dd640e83768913122429384b88ecb1a940fc8b4886373e9418d893c8283386c56686210346050215bc3d91666375a086c6b50e36043415b4665814e382c3e34419861a0d0c1a082ad17720334079817d0232007c06f40a78eca029c53d866514ea1f3452e89e7145a106451f81f906ca0f5c4698bad0c6631ac43e804f12a61a7447f88771aaa197c198877508ae0324602441981561d940538a7b07220df44f38a2d0cca29d420c8a768f9b155c3e3c765014e2cfa332c9e30cca1f1c05546bf8c8e190c4e54665844e27ac0a889eb01021e8435f8a19037e279c516837114f629dc4f68a3f07ae001c24383131ffe0fec3e687570c8e199478f8949929234ba332c6450c8e1d744ca866501ca15c23e6c08113da1e8453b8a7b147e43643748aaf129a2cbc5cb8b9514d23df43e649ed8d7e1d946aa8c0e93d7020459f49e7810229ec368875493c7278c0408a7a93c71afc3ba87650bc22aca4f0c08f011618824efc377108e088a4eecf0b1a322c2c35a871d197d276e0df83711746422c0944473850209f423945c78bde171c71049d791660dda023c315008d16a607381151e2503d623780f515290e262d48389136d254645c8126826711bc4a88f7f0d8a03d42b98afd0265274e0738360939f150c69b49cb8c8a449c604449d811e1c8424e49c784062d324e1c30b096126fe2088fa7174126ee042856c936f03b47f18e6f027926ce2358010935f11a4083413f81da0e142d3804d1f023f0409f49a78c9233d24ccc70108d633024c8c761006d26162f785f51696171453c47bf81da0e1410687be8dfb11c437e41338266013a1a8c0e706a2031a4bdc4750a0525ce38d85028387105c0e14971867a19ca4b7ca371946289a405c80b1126347400b49418eae436248ec6c11e3d24464138a4891cf10b414f869691c7166463a48dd85020a0c01c48d99d623e4a45fca3f08b6293a455c6450c8e037a451cafd1d95222e189888b002d0f86106837907c23be237ec6fd0ce91f5e3eb89a29137069c0bf83ab201d22368098766892b1254010815f01161e24189888b881e245230dca8f150a2cac54544cf8b4e15ca24ac5450f12041c0468495035e3da4267806b02be186c14c81e31eca37540d685710ad2222c19c835e9117169c07848539c0a2a32427c2e10531210e2188084907b1bcc3788126907729bc8d385f100f629e2403c5bf0d1e175c0c0410982121642402c3d51fc120066e08a608ffb0f7c093416786d6049a017c02f02cd1fee0178aaa807300e40178afe869b00bc1a647f9807200bc4cc4473805e00e42394509805e00e428447ef805e00e461947df807200bc64f443d807200bc21e449f8072127a16bc02f05ad129e0178039094d1f7601c802f153d1f6601c802f15851f5601c802f1fd11f4e01788be8fa3) (q (ReplayFast.packedGroup 6 0x28fc3c883c10eba27bc103856501de265433942c3806e1d7437490d911a505be3b5893d16de17e42fe816f0ed6251c3f4893d0fee179c2f2862b056e049c42a836b058e1e3c166842d0a122b8c16142cd85aa0b32163c2c71b1105be2f383c915a236242f286f307fa04ec24740378cca29e40d8852b02de29f47be87bd127600da3decb2f182a2e5c3d4857d14ee0fec07d8d8c82df199453c87bd036242ac51f904302dd1ef63328a7921562bdc51f40378ed62bdc51f87610cca29e41b98375145a00dc50c411982fe046220ac1a90829067e3328a7914ea067c5b340a38f7a17bc1138a690cca29e405187c9147e29ec3df8a4f0626085c3b5893b182a24f45b787d101f615f42958aaf228a234a3e8c66514f2028c3e48a3f167e29ec1eb87bf149e104418982170ed624f45b78d8d027a45146358a748f93028c59f87bf149e10448488a2d06261e846b8866514f21ef40518a7b042e1dac49e8b6f02a229d46358ac5078207b46ea903d17411efe0518a7b0cca29e410b876b0f7e24f2051c7bd0bde1f241c780a28f931f2452787c51bc51f263de85ef0822028a3dec66514f21ef41198a2d06e634c43328a791636054c52787bf96de29ec5688b3f02a2234a3dec153149e1c6c698827514f629d410b83c91c2619943b58a788f73086c59547778fbe0f647a8477180862b423aac8370ac2138c22c812707da0c0c767474b822e165a38bc13d217e1c5a39ac6c918e11cbe1f380e88da70384042838c8b9704f485f86d28af32e5453b456386f624d4079902a8a770c4c581850193da0efa26dc53b113d0b3e09e806b08e215c41cd8d8b01760ee2166c2cd05871b84371863f09b614044a884c684af199453c86a30d4a29dc0a88a7484a31bd409d42178cca29e410b83731459085e3aa82170cca29e409f83751431092e1288766842f199453c8369147d065e3648256831727b41db417187860bfc1c7866514f20da410b8a7d126605d467e8e23173e02a42148427031e142440780cb127a2ef4440832b0af224b40de81bf1631032e3328af714f102a61e182ff1132225c43b888106560e7c49682cf032e02a40b880ca82eb0f0c17f836912be25744b28877174e22043f48c4b06561da41cf892d0852409c213824b02ea0b0c0c58864842f0e3c2b185ef042d158e3328a7906d21dac49e80310b5629ea0b7c16f0ac6199453c8369149e0bfc1e1893d177a0cac4a387e912762cbc4408a7d1266183c2138429125a05d434280a91e69158e527893d006229ec2f785aa842f199453c83690ed605be527893d127600c45978a7b1c4629f4051ca4f0f8a1dfc3328a79131e2bc42d5835314d2172c5bb87bd14ee1c8410b8acd034618e48558a3f05fe0da41e18af71fea24f44a289470ac629745de889f11ee1fa423e8c4b065614ac06481790e5e28642d3816f1e3a028a397c1bf1d4231447b183fd0db1172e3e2877f0b962df451f45cb8b56070c28887b907f6199453c87c50efe2bc41a98a69149e263c17f836907862bdc812893d1276251c5dd8bbd0fd2312c813842705da12a43a586e90df61a7453a87d116ce138c09345ab99362b1c0e14563927a2ef43328a79189607b41b482ff07860cac4a387e91db225dc53d877f127630544408a690ac63cac2bd8581138216ac3de83fb038637ac1cf84f50502094a2d5c66514f21c2c38d8a771c1a1a7434f8a7511b23c7a2b1c66514f21f1453d8af712ee24f227ec78708220c4c3908217159a06a42d54315837e286212fca8b00f629da00ac561002a03620a8c25f0c860c540a881650ec5097e357864317e60c544ca81510e6a1d6c4fa84fd04be121407287b084bf0c54357846f16a2190c5f98503115a1cbc12f44fd91263112230c5ef1c421e2427e43158d5e190c237846106160c5474e44618d5e190c5f9899502a211bc2308563220e3a722b1c6af02a22a542d385a508de2d44103838c82a3158c57e846f0d5e24c43b0846102a215cc2d3838c8ac72bf4237915b0d5e2d444988ce704ea190c5f9856308de265439780eb0b95118635786430d6211bc8ad86af16a2190c119823919ce04f454a85a7009e15c4077808508c201ba3b2c35718c91cd632389a48e2f04f42b4856d08d6039403746d3827a26ea2b3c9b900e6159c36686728d9701f444846b3935e2b02304c63117d60b4c4ef41218b4e04822ddc471184912a62548ac68b570abc69e83608b3734c438d8b77036e14640e1456b86c633448bd42c7858e10ba013c027005609621c4c8ab219d04268cd8a870b360e243b5893b165e2d7c53b8e230bde43cc8dd854b0ad6168432386450211166e8c2859b15120dec2f08a610b4e26da2cdc37b048e1c1472143898b360e24887459b871229842cd85d114ed166e1c480ad150e0dcc5188771115631ca1c4c7bf071228c41b98a868b07010c55744e580fa219a26cc57101922f1a244cb89062e2d821f4c69f200a0a74494432d8b32438215ac303029906d60da84051ffd09ee305860906d509ce1f688bc843f192c32480df043d09be3f287c906a60ad2113cde706a504ce3bb849316c2044613d8596814f1c5c05340cb829e20bc1e5405f8da61e92028c05f019628842d58b0713e62a44028805f0722291c00284d881eb0fa459f40cb80a2017c1c88a4702662cfa02fc05100bd) (ReplayFast.packedGroup 6 0x10640b88a3f019624f45de89451762018c49d8b2f0a260c3c2ba840311ee06fc5e08377103a108c1b588eb07f6028c52787830f1a297401b83510bde3d8c2f6442387aa31847d48104883330a42ca810507a63ea21a8c31319ee192c3248299022a42341b0430f80c605c451f80cb12762cbc28989470fd2028c5278bdd0f521e9c5cf8a690bde1c2c1878a191a32199453c898f057e2972187c10f02b62d846c6909f196d056e08783131a26165c248909f1d320d846c6813706a2056c55a42bf86d206fc6f5842d07a60b242ad41718cca29e40b88a1906ea2c740b88a19037e199453c837500c6263c5978513061e100c15f8a7b0ed625144a388f70fd22f041c4c2b706d60e24209c5e71ec6049a15fcb2f061e0fec0b880a3149e24d4211841900ce0fec0518a4f126a0c7445f83e70f0605c4186841306c20de40f282df047a0afc0798aad006e33da15fc783057e0a3220cc30f07f6028c5278935063a22fc1f3878300c605c4186841306f2106481581dd055a2d84286857888330f9c3c1830d01e6311c6ea841888472cbc18783fb0146293c49a831d117e0f9c3c1806302e20c343d085ef1c42104c1bc8423083240aa211ca2d1c4209dc56b8ae9165e199453c81dd055a2d842868a770d46159220cc0f3188e00dc4f4441386860d6c07981a5188d0c3e031851302e2286405187a90f4e104c1878a7a882706fc3328a7906ea018c4c7876b1b12251c1ec87e9085a0b241c4c5e50d750c3e0df866514f20dd418e878d0ed6251c3f4842d0852142414f8889193105c60518a4f06f605c4123830f006e03b42ae430f861e2cfa0b8c17106f6028c527830d07121e0c1f384b108310e260b88a2d0cca29e453a8655127a2dbc5dd86a506f6028c527830d20a629ea0b8c30f027e05c2187c37b0146416c527426f87ce46720b8ccc314f5028e031866514f205c451f80a314f609bc1b1837306ea28b450c841308460c3c1858b4d0cca29e43b3869d0cce0e2487546678cca29e453a8c771aa60ac453b44238cca29e40b88a3f038201ac1068a75061e31dc53b89890561104e3328a7902e228fc1858a9714ea0c3c3b38c770d3a03a453b430f8f4224ec5978e23091238820e0c30b0022070462a42c388021a14211882f02760a547ae413986f60c2c00881c10271037e11c896d16c22dd406f426f8cca29e403184011726199453c8217078e0f1420087a1131e17bc71085fb0c0217fc315876b127a24ec4a38bbb165e1fa467e842d059214241e581270b2a139c2718a5d04de29d47e68eb484df19941968a78842f100458f8d891c45028e03184010cca29e410b8071879236245c940638cca29e44c78a7d04de28fc0318a750f7e29ec10b830b014629dc161893d128625144a38b6f121a2ec43f480710bce2b4459f85e50dd20c3c07686cd01de104c50c89bd01f606fc7a5869d056e0fec1fe83ff024e0d841b5863904361c3c33f430f8f7e018c53a8b3f006e3b2a038c7bf167e293c6b8826f147e018c53a80371a6e01c4163c6cd0cce440212bc5991e3908b63ae847100e1067e32386431156449c1bd89f680c7018c52e85e10f7e29ea00ac1810faa204c00a40978372279421440638cca29e41378a3f006e1efc53d8217012e28b47d286a5127a2eec0cf80ed045a0f041e48a4f061a018c1a38a7703da322c79d422d8cca29e43df8a7b042e025c5168fa5127a2dbc32788d30f21067e3328a790f7e29ec10b864f1432067c4698dd6833f1efc53d866514f2085c04b8a2d1f4a251c3f481bf056e24f45dd86a5045a09bc51f8557131e0f041e483db149e0c340318a770c6217943c781811252196445481ed068e210c22e40978f7e29ec137809680c729f401b87bf14f609bc51f864f061a018c0cf8aad1915025e11f8217147e155c3328a79131e04fc50c81bf0ed625144a38bb10fd20adc2f385e50302025c40980dc845b29f43328a79058e095c34f8a2d14ee192c11642c78c9e00dc3df88d304de28fc1878a7b042e29f4163893d128a2eec5b78bb116ce2b4422b8a4f1ae215c420980fb1a6e10446464037806e04f23dfca7d04de42ac51f4413819203b46498a18862b138c22e426f862a29ec0b88d7104de29f2139c273098d09be0b88a4f08221f1464d826f09fa325a205c30307d90c5616183d714fa028c53b87bf14ea330c3328a7906d2263c49e894716de1fa455785e70bca1ba4379825510ce102c3518b5302420c52205c66514f224f45b785e5131e179c55786f304aa219c2098813107a223c66183d714fa028c53b89470fd2251447b8943121a2ef42ab836902e21f2419483310606036c0df8deb16a641dc205807903361b623e4c93d16de2abc37483d70f7e29d466181ed12391efe3328a790d3e31ac5b882c68f7b1ef42ff83ca8f7b24f449d8b6f165e044c3d2467382de049a2b2c63914fa17fc38687a709ba1b9c5008be905a210ec26388a10d05123e2d3871687a31bcc1e88dd6859b15a459f42c78cca29e410b87688587199453c82170ed505be35687a4806f071c3328a79131e14ac0d8803714f6085c3b5893d12762dbc60a85e70bca05bc2be857b05861e4455783d9024e060441f82cd058e29d2166cbbb131e18cc44f80af07be10cc5b3865f04ae07f2163c66514f200dc53d82170ed624f45b782c3155e))) (q (q (ReplayFast.packedGroup 6 0xee44f081150a9a162c2c686451bd213446ed416980f61e1c189841101ee04bc1719071011e46b4553864500d613444f0858b0b1a376a097c915051a01a455340f788220c4c3c3807b023a0a2c07b411da1ba046207bc0f720e2047408b863c823b0234189807b08221d545e28363023a1dac49d8c150efa03ec03d81a1006d0476028807b1c3d03de189807b08221d545e281ad06a6005c07b812f02621b0470d408d80a21044189878700f600dc546808d0c3a41c408e81190516078c1a98361178a29c407b80fb06f60dfc0d089071d49047620883130f0e04741b084e10626104408e83610c3a41c4046878700f605a416f83b702fe007c06280b913c2095c10a41698626104408e861d20e202343c380170a3214440b483b702fe140c4ca827882d31874838808d002e14441898411023a374c6228278823b1044189878700f61ef402880fb0c3a41c42f7808d151a1044189878700f6023c29d82df050e2f141b1866b11de46b4553806b09a204745388e271f1e04c40b48a64823b01ec01b858d023a2cb2335c07b0f0e1044047853b05be2f14143861d20e219ac1fc837b161e34dc322811513c119ae30e807b011e41c403584d100f6278408a858d023a2cfa30ec08d08220c4c3c3866b0d721b4448a82e30c391b4603d8aa700d205fc6c0841c8d73104418983610e423162335c08d08220c4c3c3807b0cd604661db8119077d19ae04682e30c7b1c8400b425d860612fa046c4110f0e01ec046808b04ba06b40d2853b20e21d04445801b03d21cb4398866e84bb1044189878706c2097483882af0352078c30e425d80a20c4c208835b06c60d8410d8a8d0f0e1c2c12e82990456363451a8a890d462e1212ec71b011a1e1c1898021082a1d04208835b06c2022c11e872d18ce0dfc12e80dd0cea110c70e45a580a21c2c546835b06c20d8c3dc427986b60d8411e826504c61d1a110cc6f181903760288a8d047e28841ba8a71133e01ec01b853718de321c3b5893b128a251c2eb85d30ba230545d888f70fd212842be8d7f0ee618b407f84750b4a2a2423d80630a46314446288c711960dac1ef88110fe618f411082790ffe012c18080dc8b4b1c6c0db457980a2266c52a814b028e12fa24ac95f174e04b2243c7830d3a11d425a846d20c511ce11981650c861ac2056c76b09b501e603c814e8157100474640818d720e0a028c051010227ca04fc07b0cd5014604f8487015a001c055808100a2178404f8487015a1b4451d80310802225c4ae85d51ee23c84711439180f600da056c47307223364056447399b227aa1c1c5d3100d0df637084730dbd087e3af821e81eb216c7e4409f8af21efc07a837d07061e242d28bf700d2027c07883130a8a278c3b1409f8f7e0df41c180f50b4a15e42a2878917ee01a42b78313092a05847e5840d186e027a3dfcbf501e91ef648a8aa700d205fc3f344e189c218723aac78703c607944f6861c8dc720b409345798af219ae2ea8036845308a481f4667a38e2982332c155077903d604080f48af302040284565837210142144539890e2952039c6cd00e5136e0558a8e897f131425f87fc872f18cc4a182a9128e1fa449e8887177624ec0df872b08520f1c26d868f0fd60e5c18383ed098a16fc2fb85f31646059a26dc5d30301029e3b5893b165e00ac0fd81f303f225bc26d893b165e029c3f58631151646145af40a7928e1fa449d8b2f127a2ef4297868f0a7a14fc4318447089620540538a5907862d4c19581bf037a036a053c5f516be1e94053918489b724ec597893d0c9e08cc35b80b70bea2d7c0ec87a507f61c2c31987130d2a227c3af864b0c9214dc347836106ee04542048a4c861f0da474b417790aa22e41428d070dc505c67b1812702f20f54195416f97862c8c09340cf853e018a039c57100e611c43358c9080c704ec800403782e228fc01b8a7b0cca29e4031898f01970f5c1b4876b1bae179c2f2893b174e1bcc59781770276144c20187bc814719c418184da806f199453c803714ee033c34f806302e228fc065893b165e144c61d80610796215c4a1890d127a1fdc5dd80a30f422e546188c691f921592067c66514f2018c0b88a3f019624ec5978513006e29dc61d806106ee211c1e588a106d61fb44a28bb11286243449e87f706d2028c52787a114ea033c2f78e2102de1e9c1fd83130c720c3c50c81bf0846088c5d584750096348c61a85390251088e11181d1001a315a211c23f0d460e34778430f8cca29e40878fb506c228b410d86a318d105be03180370e1a29da067c03714ee05c451f80cb12762cbc5ca8062806f05c451f80cb12762cbc0518a4f0f06018c3d0830f07f60c4c2118e210f4a1c2c0678a7511b6190c67b80370aaa25247bc40cf80c61e842118e2114d20c3c201866514f205c451f80cb12762cbc289893d177a2d041b4898f02de3e3c47983191f620dac1bb8755103a033c06a810282df018c3328a7902e228fc065893b165e1e842118e210f4a028c527830f07f6144c4a288f7127a2eec3c1878d131e297401b8cf70c9619240b78713118a23ac2ae805b09ae01642598c1f145a46b4657455d8a462f0c2f64423861e0fec2118a19021e363466644238aea018c187840302e228fc065893b165e144c4a288f7176224f45de898f037e2f041e58377103a) (ReplayFast.packedGroup 6 0x10cc60545a186f6328201cc0010071164e01687d48b1b00ac3e9458b805a1f3a2b9d10d034915563b381e28a9b3d9c26d41c186f607020cfc311033d0cb62ba832c83bf0de40ef45498c924292280c313160513b638e8c008973190c56a427186f209c2251c71d1071121e1bc8cd0832f0e140cb44798e3609d222fc64309450e0623c814c82cb467c26d41419c8a078a085ce0f09b503e67da83810a01026e1b48e2906c60dd450881410216013404d81650d7a407c07c87ba828338a411981408217042c1b4814186ea026c508410b86d20dd4508810b1c520d8c0b2901e81b3173c01b409b86c638a42a0847901b205048cf848905ba28f422f809b129e026204dc97f0a7628ec2968b95049a2c044af80fb015e305c5d38f8301361d9a22fc489147a0b7402686cf14722444200895f12c6305c5d388f718ee290429d8a3b18363b7c23a80fb09722a8c2908d9e82831b3c0268489028216aa06cc5a714760364524807b80f6174401b40d98b4228f42d38a3b0a5a0b744bf811b1c520d8c5ca824d16022b2c4af896301f602bc46a8c17174e23dc7c18767013231dc2f1847b013628e4182844707be206c407810301b2337c2b085df08bd026e37d847b05fa1b3c4be838f0f06026c0e384870cda0e1c337846520c213b400d8664890f1bec02686451ce2272c20780830a4e121a2a0c541017a00da2a0c51b06ea284423c8e2900f6467c2448a3d172e17844af8a3b174e14ec04c426d8d6e08cc8648be10ebe09b229dc46f0b4e2bf42b4451b948e0da40f145198a36316449787288a03043c1bf835c88471d7c325823b0c92108a270c6450c8e045219fc1bf06ea18b419f842e884704541b0405180a2108a24dc0511df5112602886d2883b014430d441580a220ea1d7c05113090e36028885285d701443fd403f80a200fa173c0511eed0b8e02882ea85b3014483442cd80a23b0a155c0511a4d0a3602885408517014489f428980a2152204ec051013909e602886dc84cb01445a5426380a20e3212bc051146508d6028899a842b01442d641e580a21f2a0f1c051151906960288a6e83170144531417d80a229120aec051143d05360288a8682630144540412f8a2607641b5411d83b2094a04cc76b18ee0da4520408f8dc6053203acb7300c901b603d80370bde0d4c7168a7080ab015420883130f0e01ec036808b00ea0d8411a82df04760edc1df860d02fe007a03ac06d011e10443c3807b0a760b8c145907100ea04545b08cf70b121124166407580da01ec3c3808f082214ec171827880db01441898787082205f41dc83c100da01ec03a811d03d21d8c09782770eaa01540988a8d150241a4519815d0f221c2c4a9907111fe0d4c566849b01323a148334131862601ec208806d0f0e01d43aa8bc502fa0ee41e08363023a07a43b1812f01f6015401b813106f62c3c8388721002e045c2aa81b102d22a0c51a8655127630540d0413180a20c4c03d841100da1e1c03a8755178a05f41b1811d03d21d8c097852b03ba03ec02a819d071a042c08781312136155463a9035025a1c8449d9071182a17bc2be417d862601ec208806d0f0e01d43aa8bc506c604740f48763025e077414480fb00aa00dc0d28aa7213601ac7ed817d206a453c39090710bde0d4c58785110aaa04c42b9849d08ae1a740a9812d036224ec60a8e2c82a7014487f412f825e054c5d0412f88221f8c1bf8b0f20e21c2c1b1831300f61d543c3811d03d209dc0ee8055078204bc08b815d01ba05a60218dd682bb01445468ad91501054e20887e306fe2c3c838831300f61d543c3811d03d207740d2812f8e42426a03ac915025e062a036c06d0f0e0c4c208805506b60de41b0822b02ba098c1328153055e0d4c27e80750c4105767ed8dd31ac5054e189841106c208cc02a807b006e41c42ea81199506169454440f780a201ec70f8a8c80db0c4c20883610f0e01ec03680f703c604641df81a920e21cb40ae40f780aa01b47ed831308220d6c1b08787047a374c38d8b77076e41c439c873d157e0abc1a9862106f63ba402788ce80db0c4c20883610f0e01b43b181e7047a1a24324868d053241c47e985110f0e33143a3406d80a20c4c208835b06c60d8410d80550f0e01ec01b806d047a39440f181e502320efc1e081a920e21c2c0628a81150e28cc42986a11216254a062ce51025a404c4a1890d0cfe02362ea8a8880db0c4c208878700f6363448a80c5011a0a341db817f00d902362088d8d062601ec034806d803e10540a9405581ee0c4c20883610f0e01540f2841d05be374c146806d00d20aac189841106c21e1c10a826509da1d74322884f002e1c8483880758a221d1a02ac313082203dc1b0878700aa078c16f83af1229015618984110f0e0efc0bf80f706c202344ca816904ae0b6410a835303b6319c33a807500a90b663c3808d01ee05a40bf8995062610441ad8361046a0b9c16c8b6109c21b043a386751c2a125c2c944e1866e252212bc31308220d8412b8215050f0b9c13cc9e120e1095e18984110f0e0efc1b0807b0c8e076c08c81a918ce19ba10ac787047a1c6c28186ab20e214641578fd282d305fc4ca831308220d6c1bc83f90e6a01ec661405580aa164207bc41106261e1c03d80f70a020eda07bc0f708220c4c3c3807b025e023c171907102d2)) (q (ReplayFast.packedGroup 6 0x220407184db08021bbc11a86db0bae16e41d38307060a12fa08cc4db0a721004319817d05fe0464440839f125a1b5c2db8d468233136c29c811192ba328a071c64f13920b62062c043018a42ac53840c580861ba40628875150503160218391018a038c4e48b2d180603b40f690e90b4e0dba071c6e901c5031602186e9018a038e34f80e2818b010c3b3893d17762f7c37480c510ea2882062c767128a23dc49d8c151286243449e86e9072206843b980ff0dda1bbc06280e390ea2a22062c5f10bae049c29b847d08f638d436c871107be074c5f3406d8032051c18581b3008601b408880e306a63b5c06240e3828e006402181b305b201b454186ed0dde2a244cf83910582105c1728723210a288463787c119d622342f78945176223dc2eb80e304362cac38786d882230e440d98b2c818b0d4c0e180170f82045c08c406d828e00640d9804305b201b40628b8b14420c2c78d839118de32c44a28bb101c6005c2e88ed714c9038e5c58a2106ea0c2c1c8841706c203ec09180c90aea17444718a64818b2e2c510837515122a0c34f857506160e443db8c6f06c2155407d8589128a17445d88a650246032463a406d843606cc0218a830dda1bbc16c8a890d3e267c1c8806d0bde0d4c160822f05ca155467580c5144225142eb870f11ee1b62036c1b304361d645448a83072201b40b58a2106ea35dc23a858f0b322cb2036c1c306ae354200cc0190eae075c00c87570946051c00c87570eb21dfc03681112122038c021814119d629c438d83911c0611d468640e380321d643ab86e9028e061c39380170d5e1bfc232846d0cde081c0714187828e00643ab875908a2061c00b86af1a39061e37486af0dfe09d4242846d0cde08e4071c20f01c5044637482d90e3611e428186ab1a3a08e433688170886044400b838701c701bc07185ac8223143c0c3406d838600643d7811080331ba40a3806d031a070c20b80188267070c3928227026500661aa87c50952006417d418d80da1f145bb406d80da2ddc0e181118dd213b2036c14700da070c08884a2830f117c35588170939030602380c106b904463d987b503860fec3ae8643017e061c2498110830f010c510899f00aa295c16c8a83072229c429b80dd19d2050451a8767072e2f6449d40bf8c961924185837b224e407c10f406d80aa051c18583912122058c05f86430c92192c16c8043028233ac54180a50ed21c6c52b8a71133e1bbc376893d127625143e085370be2221c60a8bd911ee27842eb806d0af612fc040805d01f611dc465835b06f608820b1c2271f561f047128163002d02fe0a390910dd20c2c1c8818d047608e438d87c1030e3b1416c8043028229c429b8e030bde11d405f835b06c6342a0c3c5ef06161ad434985c308ea02fc00b835b0352068c1b1833b066e1d8c09e8191030e010c1c38c52831b0c2c3b18e850319064653881e3183a29920a3c17d01362c6c1f98147032205f41c880bd0efe22d444f8537147a0e4c2464295891632cc666419186b2051c0be809b0322251c3f4893b182a0a541c8877f0f8a410c5bb879b147206cc1aa83fb07820c1c51e8a25084e25ac4d881a105de094a14ac147072213d405e877f0f8a070c5bb41918ed605f20a3c391017a0e440a38537036628f20a3c19102fa290c1f98a410d3e0a543b4893b182a24f44438bbb0f8a2a6471a82cb0e161c3c38883cb06ee051c5b3865b039a15048248a388a8325fc1c8830707da06cc21987731479051e1c8897f0dda1bbc36a813b208628e40a389c50b550b2e0be8a4307e6290434f82950ed224f41c88e350322250c48687f717762a644bf8b2b17da074c16586ed0dde15048218a388a83250c486817d14860fcc520869f12fe0e4418381b3147a175c3f087fc8597074c5b3865b06961b8421982cb052e0f2c42b8447060e0a120c8c17d14860fcc520869f052a1da449e87f72086064214ac09b02f906ce3e2877f0b562bc41a9419187e6290451c83ff072205240be8a430d3e25fc3b4893d1276251c44088870fd206441e283c703661d4c29f83a7050612fc2fb8382836728e41e383c5110e0fcc520854107222a64521897f1c6a2f641838395097e1b9c2df870b0bde317a0c8c3ff02920e8c1d0842708520a541418753060e06cc0c884bf0b7d15060be8a430d3e291c2a091b90e6d11ce31c903121a90fce25b8359813e291a158c3d90275087e321821e83571ad4185859b06ba0d647f7834f0356190c32488d7002e0fcc1a1840d056211cc38083a88b37192c11c86b088e70de423982b11e5e01bc38483ef01d108c61188b1485cb2e2c172816a832b1a840ca43558f8a166a1a7c34f06a9067e322819e8b5f16bc3c5461f8b5e189200ec5af0039007e2d7801e89a716bc26944d18b5e134226ac5af09a917362d7861e806f173401b45c58b8a00da2e4c5c9006d19ae8c5803682c3058401b415782ae00da266c4cd006d05660ac803682bf057c01b44cb899600da30ac615006d184630880368993132401b45518aa200da2a5c54b006d15162a280368ccb1e0401b463d8f1200da013c0270d510656006819489531f14254461d91ca3a7a2b7c313137d000600088dc8a8f151c2b7461ba1ce078a2cdc77f0b350d561aa87648c1b1a7c49445cf8052279a1f0c6c107c116b607387b08b4b) (ReplayFast.packedGroup 6 0x21ac76e8533026903660be854b046a220c48f817f073e03641e6821c82ff08d4140855a81b30e9c3738145097a036209ac23507960bac09d81f31341037e26d85ff0c0217d40448633046a1004049814d09362bec4af895d10d63b7444087f70a66037c140828305d5037e1cf8c57078e2542049c4db0bea0994185813480f31ba437686ef0c9e0b64071800901120e3c319809300f205f40bf80df21222f5435b82332246045c3038c6d0a92045206fc4db08020c2c1c786e904ae037c0ae83710ba219942a587631eaa192408a884b035a08ec1ae879d07820ce465680c7112e05145e841ad8c2a184400b41a784722d8411d83571af6212a06fc30b06f605ac1728b8b021e35ec06f417f89b606942968e3a80f3136c37786ed0c6608d40d380790e261c540bf81a50a5a21ac133888310de178c76f813b09760f2c0c983a682ff100443f81a280f3069c26d86ef0dda18cc11a84010ba206b4299853102fe1eb40f9895f12ba21dc44087f713420e9c02e82db118220cc03c8c56835b136c3198d46834f136c20082830dae136c37786ed0c6605fa0d1cef512b60574148825682ff08d46a386130bc6049a049c64f05b21bbc07180090dd21bb404485d10cca024c0a640b189120572049c4db046a2c045ca85330a62257444084010bc6049c3ce809307bd022605884db09360bfc0be8305060e1d4c17e808919fa17444af896511aa1fa426d8401029a0e3c3278235026e152c3b1817f02ba178c09385930f3a0f7c2b083c108620324656864d138e0cba0bfc16b05ca106c6bd838a826f08d40d28c1b0bc611ec3fe40b185fe05f4182830705fa136c31980890ba202c44af895d12c6259460b88f70fd204d409b837b017e1d8c2a58551034a08e441a413789b6100417f817d060a0e3c183875305fa08d40ae85e3037e09542c9862d10ce1e7429083c1195a10ac1b1837105da283c12b81a30d3a2f5489186070e8d04d62f784150a961d8c7aa80ab8c9202aa058c4011c4633f42898b9f0bde105438a82eb0a9610c47aa80ab822a212a044c5d10cc901de43883a68013193c16c818b01c6136c37480090cca15143ce83c100ee14e42008089029a2bec4ae8881015615c42b682cb006e05144d9828a8157136c29c8401029a2bec4ae88810782151417d81a90ad202ac2e485150b3217bc26d8401029a2bec4b287e913c21ca42d3815d037e32b421588e906e20bb42908b4504ad02ae0c285390782051488f8cfb07420a2c0d382fd06720d6a044c4db0a721004332879d078215140bf818505f606a42b480890b92051488f8cfb034e02c40d28bdd12ba259444087e9051603b405540b18b3a165c6c584910b3d022628a81351126188400b859d0b12161c044823b1ec206dc058835d155a098a09ac18509b614e42008615035a06bc0d28bdd12ca1fa405580ed026a04dc6b080070d6e308a055c3c102ba02ac656817d06c60cd41ad42fb8b8a464c01b41a99d7e355c8df85c882ff136c332879d078215142b8856d0596171401b81a902fe33ec4da82fa865f0dc412b42fb8cca151401b8145075e14e420087a912ba259434388810fd20a2c5ea80bf09720bbe0ae836319590b2e3328ebf09d635f42e48c911c2a05fc6b040778cca1e741e085451c86418403b82b502b90386325864901c10ad62d38ba88233192c8bc407789b601dc1fd811884ff15143328fa304bb0c4c0d28b9704ba053208cc313023615143328fa3034a046412eccf70c9619240b0820f922a27842e441198c66053424d8b9712ba1fdc4cc846b097a15c43738d8b1b35020667b83510c96108c324861102c2222a03bc17d09b63a347d181a48013193c16c818b01c61bbc37686e90102046403b800883130c4c1f384b080ef136c2fa84030f5625743fb888712be14e411a85d71c860b6c0c0817d1066175c31980770b6a3ecc12e886a80ef01dc373827f0d1e0e0c15a886a8013046432782d90316020429c878301c6136c2fa86ef0dda18cc11a86e90312130c3d2895f12ba21dc3fb86e70bae1e7472182db04aa0f040be881510b60a14004830103960ca4197836701b5062608c818b010214e407184db0bea193c16c86ef0dda1ba40c4814d172a25943f4820e84eb06f40dc8166841f1e0c11a85d70f3a390c12a813b078205f443383cb080a06e42b2842b06ca0bca0c4c64f05b2020429c80e309b61bbc37686e90311068e12b8b5306c6363a0c4c7830bea08d42eb879d1c8604ec1e083cb031210140dc88930f56061c44e411981c6136c38a849b0e261c2c32782d90316020429c86ef0dda08d408c84050d5a175c093418d92362d4a08cc78309b617d437487a912ca1fa4721823502fa04640c3c17d06c60d9413682568233201409d83cb19121592088d0a319ed020607184db0222038c26d84010c9e0b6437786ed046a1ba4440818d030e020436d85b90f3a0f041d1408181c6136c20085f5046a1bb4377818d030e1fdc443838f0c9e0b6431986e90dce0a0414185d701020e0c3ce813b086205241cc83cb023213d400884d51331063644388810bea1c4c38a86d70daa175c09d83cb029216fc3a983a6830f1d643fb888701c6136c200838f0bea1bbc3768633046a1eac4b287e9030e1b9c14082830bae0e0c12a839910ce04647c0815d195a06fc1b88e60830f))))) (q (q (q (ReplayFast.packedGroup 6 0x1994163c5511a710a8608e818b02ba055412b83710182136c0df8009046a05341508fff054e139c2f083528543030426d818b0dd2100429c8e43050f17840f1426f801204c408e815501821ba476286c1029a062c0ae825706e2136c0df86e90cde1d5c2f081e304de32247ff426f89b60fec20083350a710556137815504ff17840c5420b87ee2bea0aac00902621b0c374833b02aa08161068b9b058e19d20aac009026209bc19d86c301821e3411f84db023a05740df875305fa1ba40be828d06020c0c1b3891d040a082c0aa83f900de11c4504866d029a1d5c7ff83fb059d055609e86f10de605740df823502da20f412a83df10ce10c45a980e502aa22640638c1701f604540d284150af909be060811d001204c437481e304de09fc29c82ff02fa08344dc919d0ace420c008427f89b61a6c48e815d02fa0d9c3618783037e081409e901d078241842388a0909b205344398fff165e0fec6d5827e84df00240f1811d02ba06fc09882350dd2062c137817d05fe0d9c06a8539050e07b480e83c120c20cc426b8bbd112e178c599817e850f062c150828686af058406342a18f06174436186750cde119c275875d0c8e058401b426f823a062c00481e30182136c0ae81bf026208d4374845f041a126c1378539080233f48ce8965078200443f4842b09ae0a841a9c5e302fd0cee29c82ff076a05f2143d06120390306060823d00123dcc098423d81ee0e42060c391023a002409886e9018203de2e8818a818303dc3bf82fd06761a6c20880c11be64514564864506a60d5c143823c86af228c1178d8b12290d4e208856f06c20a241f58f971145030609e90650042076c102826301810cee3bf853905fe05f4039c9b900e634da197c5d503c5047608e818b0012074609886e9024104e62dd8138823b1d4417e8009026208d4374811d03a2136c2f081e309ce17442f186650a961e74286814d093605fc19783fb08023ed429c810f19ee3d041b08645047a0b7c0b083be865f0a6c1e0854b0cca2bec4ae896511021fdc3f486e7200a12f41b18037028a0e8c29c83ab1d310c962a5850c85db09dc83083b683a3178408e81b303c5047608d85e1023a05f400481e30262067c09c83870261047600481e3082a06943a981310dd20bfc29c81d1118a0c8426d84e7023a0bb44af8c170af613e429142ed8a26076427d411d86060bfc29c832109b604743c18415034a337c3ce906105da305c4af87a50936190c1c342ed86060c043a982350af615f4081881b088e11ec0a6846d0dfd04760d2875311ea23c460b8b2f171e345408e41d185fe14e420a81a50bc60c0c0f18753001207441e982a105da136c190c7c50b5613f482442ed85b222541768405037210aa176c81902061ab431d42d9965e2e3c09741d1846a139c0bfc05d124e1be208ec753034a105408e857c81c7199417d40d99a72141c2d440cd8ae21b3486c40898a8a3c6203bc4bd0b89002606c875300ee14e400480e309b6193c16c86ef0dda18cc11a86e902fe0334180830303a2257c4ae896511aa305c65a87f70fd20bb419283270642035c06a85cf0aca109c21482db04aa049c2c9815d0d5a207c42d8dad02062b8c34e8c210dce069426284c10876022413a814d20622eaa176c5e30b2615820e8c2350b2a022a066c6e90c9e0b6403b81d10a71022e3d387150a262e7c1e5401b8116006c066417f8a72136c0bf81d19c8605f20bfc23506020c0c20284030ab61c4c2ff87a512ba1fdc2f18255024e216c1ef828509822b3a06fc3e708b624d40798343068e0de415640d98c9e0b6403b85390f06002407184db0dde1bb431982350dd2037c0a6849b03a214cc29681a501b20fec201840506260cbc0ae817f05d90cd62b18a9282ff06fc0bf836701aa208c4ae812300c21dd4082432f821e3ed40b58e9906c2095c0be836304361a840fc8f9517cd036600481d10a6214cc31980e309b601dc06f814d0936099c377823515f6257c4ae88d510ee32d43fb80d904ae1a847088be717da0fb442c88bd1f922b3c27f8c5681b300240e8852d034a1224004864f05b201dc29c87830dde1bb411a86e902ba0364176c8e102f9074607184db01be053403b80090dde18cc435895f15f6136c0a6849b160217fc30085fb0c66227c484886b123e099c20183cb06ee215c45982cb050a0744006847f17550b2e1e588a10c662b3c62b800d087628045d586a113bd099e2fa8ce281bf00242e880de826b122c35a80c90f060a540ae80d502fa0f9c81580e9055a013c6cb850081bf002407184db0dde1bb4319823501be069420a852d10d6257c61685e30ce5037e32782d900ee14e43748e4301be0fec2a587830101037e00480e309b61bbc376817d01be22644af813482ff2d045de80d8826b05f411a87a7173e04d4385871504ea049c0c38b3a826b144c35687a681bf152c37786ed046a235443b8f0302ba036606a83671d9e32f401281270cae184c2b040898a96056c0d6840d0e3e108c68e4079909603ec61440778c9e002407184db05b21bbc3768633046a1ba404480790bde099420a85f50c0217fc06f817d0802036443b81350b2a0f2c140886b0c6614cc298817f00ba0b6c460883318ae053c03b892282ff14c42998633079a26841cf81f3110a003c49088c118ad04d643b86330e2a) (q (ReplayFast.packedGroup 6 0x286c80a82098bf61a7c876420186ea284c50b8a230802147a09cc04700cf03b4033411f86e628da033c46b099d011e000830b06c600444e18343068203bc037820922f5000609c830b06c6019c07d80011806270c15c804720960d72023c13f00030c2c1b1815d06e2095c5f78001002201bc077834280030d8c0ae837104ae04ac185818906c605741b882570272019c07d8bd5061600041a080470f3a40743bf835b06ba448c117826104b614a47f8404780d62622000cd5308d605741b8825706c604ac1f3813900ce03ec5ea814d023e0c2c00087571ce20d74115808508a60bec27985210402136c29281c280030f9c29c836302ba0dc412b81390262019c07d8bd5029a18c408f838b09b610047d181a5082a2f744af895d12c6305c3fb88f70c5a148427984bd034a04ac07d8bd5029a057418580470ec602143328431000a180c00086e487170c2c0958df2827304e40ae837104ae31cc1068c110d9a03bc428801080cf019c12b837102ba0dbe07689c30b4e2c44008406786c642ac26d8bef027e0c2c095818901de01bc7d181a5008e021403384cb133106261a189b30ae104ae2a1813d1322011e115804680cf15d4185812b0a3e0fec20085390f060f9c0c48c8308b60d0403382ad17aa126a1accc5b155e2a421a9c19b1bed0cf62fa8ea6867717dc1e5405380a60ee2197c463134d0bb62f682db11d90ba629c80050dc20a0436f823506fa130c2bc83c71cd60baa16fc6c313f90b3e64a858e858f1b943708713098d0aae3258d1a854f1514066811d048d0a9632c86610c6e0a8c2c642a1835a171214dc53712f2076468a8e1916ae275a145c36702b90a2604d876a850f015452b426f87da2322133c52b0a5e19942e242478c7a05842e4423d8d56190c0dd8503198a0eca105c6ab0c8600ea102c37b048d07464af820a82ff2f5c3bd416383b21fe2083c6c3040903460738449238502ee3ce8009867a15c2002c00509b60e440048131096e0cba044c005047a136a02fc13302c5001600480bb03160344002817d02621ba42f085d103c619947628207058d01162a59054800b034400481310d56190c04480bb008a095c002853902fe062c02f852b0a5e18f408389370c2a202a02fc1310d56190c12b817f00be17bc2fa89370c7a152c083c1070ec5017e12b805f031505fe0c581a5082a14b402fc4e700be21cc2f182350bc228340bf405f965e017c3f54005808a00120a7c1ad0b910116068800902621ba432180bb037604c422f817d0316224c38e8233154211d40a7853906260b340228b2506c2069420a815d01f620aa0a7c4011dea306c0ae82910349034605d818b0112002409886e9029a126c06881d1029e05cc143854b0c721b0c08e824f0bde06b45ca82f712ba1fdc12e863d203a00dc83084bd088a13a437381070e8e09dc17483be84bb058480e864510524182127c6c3023a18f42e48161048b11142e2414f8a7200240988089017603440e8823f029a18e424d818b046a33f4200895f12ba259476e886b11021fa4143878d029e0f041e18c1102f9053e299839f07420a0414d82830c260fb442f892510620bcc37c842b00b206e40a741d1829a099c0c540d1829a02ec0c58089001204c4068853902e6099c2a5863d062633dc170864509c205842e48611035a0b348604173834a105478040d1811202ec0c5849b001205cc27382570f4204c411a800703a20dec0ae8cfd080225943f480d083a305340e8830b0c72093c4af8dab172a10542a58244849f0c2c155886b0a56091656480d883a30994671866482e702ec0aac287031504763238d6a819b1914234866c8177002405d81d102b903063c184d705da137205dc00901120334060817d06ce139c0df81e3026208d437482a1017605fc1529059166502ee0be8367037e046c0b681730bae1514332879d023a41842388a090ae205346c5839b1f2e03c405d8fff07f60efc48a82df217a0a2208ec17d0a723dc4200889711020a2a060c4e703c604c434d85390802030408e817302f6451a08ec235023a0a9c0bf411d880204c411a80c102fe32b414d8efc819b00240988089046a1ba437986f10f1e17542f3854504aa219c08e815502fa11bc06641558a8a3c341b381bf065621e4439887b177a24345978bb1112e04a47a68deb16a610bc122824f0a720fec634863d04ba02040a6411d826204840ae40c186e20ed412b408984de04740ae815504ae030426d8009026208d427380890a7210040688895165e2bec16740d186e206fc5998f4b08520f1c0bf4089801204c408e84e7011209bc0ae815504ae0dc40608753046a1a6c0f186f30f1e17542f3863d024e0344167c1510299034626d81bf1ffe06d4201836b159606944e786cd0b32278a044c009026209bc0aa82570182136c08e815d037e1d4411a86e902fa001c18083030a72139c167814d066a03442f785f51efa18f404485c8866b0f041eb901d03c50b3e004813102a209ba068c3710e1a2e547ff81b512be25744b28403104a21dc3fb87e9166610bc16780d10302049c1f6885506d60a1426086e6859f04a4124833085430f4c1ea817e84df04740ae815504ae0dc40df8009031609bc0be80d5059e139c15042cf854a0a9c5fc8b328543178411a835284df0024098818b04de081c15082870ba2) (ReplayFast.packedGroup 6 0x126c66786e104ae09dc24483bd1b1615b2052cb950222053200ec5990f060004075801c80cf01a420a81a5026200040be838f000a0b9c052895f12ba221c3fb80e90a6e3ecc435830300ce100c2028145098a130c17541458d221c4c36f4067800205f4052895f034a03a429b886b06060bf47d989650fd225743fb88ff000a08d41c7855700ce126c37086df098a0fb41ef8859114a2b8c21a865f06460c7c2134067814a257c000817d034a03a429b8fb312ba221c60b84150f0633dc32586490cee14dc11a8dc90c46281407d85bf028a019c06340e992ca1fa44b188f7082a00040be82350aae1e34075815d06ce06fc18980f107f637ac402820e814b10540d2800102fa08d43c1838f03b21ea43d2851307f61c2c24d871307960ddc1898cf70c92192c40e80f1014a14dc07488df02c73724311847501f6040c0db835b0236098a034c00101362c7c121816316be0fec7d190610b321e0c000831319ee0edc0f4871700d2096c32684830a8d096e2568b0a82c7090c000809b0f061dac49d8b2f16be312416a87a30ed6251447b893b182a2cbc49e8887177a0e3c12d8265131629ac769860b02c61c4c53683cb06ee33dc324864b014a03a43a9868f061e07cc0b8841f065103a64438fb101d21a42132c2d50f46305459788870a6e37241a98b8f06ee22cc1308e190cee19ec27787d71f62028a130c00b08761a4212dc2d50f4628f45cb87130a6e0a6c005825a84bf18c4051425b898a1a42121c783000203ac1218599003b3cdc00e856c8487000404d82010ed624ec597831312b203c2107c3d301c103ae3c185a7056a15b483080eb038903c63c18001048641841f5846b056a15c46c580f1041d090e3c181c502b20ee2100c783000217bc2e48159038a4184235846083b70a440ae418985a21072091c9a3085a2014093850906d60b1420e40ff99ee192c67b83510c9210342078115211e165a074c4c5088d03867b182ec81730dfc13640678f0633dc32586490626019c46b80e5017205744c483351d1a0fec1b0823b122901ce26d817d034a14e417382ff0f9901ae51e86051221019e0708cf6803b362c0944011825215c2000c01d0022019c85580ff003a00447d1807307ce0f0403580010ed624f449d8945128e076c4438b2f11ee1fa40c48b2f1f4603a45428a5914e618cc29b899901fa1fac25e839d0b7d03a662480e90e161e8c35a8701067d03fe00e80111f4611ac03983e7078201ac00086650a8a15c4064833905f6132c04281c71eaa1dac4a1893b128a08044868b2f17620fec71c822d150a288c52c8a7304be0ff44d881bf0d3e048c07d80ff06be19c410d8680845b1004114d1a11255080649d8947165e1fa42148201042745d449541e1927a24ec4a2894711022cbc5d887e91c72109c21481e1040306fc51141e1831e06fc0de82c31425076e49d8947165e1fa46558189942e284c2528a22808f15140c4856c803b42ac4e1801d00d6011c2ba88e2808f0074023806b0002076c0f087570eb21d6c3c1856d0ae20d1c24c845703da1d241008213092a033a109ce030e162c7c6244201950a042c87441e1803a076c023806b00021e6c3ce85c1208a1ba439d870306160d1c1a181ed06f20aec82581e10402115c34a8e51202604b405a87db127603f42778b788403013c2b884b503623df423a86951b8e241c09641db803a011c03580010cca15143cd879d038a15b42b886e90e721cb422b846309320c441a381ed025205640ab820303b61a647289013025a02d43ed893b230e2cd453f4129806e3afc2e4401d808e03bc00e8fa300de1664064806b000204e479b818908ae07143ab844113ba404c0968943127625144868b2f1762033c5428a23146e2a2c87481bf024604a407d824313e22bd20e2c9890f39007602380ef027201ac00089890f3a19943b5893b128a2cbc60a8bb111ee38e400e80e9150a288c5398a59151603f40df853703421dcc5ec86030c5a3d8c07f847b04de148a074c92b23462d7a00ecc15165e1d643ab80ef0d6a128c074804f038a0cbc042801d047232cc2e3869508ea1c2c6e387a514e5071626a878509a10626332854505f606a42b440fd8be217d453940cf8bea24aa05aca8521f22a2a039c01107ce26e43828471045a25c42b8406b86de057400090ab09b601ac1e083e7002214e47d18401195a46bc0d2406b808e04c485584db02ba06fc185823500d61c0c4c4870102da03bc1a3834306f2095c10982ad0042071c03981a5082a033c29c87831b76170439d80b4819f388c4af896112c6305c15488f71ec618b409380630a6a35fa05ac5011772116c0ac83fb09a6173455e822880e7150c741406b808e0b9c85584db02ba06fc11a80011c861e7429c866504ca100403581a517ba14dc4af896312ca175c60b88f70fd23d8c6bf862d195a033c216406b89b614e420087590eae001411a89dd0b32053424d892b0ada172c3cc8fff1bde25744b180c9038e0a4c1e384c511021fdc25f857905d20c1c29f80fd0169011e37d894100e50006855804700d63e8c000406b808e01ac09cc9891c8500061b18001027245ec18580470256062413083b500d6071418e855704b60fec1ad806b01f633ec100866505f6132456685c884c30c2c6c7901f155a1af41a7425ba2f608fc1ba8a23142e))) (q (q (ReplayFast.packedGroup 6 0x1e9c1fd893502b204e20c4d0290d6e1cba0b8c5ff0c021c541e587a30bf6262c0008a5b0ed624f449d894717762cbc3f4816f0d3a1a9439788c282df1654377829d0cb505b657d895f174e31da055cf55061602ac3b141658a9619947aa8e4307ce26240ac8fc682b702fc0dd4079891632dc666402d82b601e450d4029805a00a40158fd912fd052e5c3898a829328541488a28828b17ec37782d9024d04ce5dd8b41113e19a432f412186a61b2c16a818882331ba44c4865902da164a028c10f00a104461b98210821b297c5308a3b1b7e1a7c1b48d0f226d03f6535869f14d903c6618812681331dac04c838081d7292c51d8dbf080205d489b40e98ae629aa072c00b08fd037e357848b19662fc206dc6c918e6083460881df030a1e543ab87070f2d02ee21688d1085102c61a282611cfd02b600080a787f6002204ac44f0c9900261868008811f116c84882ad0ac60d02034c66500d101ce332832480d3154469b400982d6037a001c551048d000600184b70012000c0a8814d09b600040be8005093618e4034853905fe100456f8cfd1bde257c003886b097a2bf445185bd01c501a6004800302a2053423784db000205f43c186fb186a1b04090875d02ba3dcc1b381a5172e257c43b84d88013000c25b800880cf0c4c86e836080432154093400980061bec004846f21b224743ab875d0175002600480030df6000404d878308de4364360875d0ed624f45de84d8803b0c0420540098002026c524801d1472002458f8ca28013007400186fb0cca15143ce846f0012247200ec0011492008404d801d0bea3adc04a401d8006000437d80211486292404d8545203a0f0486c8121003a1d7c78780f107f63ffa010c151000700040018391028e00840348235026214e417f8067029a18c42d581b3000a17bc0d2853710ea227c435885d1312237c441891f157605b46e3860300e60df4388867907963e2461884e3027501ce0a4912e80d30004001814700e6008404d83910aae06cc034407380ce000404d80210006051c728876b127a2ef41d8808f028e0f0c76482ff0722155c5de889f061e312c195853f0a7a07cc347844b102a01cc3b588630786251c3f48b52811f39441c88a530d3e1da449e808f113e14dc0d98a4c811f1a7c3b4893d177630c44a387e9127630544a1890d110e1dfc1c8875306020c0c3e281b30b561e6c52685ef07821dcc0d085d708e612fc73e80a280e706f43e1406b80be089c09980e70f821244839859680d31dac49e8bbd0762251c3f4894511ee24ec60a8a6b14a217c42eb853705fe312c1e18ef307760cac0e78f2b07be203c06d81bf18a205c2033c003009f1dfc3e285ab06aa2ddc0e185110219011e13a862d0bae04ec19d4021a086000e00080210006292426d81650c4e296454280ad127a2ef46258047014e1512023c0010c4e05945248a59078602b449e8bbd0656032474180010c4e05945248a59078602b449e8bbd0656032426d830f1896251c3f4894511ee459c11f8a73014e3b641e189a30aae1e342b685a7144606fc7508c4d01c22d4c1fe85f909c9000e0108001008e15142a180730a8a3df409e8761013606c4001876b000e24ec5978c150f5238b41fd822b0849011e0108001009e05f409885390802011c03385f50f52257c4b288770fd2256c7b880b104ad019e03480478002013c0be80210a720f0c20081a51d1a057403985a7008d013e000802100ce01ac2fa808f0136155c027895f12ba21dc5d3888107621da465880e505fe10041e18c4b125a0cac1cf81cb02963e344078ead07bd03965288a131f4a1a7c513829114a5013e010806700d617d43d2870b019e2c2c68c848b1e06428c08b8cb71886187c08a804f13a1023e04d8b1f122101ae03380698b32008402340678002026c010876b127a24ec5de8b2f182a019c0358b5f18920ec48c382d50f46221c711860b149a1dcc29b8b571f62098412f829a80cf000404d876b128a23dc49d8b2f127a220401086650002155c3c680470b4e019c3d287131c4604bc50988c511d606fc7b1855c80cf17bc16e91a10b9210045b640218002155c1c780670a8a150c7be80211492136c5398af7127a24ec4a28c1511ee023a010c001071e019c7be8003026205f411a8545027a071c3b0852b0eba155c00282e70042053424d8b951602257c4ae830311fe1fdc66786e10dbe095c13b84c5045607ac1ef81ed114a2e0a010c0670a8a04f4010875d0f0608e425186b509aa1a544cc90610b81000e2a2813d038e14ac04d81b10ed624f449d8887165e30545c781d90f521e9468a8dc91c5a0f2c1bb82610006111c45980af090219ec44f406780ce136c0348fa320c216643c18f37203a15b40e2845708c61ba40728119016901a6000806702ca02b44a387e9128a23dc49d8c15127a29241c7855714e601a407e808e814b251447b81bf0ba6175c031862c811f136c71687730a6e221c5dd8a85134618cc7d8889f0606023c545869f0c0611ec618844707be231c452816f062a148c37680b4811f2a144d18677016e281408585bf1862174c2eb8193011d01a626d89a3000229242ab878d040203ac51181bf062603c41fd9025041e37aa033c0671f4641842cc8069026200040be8783000a0b9c00e85f5014a257c4ae88ff0fee0c4c67b90a3029a) (ReplayFast.packedGroup 6 0x297a03cc053005a174449d8b2f0c1607643d287130612207c5ca86331c461ea41fd870b182a24f40008a611496023c189809901c206fc03c8a1481c324ec59781d90ff223143d28713128a23dc60640999476296c29b903302c5014e0298e51005a000405c80e119621dac3b3809906c60da434e901302921a7c4c981cf14362e5453581c112be14b412684d70e02235460b886b1c863e0c05785e314a211ec182858b07be16cc2b041498cca000450e84890382013453687010a5209c4721879d0aa246144958c1b12be11d460b84b50cce0fd409480fb01c6060c6d940e180a600b449d8b2f01c22e5453f40e1800200b402980b912762cbc4958e5101c105161f48697085103a634b8096814f144c053889e81c3251447b85e3062624ec597893d17762e543d487a503b2144c4cb83fb0e261ab418483cb103e03842ba8009148603c407490131f6a2872070cb2f0f4a1c4c5ca851303b2305453686670a5a038205cca5f127e2982029c6650172014c658876b0ece286c1b1809b0d3a02fc185810d8ec6166c2a84053805a014c05c8665000224ec5978e230f521e940ec851314a20fec3858713011e04342a58080821b290404d8309103e0f2c49d8b2f1c4629441898c15127a2ef44c98a6b028a36c4610811b08ea094c0db8b59145e07d42ad40b98cca02e43b5876706c6026c34e830b0b3615443b180bf02b245ea05cc02d00a624ec4a28b2f1762388c05c854b0cca00b400087a90f4a0fec385810302e206b411d84230a9221344e941038a96199418580ab0ec6108c0d640b9805a24f45a0814b0bc624ec5978e23182a2eec00086330f521e940ec851307f61c2c38986ad06120f2c40f810d013602e40a282fd06263fd452640b98c66046c0818a3d01e21a9405c8a2a820730847fa80af0205051649e8b41029624ec60a8125147a03a450b412598423e0c07d847506b606dc131410d8c66052c848808f144e293488986a50bbe051409380f583ee196a074c945176224f45de841881c3227c2ef80a7815e094c0df809589f618b2029c02d0002297c029809512be2e9c6588655029102562a580010cca388c3d48a4b00b30fec04040538002297c029865500971dac0258a2880a7000452d8a5f0f1a24f449d8945128e2eec5de8b2f182a23dc3f48e230f4a07646168bdd14961c4c356830907f62314475881f011e014c04d805880a70c4c332878d0d4a157451484d704664184029405994761ab442f87130e16261c33b8c31012a3cc423a81b7145223e425990e900b2169204ac1bf01c205ec0bc818c811f0c4c1f3808e80970d8c0ac809a805b17d40168e5101d218042ff85ef0002025404d80a70ed624f44a1893b128a1fdc4868b2f176203d47368a7f14821e9c61d83fb230e01f41a283770626212446087f100a2404c3518fb50096286c81785a280a3152c2558be908ea088c028859681eb00040168095013617bc2ff860101d2029c72880f50ed624ec5978cfd1286243449e87f717761e9c201807d068a212442d88c1021a064c595410d88060ddc1fd876b127a1fdc5de8997230a290c18985e30182056c57940f58136394430087d70f461dac49d8b2f0e1a1c54356816f0115029e04d854b14be29846df810d14762cac34f838f0ed224f44a1816d17761fdc4868403186201f407a82ca812b00b4074854b0cca00040928095038a073c49d8b2f19fa1e9c0538a50839f32c43b38a1b0912404a0e2c5ff0c0200b400085ef01d2152c0928665012a39440b683fb0802100c004816b00fa0d145298a131092216c4608c7706ea24f44a18b2b17761fdc486819384460b2c71f8fc882db1e9c0b6895f174e32c486140958c0217fc2f787d71cda1e8c18580950ec506265c5810f043634842cb40959ca21c3438a86ad079605bc1ba8373143a09040878317012a165a0b7c85f0ed624f44a38bbb0fd205bc80986a5091212bc05d412594be29840b683fb08020024525402d81d2152c33285ef000204940c4809b0ed624ec597802d19fa03fc528402d94be1dac4a387e9128a2ec452089930c0217fc2f787a3057e286c01682911ae50496074854b0cca17bc00081250312026c3b5893b128a2cbc5d88cfd02e303fc781884b01f632e2078cc7b01e10496074854b0cca17bc00087a30312026c0b8876b128e1fa44a28bb112762cbc49e8bbb0f461c2c2f7808b1e0618cc71c884b02de045c34e83f1024a202a0b8c171128e03fc3f48a4b22c20a4415e41898a961994055417199623c0c50a40e98c0217fc2fd8a6b22ee03a4879870d0d3e31dc255893d128624ec5dd87f7121a2cbc5f48afb187633f409cc68300fa0b2c42b88a110923f2471f822281d317ec4c5800114b629ac30085ff01d2026c16e876b127a24ec5de87f7165e178c09c8cfd0f4e46841fd840306ee0dac18980c1024e056e18786ef0ea6007422c81328273026c3b589470fd225145d8893b165e24f45de8bbb05ba17ec4c586010bfe1c2c38a87a3079605bc352876f118602e450b40e9800217ec52d8a6b027246840ad8cfd12be2e9c3b580e906c605620adc5fb0e1605c41ba902902b6285a0b8c6010d5a217c2ff8715079610042fd898b0ed624f449d894717762cbc3f4816f0d4a230c05d81bf142e0e140acc233035504e62fd8a6b03121dac0b8893b165e)) (q (ReplayFast.packedGroup 6 0x1b7c23d81d504e5003e33280090002062c007852b0a5a069401680590a7203fc30882cd010101660be84db0802001c77a81da805b0024000818b001e14b40d2854b0cca02ac08186110c2a020c44986b5218d003e03c866500120b9c000808909b6003c2a5802d02fa023c4ae8e230f52016429c408f8262062c5de889f1f6239240998f030bc60c0c29c84570b26057409a8367106d00b6004800101120b9c03c800f0a96199426d8131031608d401681651eaa257c4ae896112c6259429c886b0fee23dc3f485df05fa178c3b180ab02063c0c32481ad034e057408a82c106ba2d1c1b18257195a0aa41ca86d90e261b82007c67709b604c4000818b034a023c0be800f11be257468a87a51c461ea40ec870b0e2614e41fd8313024a046c3ec400f8bc608d45dd8bbd113e3ec409985df060611640e4800f0cb6246435383650abe129a047c1a50cca136c000818b005a257c60b886b18423e0c17e80fb08ea2f5435a8cb30aa21d8c05f821503dd01e600484150a9617bc332813105ce00040c584db00f205f407f853908023bcc43981a280f30024049402d9c461ea429c83fb011d00260168a850012153463b8078801300040168a670ba2002203cc0b7151500563778c510cb5002649e8001005a299c54289a30bc6002404d8a49002a2a2c34f804a80a725145d8893d177a1dba025cbbb01e230c45a08633122e051200ac02d0012292404d800114ce01e42f1893d150a012c2a58015128a23dc2f18bb1127a2ef44d187531e06288c0df8cbd0ede3d8c278401597760054533404b805a0024524800114ce178c49e8c7f1776005654286331f62227c18180b70216026451b400980f200b45428633001224ec60a8943121a24f40008a67150a0d8c08f8375144602dc0e08a8b0d3e028463f8a73141e3e0c22b84750d9e01343634009800200b453380791286243454289a300962a2c34f80150012296402980d3144602862a580a081a724f45dd869f18f6178c3328881037e048c2ac81271f9a43a441686130dd2322487d40538a9615d434f86651286243449d893d0c66268c44f8bd9060e014c51180a183120b940d64053927a2eec34f8c7b063a25142f189470fd22ec431981bf0246049c12a81190b262064420879d21d207f41e0842f085209241ff89da80130e3c2ba893d1776299c542869f18f6178c4a1890d0fee18cc4d18009037206fc5118053146e38fc83b812706d62154458870f032a12ac14284ff159d002649e8bbb14ce2a1434f8c7b0bc6251c3f489a30011005649e8bbb0002299c5428a8b0d3e31ec18e85e3168224ec31989a318fe29cc44f8f8f015e028452c810d17b206e4080812300290286545800114ce307423d8f8f015e24ec60a8651127a2eec542869f18f60c742f189470fd2250c4868b7f13461e341c780a11446014c51b8e3f01d2034a050c1010141012e03c8001005a012c05b810a80971994025854b1eaa04846668a228243012c0b28a59127a2eec5338a8518f60c742f18665128e1fa444089a3023606fc09085310a6615648748b6718a2019437481270e7e1e7441683c121f504860b28a59127a2eec5338a8518f6199449d8633113e2f6418380b7020628dc1fd80b903c20464644404b927a2eec5338a8518f60c742f189470fd22d0449d8633134631fc539889f1f1e3074057804b14b20c1405b8a370172049c00a877b02021cac23b836a80f300b4542807915161a7c49e8b411776000453386331346048404d8a49122e178c61880f1028b184c44f83030b26158419390e8824300b403c81210a962a14545869f0bde250c486814506ea05220a2c02d00f204842a58a8515161a7c2f78943121a0524000802d150a01e4545869f037e048c09081450a9624f45dd8a6718f617bc33289a306161d8c2f181270c26071c326845304cd05260c48a228247251c3f4893d1776048a0a2c54b127a2eec5338a8515161a7c63d85ef0cca251c3f48943121a24ec31989a3113e0bf40c48763144606fc2f1800914b20c1c182814506f228dc71f8127023205fc21885c90f3a19341f781e711361a2a0a2c305060e19943fb8633141e17142c984bd0dde09f43724009863a1e341c7800907f60512091c6ef18a22b9a090c93d177600045338a8515161a7c63d89470fd224ec60a89a318fe29cc2fe8651021a028404d82dd024230c43158122814329640008a671276305454586510f1a0c74050811f06ea014c511410d8c661a7c49d8c150ca224f444f8943121a1fdc5dd8307060a03d41698609079638fc2ca40f588f619c41f682810e2222f462b40a1927a2eec5428a8b0d3e31ec4a387e9127630544a1890d134604841f48fe70d2e049c239836a8097299c2ef89a3011e012c207840d1446224c35a80bf014102e631986ef01e901e62f78665005a000405b811f00f2152c05580ff22cd01e605b8a37021624f45dd8a67150a18cc63f8a73113e01e416e85e31f620c0c04ccc3103f2164c874407985fa17e42fe893d1776299c54280b7021631ec51b86650d6a01e451180bf06f6043203cc9470fd2250c5338a851346012c52c82a90e56156a025c31d128e1fa43c6838f011e0fec7f3804a80a70e1482d404b837e239c4b5402d80a6000404c8079000200b402985d10caa012c05c407980a6000403c80998ba2) (ReplayFast.packedGroup 6 0x18e40d2841502e62e5c296895f12ba2b2c60b87f70af61b7c23d801d117a177c263403380660004112803f0066002400085d1149617d42008ca321da257c34e8ba70ed632c422a403f8066000411280330ba200cc00480010bea00fc6df8a611b521e94351895f14522e9c1f08288807f00cc2fa83130f06002437d86ab0c861bfc721809b0ed624ec5978b5f0f4a0fec3858d1d047900ce3328009007e18bc31c80450066152c0248d371516294c5218007230a05d45b480988067011401f86390c5e00cc0048067151643cc529918500f243b44af81750d3a2e9c521876b021215aa033c62f0cca1bec7bc800f03da026c3b5893d12762ef4597879d07823eec52482dd104d011601f862f008a00fc31c800900b22a2c01f8639001201644cb8a6d0c7e19043a8803321e601a404d8a430ed63e3c49e893b177a2cbc18c8c2d03b200e42ad825307a626a202cc66500ce3de201fc033001200fc02c800314b2024404d8a490c4e459c04c876b07861b0c0d6893d1f220bdc1178bbd1446312c1bf8da4812300fc00480590092000c52c8a8b0cca152c7a089a300661bec1858073011e34dc2d085ef035a047c51b84e114460b043b581bf128625144a3890d11ee1fa43ce862d0782252c21482f107f60ffc2ca83610796086c3878df880b300fc0198009000231fc53980ad1516016452c8091011e024a048c9a30cca1bec08f8a370ed63fd4351893d128624ec4a38307060a1fdc4868c150fd241dc04880970ce23072048c5fd0bf203d42bf82530ab60f14048408f8cca1bec5cd8c7305be1d740474059807e00cc0568a8b14e6268c33280090df61a6c04d8a490ed624f44a1893b128e2ef44868c150fd219440518c1d08f6016451b86a320ee025c1e58377003a28342ca40979912025a02cc6c10cca1bec08e80590aa20abc12e86210a2a00da051c76b12763054328893d128624341c789a30bde17f402c8a370d4641dc3658ff506020c0c051855b20160f4c4b58252815b29cc33280091ef2190c033800f0127189c04d8ff4807f00cc004803f0092024c04d876b127a250c49d890d165e000c49585ef0132001c513917314a6145c4c186010f4e1a8c1fd8e11187601463fb83cb06ee228442386191e52014204cc54b0cca002437d86c30132091407340998a96199400486fb0b921b0c02480031e821d8c32284e11a462ca40ab866b0a321d1c6b0879c800719942a58f41062633dc32284e102c2000c0d6840d2181024e00480490a96199437d830b1a6e067c2708e4300e617bc0d6892b12be2e9c3b5836322f608bc1ae40738a96199469b84e11e821bec2cb85910d82036c24c80d90cea0cdc3ce40498a9601cc4b380e70c2a045c5ba403f80660024000803f0126026c3b5893b165e01e4189876b127a2d040a5893b182a2cbc02481d9172a1e942898a6d0cce290c3898ff5183a02bc12983cb0602035424f40498ed624f45a0814b128e1fa449d8b2f12862dfc3fb85ef05ba43cc02c870d15f630ec1fd819b018217ec51585ff0bc61a8c1e5837702761fc40244093801200fc034807912be2e9c3b3876b0d3a0d8c5fd855106c6199437d879d012645ec35f8f568127199437d8c7305be023e0d480e280f308b410940698d36002201fc66500023de4321800f03da026c3b5893d12762ef4597806700d21e94711803f0e1625ea034c2dd18964682033c6430d5633dc2a8823903ba32cc34a820b1b06019a02cc6fb049e1b0c08e855080930f4c0fa82f104b2252c02440338002299c3328009006636fc5308059013603ac3b5893b165e2e545cb85ef14b6152c82a8f410c8a000a02cc0590f4a257c5d38cb1022228540cb8a2880b319942f785fb14b6152c69b819f1a46285423a8cb11286036c4868a290d462802019c00114ce19947bc86ab0c8607b4007809b14761dac49e893b177a30546258a4b062633dc039852b0aa2296c65985fb1a11003e103806880130024000818b0ba2003a012c00101ed003e00484db001e053409880010112062c03c852b0ea614c4296853302e600cc0be802502ba3bac2f78b9512be23fc667848904ad009611a80d500b202642ff860100490166201866315f61e4c4af402581aa0d9c18482eb103e00940828bce80670024000800f029a136c03c818b0ea605cc295803305ca06b477540338012136c000808905ce003c24d814d031601e43a9817300b225743fb86df097a33c44b188f712be23fc18e81310a6614c40ae81bf011e178c7b180330ab2197c0e582970e7d023e2f7826680f3002426d800f0936053409882e7000202240c5802d0aea152c03c817d011e057477585ef0c222e54580895f05fa23fc07c8ccf04ad023e11a80d50126023c04ccb9512be257441288770fba1dba049c89f0fd6208c47d8873199e1dba047c6010bfe17bc332808f080601dc6f7408f86020c0c1bb82eb103a116408281331a7501e6000800909b6062c04482e7001e053424d802d0a96199402c895d0fee1b7c25e807902ba0b9415040798012136c000808905ce003c24d818b029a00b402c895d0fee1b7c25e8cf104ee177c2a58665046a06fc2f185c50bde184447484f700f214e413e806280f30f9c280405989b633f43d380ad0a7100b611a81a5082a05cc1268b97159602bc4af895d182e1fdc2ef8f8319e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c02783d5037a11cc194842f03f207cc01e82f2809f00041c8869f0ed218c401c893d177630c44a387e9128624343fb8887177a0a1c34f83c3189611cc0f9804f0d1e0d2c376818080af000c02b8a43163600040448a8880af000400180090d3e1da449e8bbb16de2f7c03e80010d3e1da449d8b2f1286243449e8b6f177618c402b8a4700d6144c049c5e700e5015e049869f0ed224ec5978943121a313c31887790a260dac42f8377128e1fa449e8bbd1776015c1ea81bd16a607e479d8329003a10cc50040938d3e1da449d8b2f1286243462786310ef2144c1e58811128e1fa449e8bbd1776155c04983d303f6401c41b844d0606137c59940938d3e1da449d8b2f1286243462786310ef2144c1e5893d17762c8c09d4091927a08fc3fb800115121de41bb8847068a23047b58dab044631a203ec359149101ee34f876912762cbc4a1890d189e24f4453863117762dbc03589470fd201ec0c78405154a1f1c05d407b8d3e18c43bc8c4f00e601f41ed8867043101ae37b87910546196a02ac76912762cbc13d85dd024d00f63478862804f049c25f88550c2d000e00080030722009c2ea8a828073000401c4027804e027c00140278002000c0a3839100121c6c89e8027100629c429b876b007324ec7798286804f00040018147146a009c14383cd1d91009e00080550002267c89e861b0dda1bbc0c088a90282051c8818a351f4a24f45dd865d072200242ab8a5705fe3ab422e4003800602dc0008003150a2a4401c807b146d000e01c806b000608fc01380390012016c000803d14e243dc57b893b128a0c4c59788f70a262f743d283fb0e261ab46c788c506fe088202dc001133e295c8c082ff078605d467e8e23173e02a45a1850b08520b24284885f05e6015c02d90271abe0b0a001c0010006014a03dc04321ad000e01c806b000601ec0044003800200e401381e5000e295c31e81410ed224ec49e8bbb128a23dc53890f70626000459787a50e162f741fd8a35028200242ab80910dd2186c001874f05b22292048c0010d6a1d0c3a28521198a0bd43168bbf091e31ba01ec6b713ba34642458b0b007a08c40d6408f8532423a045d0a313b901ee35a85990c3a2c2c46b89e2804f009c05b876b00f600e449e808996de160a03dc02700121dac000893b00f629c40d88f031a3231bc2f780e080f7000460a8b2f0a6e18144bc903f0e160fec8c08313046606dc1b0847519a5009e000802700a72a0c0298b911bad01a6025812680a700040218a82804f00e4013810b00022a4418d8a36804f1754013404b8c16012a013c001004e010c00080390282440c3b4893d12762ef459784e70dde25d4000860b133e049c025c6ad173a1fe201cc001149229044bf8a4700961a9451282331fde22d402180390ed624f45b787330ee231ac2f28a3902f60f04093863d00a609dc2804053927a24ec3fb8b2f0dc2144c356404b80022924520897f148e1da449e893b17762dbc3fb8733009608fc45a804318ba31ac591817b024e163445c800d039a072c3f582c70b6a1b92025ca49148200242ab8007007202240008a470ed224f45b785e512fe1ccc2f38181115228945dd8d9103e200045238769127a2dbc39985e512fe179c093813b12762cbc28987f717762d9c02f808b0d5a100c0bb4039800202f2014c00100a9009e89e861a801300040aa809b001201a451d40098002474403d876b127a2dbc0478027171a00043b5893b165e267c5488a891876144c00440278ed624f45b7808f171a000433b876b128a2ec449e8bbd011e267c0148027007208fc148876f144100a6000899f0d6a1dac4a288f7127a24ec3a887530bbe012c14a802914421a94029404b80022a4460a8b2f21ee29c403f81d90632029a01cc00115221dac49d8c15165e24f487b916514e201fc0c881d91f62227c18c8d15087e00e43ec402780021dac49e8bbd232a250c5bf8141146a440c48b836d065230e465e8b5901ae18d42ef8333004e0a7c2e740298ed624f45de8bbb0052012a047c0011f4102260008f33148d021e000815280f3000428d40738c621de43f7406b80864492034c00114ca0f5c17140678d4227740a6405f8bfe1c4c753404b8bc6012a02cd0131ca21e7a027c53d0a7e111c21c84bf009e0e0a024c5fb183a1dac23a893b0fea1a4a022c54b1dd5009617289d51715000e0fc8ec709c63642000c04900060e440008024801f01ac3b0805e8003000403d80028003000400187a1001e06cc63f400f808a0004400800f01361dac49d8003028e06cc1908ef31495013e2f9833a809312dc0014045809e000a01fc30b06f2021a019c391127630543b9847512e5003e8558002801318c434f876b12762cbc4a1890d127a2eec3bc800906ee156c00e81fb13990026318869f0ed624ec597893d00c2245c1d686190795000e01980010316174401984db000202240c58009000614e4200800f02fa0bfc77a815d007e0534003848902e500fe26d8049034a001c1478c1a801f136c29c8401031608d4047800f029a126c31c8afb12be25744b287f70fd21b84141827d0bc600fc30985df024d00fe007814d080219940c5886b060e0e542ef81370a9601cc0d68f4105ca0bbc06c400f9ef2190c00740038066136c0008089031608d4004806902fa01640a6849b0006) (ReplayFast.packedGroup 6 0x250c486809080930124809812d127a250c486893b165e251447b8025009a2eec5ef8b6f14a629645288a13189e229c39980610a2606fc35d836b0825009600180251805012611f8049079205a2026cb6f0ee10126529898314b201ec5284039863a000a01bc5ef006d00263078cd48007000c004867700f200e40be818706ca0d9c385871b1126095c04e815d000a136c592840f1ace14e2004c0090722000c2ea80788013012401c81a5029a136c0be800901790126001803902fa0a2c01c84db02fa000c02480bd04fe34cc2ce810f06c618541b28e63009a095a01cc09b0005001e2f3840900e5000e00383910006175405e4003800e0e4400180390e36140c23a805b0ed624ec60a809f0ee6026202dc003000e050c01cc007028e016c3b5809f0722026405485370c7200e202dc007028e0e44001805b015218e43b580390a5e0cb4056405b813e001a009c40f002501260a680bd000a126c31c8aaf12aa2534490804880a318e449e893b0fee012659786df0b622e5201bc7f700ee1b7a003c00700a2029a003c00700a21754018c5d10159001e02880f9006e014401880030d56190c03380ad0092001c02d807c80cf01448cc85e1011d016e2a589670c2a0322018c05101f2014400180370d56190c01880ad009200dc0288031017608fc02d863d0006190c03340318ed624f40018643006203348cc80030ed624ec60a8b2f127a2dbc04340cd8c7a019e2a589f5035a03fa018c0670bc200c2065c5db024d032631e815f0b9101260248098810f178407389871bba17ec5ee870b0226140c0cc8db680a3000c0a88037806e029c01b80f9006e021c064876b127a250c49d8945121a2cbc60a88f70bc2034c054808900c2174461d85130d4601fc075863915f62e5470883fb0bde0142043c037010e029e13f80bc810f00dc07c8037010e1dac49e893b128a2ef45978c15176223dc06485e101a602ec05480611876144c1e58309103e01fc2ba8afb07f60c4c7da8419016d01fe030809901e2040c03f8f830f4a177c33d80a6819328ec056808f930e032a043c23f0ed624f449d8b2f00ce033c01885e100b500c60568031149500de001803702fa053426d80bd1ee60694004c00500122e5a01bc003006e021c54580a3149228dc1eb8111127a17545b78545155e1ba423786c11e3e15c40f680c91951021e043876b12762cbc086808f132e032c521408f972e28f44c580ca810f3dcc00140538626150c31e8cf705c2191427080d106ad00de043803700a6292201bc0870ed624f45de8b6f00061b0c04780a300620f5c5578a590baa1ba431e82a70a8a047406686b302c200dc28a8621159a06bc08280c6811f021c3b5893b165e24f4001808f021b02a40788b94811f2dbc0188aaf04521ba4189853b08de43643ab84610f520fec08a88a2810f0cb40014067817628e48dc821680a728f44d58ddc803b0f442f2813a8013301c5574003800602f404f8003017a0a340868009000604c426d8053023202f4146817d046a155c2898067082a069471181d90f4a0014557895312aa255c47f8877182e24843f482e70e261ab41e58377114a244c42b881d010e095c0fc865f065210d43a98301060600743728ae30866252c7b640878cee08fc353406789b605f40438539153a023c0334119817a0a340be82350aae0534350811f12be25744b2887716de1fa41ee85e50bce1e4408c82db0ca6218440a832906622d4c18184de823f144c0a680610c6202f4146817d0aae021c0028aaf12a623fc24d8dab15f62b6c56c840315c20f2c32f885703f607cc1424053800602f414684db02fa04c411a8053082a069408f8121021b04344ae4121829a069420a84db017a21a45ee8e230e160fec29c8313000a21f45578257013a254c0db8361182e11d407d8580823f18c408f895f12ba259465a8b6f0fd2411c08c85650796100c38c90311d35047e03081d9023e04bc43e8aaf13b2217c4ab81fb05e61fa421785e504e9014e00180bd051a04344ae8052821b2dbc08640538006014c26d817d026202f400480870a72001443e8257153a023e35b87a90f4a0fec38581bb036e0aac1f887570846023a043c0bd0062100471188971d4209e2029c003017a0a3426d817d02620534029838f000a126c0438aaf13b215dc56d8ad912a625340f98cb5165e313c21e8b94823f1bd437b8061025e179c093411987ba17942f3813a80a705f405e85390dd6014a033c2572146019a000c0010b5d045e000822081bb000406e411580022402086c0010719042e00081fe82130004637410580020672081c00122c903e60008ecc81ef000489e40f5800238ca078c00121ed03ae0008f6a81d300042aa40e7800246f2071c0012355038600091ba81b700048c040d780020ea206ac001028101fe000807e81a700044cf40c18002079205ec00103c502ee0008a46816f000451040ad80022992054c0011511028e0008a9081330004538409780021c22046c001150502260008a3480fb000452b4057972a30bc4ae8fc920d5014e31882ff00620f3c49c890912ba27643bc8c69189e10240f989de809f1bdc12840038002000c029403d8ed23a9c49e85b121f9000e000800300ae0e4404680570c621a7c0a3839100061da449e8943128e2eec5de890d0fd22f7c2ea80391862)) (q (ReplayFast.packedGroup 6 0x40078067011a002402680891f4a24ec59780a316be0fec0b5803b0219015680985d90bb6261c5148a5f00ca298475e866300a901ce7288a7f07b201c63bc81d080db28a43528a5e807700ec001406389ee018a033c5d500cd00ee35a80bf0075019e004800300020dec033869d2026087c01dc03b081e22ea033c00306f60004007830d0ece24f45dd8b6f20a6442a022c767127a2eec5ef893b165e250c4868a2914be29842898ebd0125003e0078002801300240468003027e02b40518001008a122405480f10d3e31dc876893d127625142018b2f182a23dc03f404580060e1435b8ded17aa02fc1a74009800604fc11f8489003a17844c38a6714be011452d8a610ece17ec03d893d1276251487688a7165e23dc210840508060252000c0010012019c8bd807300da019c0008375016d01b6021800100ce0164001800100ce0024319830b22f60d8c1d280190d3e00c2033c00100ce002404f804c80cf00241c88077013e0022022ca610d3e297a018c003120a41443ed40098012000400e80670d5601348bd80450061019e001800106c6002400e804d22f60c2c01880ed12da08e40d5406586e628a202cc375143500661ba8a1c801300040048019009b0dcc04440198002002400c803186e62b9200cc003000245ec2ea800f8a8a3e02004c0030002002405480a301b60dd405b800f01e243b434f81970119003e004800106ea122405b40098baa000c185800106c6002400c80310066019c3ae800e8067336c34f910a80631d9c49d8b2f19b63e1407c4019801200042448375162d003e367804c8013000c00083b50012003c1ba8a1d1446284c50d8a1708020822007c13f00050026000804300120dd450e8a2314261c346b340099c6e000a003c00315162a1434f824a8003000400480190132003c00380330ed50066003800f02860002007c00900fa001c0008003011a0e940448fa5127a24ec60a800f0072000c1c880990a6e2eec1d280d50112006404680f716ce227c32d83070be2175c2718074801f003c3ab81d68003000c00380310012028c06d80591f160264000830b01bd011e245854b0c2a1d2a018c00900b2011c018405980060024051807d000e1dac49d8b2f19fa388c38585ef01e23c2c2a587570155011e00480a301b6001c051801d0116035407890ec807f122c14a8e00803b000c11983790355002604f80030182001c35a8009003a1dac49e893b16de2cbc2c286e90a9e190c01f86ff102e1d3467f849722d21c2c281401d8012030400386b5091632cc5b0876b127a2dbc2a785850c862a8437482b3059d002600386b502a2022c3b5893d127625145b78b2f176223dc02280091c72010c3c8817b15a229648d08a510e6645a42f2801c808b000c0a8830b027e03b41bd859b12d900760ec87130db10026003808b0ed625145d88e3912762cbc49e8b6f02a2288c5098a1b142e002428285e50bce08746ee4007803a001c054839100f202243518045016e03a44a1893b128a243460a88f720ee011c08480b700623dcc04c85370be212846bf86c5022d011e01c808901521a8c4a1890d20ee251447b893d0fee2eec0698391011a016471f85d300da0d2c02386290149011603286c10006019403c801d000e0e44185837b008a01c45fd8099015a3c4c2f880fb1f1d019603c801d000e011402cc003025a24ec60a808d011202a41c88099018a14dc2f881a10bae43e4306805916e6138c057806480f3001c03c808700e71b0c0394087803a01e400380a901ba1dac49e8bbb007202341c8806d1f9a115c79b803080f30074003839100ef000c09f803080e7000c185820d076a121c6398c1106f2374406b81851ce201bc0e182f90e42149c134407180060dec1858c0301da081c789813d0ae211a48934067a1a6000a022c0c30005007604f8007800e01f405180eb16621daa003c5d5003a03e4038806700e20074003854b008a1a743518ae5009b000c10681df18e6065c07a86750eae03cc094404580e200743b4893b165e24ac2f780450ed224f45b78585128a2ec449d8b2f1286243471c804d149630ec2f5834c809b100459c401d800e0134545800314b20f244d183b5146e1a8c08889431276179c486832d14e626c483b801d079611f42fc870f1c190136026807194a64614038404d809a019e3b5893b165e3e1202dcd250145013e52d8dbf1bb901361968006809334dc0014007809a001c5458a5900b62a12003c00714fe1dac8c38b36800f001c4cb8a53230a0f243b58ba51bae24ec4a38067009e2cbc3f48685084d001e34f876912762cbc3188943121a24f45dd8b6f00d62f7c003804880cf100455240498d3e1da449d8b2f0c62250c486893d17762dbc0358bdf00922934616809280b71a7c1e48736809b0234054869f00990126024805b01a602a403e80a3011a02b434f87671276251c59787e9080e102403083cb01b60fa42ca405b8092016c809812d127a2eec5ef8cdb221603e449e8b6f0b0a1bdc49d8b2f1286243400380e280b7012411f876b127a336c885869f2216336c5dd8bdf00f603e2026c07d01461da449d8b2f01d633f2024c04901a602a403e80a3011a18c434f8769127a250c49d89471776243459787e90ef2313c20483cb009a009405b8cad16460b5a026c0a300fa1da449d8b2f0812) (ReplayFast.packedGroup 6 0x1a7c00c400b8006404c2cc854300061a74000807d00ca004c0558bd3002e03042938ed70a3a1d0c0208096800700040148015001a000c005802b815a00042e88026802b003405480a3000602b400480b7196224ec5978c3b1286243449e8001071e03ac31c8c6914022bec3bc8405068a0ddc45b80150a5e25e471a81d301ca026a00ac00d0146002c00480b7196224ec5978001002a0432001c00b02a2000c004800d0055000e000800b0006003405180530ece24ec597810c801b0034005800922f600d60618000801b00f400680090ed225145d88e3912762cbc49e8b6f0bba233402580cb107a00d2006c00d00160004013c6ab0c7a190c03e80950aa201dc11c8cb31302009c34a80791b060ee201ec00d02a2002a01cc63d09961712006c00d007a1da449e8b410296251c3f48943121a002c01c8a8b14e617ac5768047008a00fa023d07708e628dc1e080ce808b002451181010bfa3e3a01cc769127a2d040a58557127630545978b6f009a1da449d8b2f007217ac4a1890d0c722bec3bc8405007f0dac1e5883d1bae17a4158403d801a002c00085d9002b01f431e854b007a0b8432284e102c2031c06180cd012209ac0a7400d801a00540278a66802b0054000800b0006003400489a31516288c51b8a730ed2250c4868aed20ee251c3f48001071e06fc2f282b7007e17f436580d6807f251447b85e70db100560068769128e1fa449d8b2f007e005402f80390bca144c0df85e7056e2bca00ac76912762cbc01f8009128a2ec471c89470fd223dc00a403f801228745cb8a16802b30ec03081bf0a260e22001c0750d86000c37e899501260282006c769128624340058001002a298453389871b7e4464753867d0bde11d4691803d0bba003201ec63d0a9633da00ac32d0015003649d8b2f1286243461d834d00a1002e00080290016028c00680ad001202dc658893b165e00e4046893d177603dc4a387e906ea034c084851300be00542ad40398806394a006c0010052002400580b706ea00e4006867700020e3c0518769127a24ec4438b2f182a182c01e80990a6e18147c58dc7171e0764058403d8116003201cc031001b000400680290012002c015c0b706ea028c075833c801b002c05480f7011a002405b8001071e0e4405180eb06ea1da47538b2b127a250c49d8bbb0fee24345978c4f02161de457d819b0271002e06d804300721d9c482893d12762eec597855302f6002c2ed85d907b201a4533400b8056010c0058039120a1d9c49e817b1776154c49d8b2f0fee03e4885800d18ba18cc5b380b903e22c8c09388b9007a267461685350d5a2e3c68386de807b115c000854b0c7a1ad4023848b007e224c34c80810a4e020a006c17b0086154c07c910b18ba18cc1518b23024e02bc45c800d03960b1a01cc5d5001600c600080118a8a18f40248fe5018a19240b0801080570074005402782be1ad47f78b15046e12140b0400b81b600c40058055001639440218031001200041c7855722f600f43b68dd70fb624f44a1893b0bb617741ec802b17761fdc4868b2f024e060432c88a9009628dc54581f120ee23f4013400b9ca2010c0188009001645ec3b6890507b224f44a1893b128a05ec5dd890d182a2ec45ef80450072299c51b8a8b144602d463f8a730bd241dc2af8b05027602cc1e54039808a002c018800922f61db449e8bbb221600e463d804e808b00c4005800922f61db449d8b2f127a2eec000863d1ca2152c01b8b2301f200e6018800922f61db449e8bbb17be24ec5978943121a2e9c021890507b23944022807101c1002e000863d1ca2010c0188009071e155c2a2917b0eda241449e893b02f62eec5b78b2f17be0f6401b86590cb62c8c0c08255115200e40f8845d0016027421b40379ca2010c53f8a8509de00dc5ca405580aa2332018c001005239440218031047e01ec3b38905127a250c49d8ba717761fdc4868b2f17be01ac0bd85d90bd20f6402e88c1010e01cc32c84590fb60b1c0e580ae810f31fc54287db01a20eb203dc043006208fc004800100fa01940098bd3002e1d9c482893d07822eec5ef806b0bb218f42a581ad0b8a172426680f302c2019c043406b801228545338a5f00f62982018c0db006100e63c8817b0aae01ac01c865b03022d3c057403181b2010c0328e51000201f43b38031127629fc5428b2f21ea2e5206cc0d901b700a400040d98086394406c803d00ca036a01ece5100122a1427780590079036e000807d00610366000807d00ca004c5e981ad1dae005a03dc37500f5035e552816681a30734057403980720a92001c1070005033e6088002819b036400140c98256000a062caad0005030e1f08002817f1b340014085810a000a05dc9bd000502be01c858c81570f8c00140a5a33a000a050d14f0005027601c8808813700e440640959a72000a049c0ef0005024619c8002811f00e40fe40878692000a03fc343000501f6186800280f30f940014077840e000a03ac20d0005019e101800280cb0de40014009800200a4004404d94da01342968d14809b2cbc5368a610a5a2e3c3bb400980120134000405b94521a8c530404d8006067c1c382048013000c0338065015a0234004804d01123e944a288f7127630545978943121a24f405180d5000200ec054805b014230ec03f40658006))) (q (q (ReplayFast.packedGroup 4 0x197a007c001029a136c0988013001e001424d8001034a062c29686310059003e001800109b6004c007815d026210540df85e70002000c00381a5029a18c42f2800509362e5c474895d16de1fdc39980630dbd004e0018001002a0574009825706e204c426d814d0cc63af4350800d071e00040018007029a04c431884db000a126c00b81b50c0205ec02b85e50041005e00084db093600140a681310c62000c00385e70bca095409d885b079617fc02b4013800617540008003001a01f4032801317a6005c0d68ed704fd005600180010912009413f400d800214e4000800309b6001424d8d66800f000411a4003817a000600080070006005401540038002001c001801d01a90006006800700021754013400d801a000c00c85e100d900662ea8031000d00560a88006801b0074003c0070006000400680a90d46030c044400d802a003400185e100b5005601a8006801b001c001869d08de00242ea800b8a8a15c2004c093017e265405d40078012000c00380328013000c046869f0151001e00080290002001c2ea863c800f000c000901300ca02ac03e80430012002c6eb83c100fe024c03784d70ed624f45b7817b014a019c042893b165e032407e80230036007c01c8007006e17bc3108c2d03b21a7c27a873315e50026001800900b2) (ReplayFast.packedGroup 2 0x10c68840058006027c00185d5000e0014360846f0012002a003c001014d00160008003001e00142ec818a800b000400180070026069426d800f0c0a14dc006838f029a04c43188557000a126c5ca8b010bba176c4af895d11fe2dbc3fb8733005e1b8436f805d1082216c0ea84c5115e015c22e86a1011e)) (q (ReplayFast.packedGroup 1 0x1c00285d50021001e00080030a72136c003815d0012095c1b880431089002600e8004800f000c04f800700760012003c001000614e426d811b04f2) (ReplayFast.packedGroup 0 0x1800104fe00140a880070722175400140078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454559 : (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) p2454559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h53 h58 h59 h61 h64 h91 h100 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z872,Z4004,Z872,Z872⟩,(R u32 Z1538 32),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u53 Z1019 53),Z4150,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R Z1769 u36 36),Z2617⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,(R u57 Z1225 57),(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1410 91),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z4030,Z911,Z911⟩,(R u32 Z1593 32),(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3623,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),(R u100 Z1832 100),Z2651⟩,⟨⟨Z548,Z3806,Z548,Z548⟩,Z1272,Z2011,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),(R u100 Z2258 100),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4056,Z952,Z952⟩,Z1661,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u65 Z409 65),Z3670,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1110,(R u53 Z1864 53),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z578,Z3861,Z578,Z578⟩,(R Z1317 u122 122),Z2086,(R u120 Z2903 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3958,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1481,Z2315,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4117,Z981,Z981⟩,(R u100 Z1720 100),(R Z2567 u58 58)⟩,⟨⟨Z451,Z3719,Z451,Z451⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z625,Z3884,Z625,Z625⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2141 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z828 65),Z3980,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1506,(R u48 (R u46 Z2341 46) 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4012,Z882,Z882⟩,Z1550,Z2396⟩,⟨⟨(R u71 Z310 71),Z3598,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,(R u100 Z1778 100),Z2624⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,(R Z1237 u27 27),(R u7 Z1978 7),(R Z2804 u117 117)⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,Z1417,Z2203,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3437,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4037,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1079,(R u100 Z1837 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1291 u58 58),(R u120 (R u100 Z2049 100) 120),(R Z2858 u117 117)⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2265,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3505,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z963,Z4062,Z963,Z963⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨Z421,Z3691,Z421,Z421⟩,(R u7 Z1120 7),Z1880,(R u100 Z2689 100)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,(R Z1321 u122 122),(R u121 Z2100 121),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),(R Z2325 u110 110),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3553,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4123,Z989,Z989⟩,Z1727,Z2583⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2753⟩,⟨⟨(R Z631 u69 69),Z3896,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1388 32),(R (R Z2164 u110 110) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3984,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R u46 Z2346 46),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z4016,Z892,Z892⟩,(R u91 Z1573 91),Z2419⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4167,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1786,Z2639⟩,⟨⟨(R u91 Z512 91),Z3792,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R u53 Z2819 53)⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,(R Z2219 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3445,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4042,Z931,Z931⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),(R u100 Z1846 100),Z2677⟩,⟨⟨Z563,Z3837,Z563,Z563⟩,(R Z1295 u58 58),(R u57 Z2072 57),(R u120 Z2890 120)⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1466,(R u46 Z2278 46),Z3245⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3512,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4083,Z972,Z972⟩,(R u65 Z1684 65),Z2545⟩,⟨⟨Z433,Z3707,Z433,Z433⟩,(R u7 Z1127 7),(R (R Z1902 u69 69) u117 117),(R u100 Z2693 100)⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,(R u91 Z1356 91),(R u121 Z2107 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),Z3968,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u48 (R u46 Z2330 46) 48),Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3560,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4130,Z1001,Z1001⟩,Z1736,(R Z2591 u122 122)⟩,⟨⟨Z468,Z3758,Z468,Z468⟩,(R u32 Z1174 32),(R u70 Z1950 70),(R u53 Z2761 53)⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1392 32),(R (R Z2168 u110 110) u122 122),Z3097⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,(R Z1528 u96 96),(R u48 Z2383 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4023,Z897,Z897⟩,(R u91 Z1579 91),Z2424⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),(R u100 Z1827 100),(R Z2645 u123 123)⟩,⟨⟨Z522,Z3800,Z522,Z522⟩,(R u121 Z1260 121),(R u71 Z2002 71),Z2824⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1436,(R u100 Z2251 100),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3483,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z939 91),Z4049,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1650 1),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R u100 Z1850 100),(R u100 Z2681 100)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,Z1307,(R u57 Z2078 57),(R u120 Z2896 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3948,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1477,(R u46 Z2285 46),Z3257⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3521,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z4089,Z977,Z977⟩,Z1701,(R Z2562 u58 58)⟩,⟨⟨Z442,Z3713,Z442,Z442⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R u53 Z2707 53)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,(R (R u91 Z1370 91) u123 123),(R u46 Z2122 46),(R u121 Z2940 121)⟩,⟨⟨Z814,Z3976,Z814,Z814⟩,(R u32 Z1496 32),(R u46 Z2335 46),Z3323⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1005,Z4137,Z1005,Z1005⟩,Z1758,Z2600⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,(R u120 Z1202 120),(R u7 Z1965 7),(R Z2779 u56 56)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3904,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u91 Z1403 91),Z2188,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z860,Z3998,Z860,Z860⟩,(R Z1533 u96 96),(R u48 Z2387 48),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,Z4009,Z873,Z873⟩,(R u32 Z1543 32),Z2393⟩,⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u53 Z1022 53),Z4151,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1774 100),(R Z2618 u59 59)⟩,⟨⟨(R Z495 u27 27),Z3782,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1411 91),(R Z2196 u59 59),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z919 u27 27),Z4031,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u32 Z1601 32),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3629,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),(R u100 Z1833 100),Z2656⟩,⟨⟨(R Z550 u44 44),Z3809,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1274,(R (R Z2034 u36 36) u56 56),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),Z2259,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z4057,Z954,Z954⟩,(R u65 Z1670 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3682,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1113 7),(R u53 Z1866 53),(R u120 Z2686 120)⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,(R Z1318 u122 122),(R u121 Z2093 121),(R u120 Z2906 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3959,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1482 32),Z2317,Z3291⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3547,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4120,Z982,Z982⟩,(R u100 Z1721 100),Z2570⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,(R u71 Z1152 71),(R u46 (R u6 Z1923 6) 46),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2147,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R u48 (R u46 Z2342 46) 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z4013,Z884,Z884⟩,(R Z1560 u27 27),Z2398⟩,⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,(R u100 Z1780 100),Z2632⟩,⟨⟨(R u91 Z506 91),Z3787,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1246 91) 121),Z1979,Z2806⟩,⟨⟨(R u7 Z688 7),Z3919,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2209,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3439,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z926 91),Z4038,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1611 32) u64 64),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u1 Z377 1),Z3637,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1086 70),(R u100 Z1839 100),(R u120 Z2674 120)⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,(R Z1292 u58 58),Z2064,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u100 Z2269 100),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3508,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z964,Z4079,Z964,Z964⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,(R u7 Z1122 7),Z1883,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,(R u91 Z1349 91),(R u121 Z2102 121),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R Z2326 u110 110),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3555,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4125,Z994,Z994⟩,(R u100 Z1730 100),Z2586⟩,⟨⟨Z460,Z3742,Z460,Z460⟩,Z1158,(R u70 Z1938 70),(R u53 Z2758 53)⟩,⟨⟨(R Z632 u69 69),Z3897,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1389,(R Z2165 u110 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z3987,Z840,Z840⟩,Z1517,(R u46 Z2348 46),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4018,Z894,Z894⟩,Z1575,Z2420⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,Z1057,Z1789,(R Z2641 u123 123)⟩,⟨⟨Z513,Z3793,Z513,Z513⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1997 71),(R u53 Z2820 53)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R Z2220 u123 123),Z3188⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z933 91),Z4045,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1644 1),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1095 70),(R u100 Z1847 100),(R u120 Z2678 120)⟩,⟨⟨Z567,Z3839,Z567,Z567⟩,Z1296,(R u57 Z2074 57),(R u120 Z2891 120)⟩,⟨⟨(R u32 Z742 32),Z3945,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1468,(R u46 Z2280 46),Z3246⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3515,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z4084,Z973,Z973⟩,(R u65 Z1685 65),Z2554⟩,⟨⟨Z434,Z3708,Z434,Z434⟩,(R u7 Z1129 7),(R (R Z1903 u69 69) u117 117),(R u53 Z2701 53)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,(R u91 Z1359 91),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1492 32),(R u48 (R u46 Z2331 46) 48),Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3563,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4131,Z1002,Z1002⟩,Z1744,(R Z2592 u122 122)⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,(R Z1186 u56 56),(R Z1952 u110 110),(R u53 Z2762 53)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3901,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u32 Z1393 32),(R (R Z2169 u110 110) u122 122),Z3098⟩,⟨⟨Z854,Z3995,Z854,Z854⟩,(R Z1529 u96 96),(R u48 Z2384 48),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4025,Z898,Z898⟩,(R Z1584 u96 96),Z2425⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3618,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),(R u100 Z1828 100),(R Z2646 u123 123)⟩,⟨⟨Z527,Z3801,Z527,Z527⟩,(R u121 Z1261 121),(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z706 7),Z3933,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,Z2252,(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z942 91),Z4052,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),(R u100 Z1851 100),Z2682⟩,⟨⟨Z575,Z3858,Z575,Z575⟩,Z1309,(R u57 Z2080 57),(R u120 Z2899 120)⟩,⟨⟨(R u32 Z751 32),Z3951,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1478,Z2289,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4113,Z978,Z978⟩,Z1710,(R Z2563 u58 58)⟩,⟨⟨Z443,Z3715,Z443,Z443⟩,(R u71 Z1144 71),(R u46 (R u6 Z1914 6) 46),(R u53 Z2710 53)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,(R (R u91 Z1371 91) u123 123),(R u46 Z2124 46),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1497 32),(R u46 Z2337 46),Z3324⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1006,Z4138,Z1006,Z1006⟩,Z1760,Z2606⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,(R Z1210 u96 96),(R u7 Z1967 7),(R u120 Z2790 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3905,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u91 Z1404 91),(R (R Z2191 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z863,Z4001,Z863,Z863⟩,Z1534,(R u48 Z2388 48),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z4010,Z875,Z875⟩,(R u32 Z1544 32),Z2394⟩,⟨⟨(R u71 Z308 71),Z3594,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1775 100),(R Z2620 u59 59)⟩,⟨⟨(R Z500 u27 27),Z3783,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2796⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2200,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨(R Z923 u27 27),Z4032,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u32 Z1608 32),(R Z2432 u112 112)⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,(R u6 Z1076 6),(R u100 Z1834 100),Z2662⟩,⟨⟨(R Z551 u44 44),Z3810,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1275,(R u100 Z2038 100),Z2849⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),(R u100 Z2263 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z4060,Z957,Z957⟩,(R u65 Z1673 65),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z412 65),Z3689,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),(R u53 Z1869 53),(R u100 Z2687 100)⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,(R Z1319 u122 122),(R u121 Z2096 121),(R u120 Z2907 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3960,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1483 32),(R Z2323 u110 110),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3548,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4121,Z986,Z986⟩,(R u100 Z1722 100),Z2573⟩,⟨⟨Z454,Z3722,Z454,Z454⟩,(R u71 Z1153 71),(R u6 Z1924 6),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1386 32),Z2152,Z3052⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,(R u48 (R u46 Z2343 46) 48),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3408,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z4014,Z886,Z886⟩,(R u91 Z1571 91),Z2399⟩,⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4165,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1783,Z2633⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R u53 Z2817 53)⟩,⟨⟨(R u7 Z691 7),Z3920,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1427 u96 96),Z2214,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3441,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4039,Z928,Z928⟩,(R (R u32 Z1612 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3639,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),(R u100 Z1840 100),Z2675⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,(R Z1293 u58 58),(R u57 Z2067 57),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R Z2272 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3509,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z967,Z4080,Z967,Z967⟩,(R u65 Z1681 65),(R Z2537 u117 117)⟩,⟨⟨Z425,Z3697,Z425,Z425⟩,(R u7 Z1124 7),Z1889,(R u120 Z2691 120)⟩,⟨⟨(R Z601 u5 5),Z3873,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1353 91),(R u121 Z2104 121),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R Z2327 u110 110),Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3557,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4126,Z999,Z999⟩,(R u100 Z1731 100),(R Z2588 u122 122)⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,Z1163,(R u70 Z1941 70),(R u53 Z2759 53)⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,Z1390,(R (R Z2166 u110 110) u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1525,(R u46 Z2354 46),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z4021,Z895,Z895⟩,Z1576,Z2421⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1060 6),Z1798,(R Z2642 u123 123)⟩,⟨⟨(R u91 Z516 91),Z3794,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1999 71),(R u53 Z2821 53)⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,(R Z2221 u123 123),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3477,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z4046,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3647,Z391,Z391⟩,(R u70 Z1097 70),(R u100 Z1848 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z568,Z3840,Z568,Z568⟩,Z1301,Z2075,(R u120 Z2893 120)⟩,⟨⟨(R u32 Z745 32),Z3946,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1475,(R u46 Z2281 46),Z3247⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3517,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z4087,Z975,Z975⟩,Z1687,Z2557⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,(R u7 Z1130 7),(R (R Z1904 u69 69) u117 117),(R u53 Z2703 53)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,(R u91 Z1360 91),Z2112,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z809 1),Z3974,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2332 46) 48),Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3564,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,Z1746,(R Z2593 u122 122)⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,(R u120 Z1193 120),Z1958,Z2770⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1394 32),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z856,Z3996,Z856,Z856⟩,(R Z1530 u96 96),(R u48 Z2385 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4026,Z902,Z902⟩,(R u32 Z1589 32),Z2427⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),(R u100 Z1829 100),Z2647⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,Z1269,(R u71 Z2004 71),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,Z2253,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4053,Z947,Z947⟩,(R u1 Z1655 1),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z403 65),Z3665,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1103 70),Z1852,(R u100 Z2683 100)⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,Z1312,(R u57 Z2081 57),(R u120 Z2900 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3952,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1479,Z2294,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3531,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z4114,Z979,Z979⟩,(R Z1715 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z446,Z3716,Z446,Z446⟩,(R u71 Z1146 71),(R u6 Z1915 6),(R u53 Z2713 53)⟩,⟨⟨Z619,Z3882,Z619,Z619⟩,(R (R u91 Z1372 91) u123 123),Z2126,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u46 Z2339 46),Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u53 Z1013 53),Z4139,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1763,(R Z2615 u59 59)⟩,⟨⟨Z475,Z3776,Z475,Z475⟩,Z1216,(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z664 70),Z3906,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),(R (R Z2193 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨Z866,Z4002,Z866,Z866⟩,(R u32 Z1536 32),(R u48 Z2389 48),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z880,Z4011,Z880,Z880⟩,Z1549,Z2395⟩,⟨⟨(R u71 Z309 71),Z3596,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,(R u100 Z1777 100),Z2623⟩,⟨⟨(R u91 Z503 91),Z3784,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2797⟩,⟨⟨(R Z682 u110 110),Z3917,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1416,Z2201,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3436,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z924 u27 27),Z4034,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R u32 Z1609 32) u64 64),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R u100 Z1836 100),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1277,(R u120 (R u100 Z2043 100) 120),Z2850⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R u100 Z2264 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4061,Z958,Z958⟩,(R u65 Z1675 65),(R u121 Z2523 121)⟩,⟨⟨Z417,Z3690,Z417,Z417⟩,(R u7 Z1118 7),(R Z1874 u5 5),Z2688⟩,⟨⟨Z590,Z3864,Z590,Z590⟩,(R Z1320 u122 122),(R u121 Z2098 121),(R u120 Z2908 120)⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,(R u32 Z1484 32),(R Z2324 u110 110),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z4122,Z988,Z988⟩,Z1725,Z2577⟩,⟨⟨Z457,Z3724,Z457,Z457⟩,(R u71 Z1155 71),(R u46 (R u6 Z1925 6) 46),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z630 u69 69),Z3895,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1387 32),Z2158,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,(R u48 (R u46 Z2345 46) 48),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z4015,Z889,Z889⟩,(R u91 Z1572 91),Z2401⟩,⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4166,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1784,Z2636⟩,⟨⟨(R u91 Z510 91),Z3791,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R u53 Z2818 53)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R Z2217 u123 123),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3443,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),Z4041,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1613 32) u64 64),Z2488⟩,⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1091 70),(R u100 Z1841 100),(R u100 Z2676 100)⟩,⟨⟨Z561,Z3835,Z561,Z561⟩,(R Z1294 u58 58),(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2276,Z3241⟩⟩,⟨⟨⟨Z188,Z3510,Z188,Z188⟩,⟨Z970,Z4081,Z970,Z970⟩,(R u65 Z1682 65),Z2541⟩,⟨⟨Z431,Z3701,Z431,Z431⟩,(R u7 Z1126 7),(R (R Z1901 u69 69) u117 117),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1354 91),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2328,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3559,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,(R u100 Z1733 100),(R Z2589 u122 122)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u32 Z1168 32),(R u70 Z1944 70),(R u53 Z2760 53)⟩,⟨⟨(R u6 Z635 6),Z3899,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R Z2167 u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,Z1526,Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4022,Z896,Z896⟩,(R u91 Z1578 91),Z2422⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),(R u100 Z1826 100),(R Z2644 u123 123)⟩,⟨⟨(R u91 Z519 91),Z3799,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z2000 71),Z2823⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,(R Z2222 u123 123),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨Z88,Z3479,Z88,Z88⟩,⟨Z937,Z4047,Z937,Z937⟩,(R u1 Z1649 1),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R u100 Z1849 100),(R u120 Z2680 120)⟩,⟨⟨Z569,Z3841,Z569,Z569⟩,Z1306,(R u57 Z2076 57),(R u120 Z2895 120)⟩,⟨⟨(R u48 Z746 48),Z3947,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1476,(R u46 Z2283 46),Z3253⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3519,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z4088,Z976,Z976⟩,Z1693,Z2560⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,(R u71 Z1139 71),Z1905,(R u53 Z2704 53)⟩,⟨⟨Z613,Z3879,Z613,Z613⟩,(R u91 Z1365 91),Z2117,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2333 46) 48),Z3322⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4134,Z1004,Z1004⟩,Z1757,Z2594⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,(R u120 Z1196 120),(R u7 Z1962 7),Z2771⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3903,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1395,Z2181,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z858,Z3997,Z858,Z858⟩,(R Z1531 u96 96),(R u48 Z2386 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4029,Z905,Z905⟩,(R u32 Z1590 32),(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),(R u100 Z1830 100),Z2649⟩,⟨⟨Z533,Z3805,Z533,Z533⟩,Z1271,Z2005,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),(R u100 Z2257 100),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4054,Z951,Z951⟩,(R u1 Z1656 1),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u65 Z405 65),Z3668,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,(R u53 Z1860 53),(R u120 Z2684 120)⟩,⟨⟨Z577,Z3860,Z577,Z577⟩,Z1316,(R u57 Z2083 57),(R u120 Z2902 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3957,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1480,(R Z2302 u61 61),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z4116,Z980,Z980⟩,(R Z1716 u36 36),(R Z2566 u58 58)⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,(R u71 Z1148 71),(R u46 (R u6 Z1920 6) 46),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,(R (R u91 Z1373 91) u123 123),(R u46 Z2135 46),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z826 65),Z3979,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R u48 (R u46 Z2340 46) 48),Z3328⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u53 Z1017 53),Z4147,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R Z1768 u36 36),(R Z2616 u59 59)⟩,⟨⟨Z478,Z3778,Z478,Z478⟩,(R u57 Z1223 57),(R u7 Z1971 7),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1409 91),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z868,Z4003,Z868,Z868⟩,(R u32 Z1537 32),(R u48 Z2390 48),Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454559 ok2454559)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2311890 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 3020251173) (lf 129207314768067) (lf 1925347)) (node (node (lf 1677910035) (lf 139649252048936) (lf 1677910035) (lf 1677910035)) (lf 3422855189) (lf 1080987069898670284) (lf 61030211084363)) (node (node (lf 6241624093) (lf 139654889193596) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 5973385241) (lf 13503584176538449985582)) (node (lf 6778363941) (lf 117111747322053) (lf 123709890928797) (lf 69826371108926))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 13758980293) (lf 128108474425541)) (node (node (lf 18143619768341) (lf 125356808634426) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651925158) (lf 14698569923) (lf 62129722712165)) (node (lf 6375612447) (lf 105015911309471) (lf 423388948615217178) (lf 1153054011597390000)) (node (lf 11745435815) (lf 13893165251) (lf 6376087631) (lf 141304291885280))) (node (node (node (lf 1812111379) (lf 3244397) (lf 1812111379) (lf 1812111379)) (lf 855780697969082534) (lf 7449731147) (lf 15637995687)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416630936) (lf 134705007206597) (lf 110016382146554406048989228)) (node (lf 1318945) (lf 6644342851) (lf 53332555817045) (lf 1108019663920054450)) (node (lf 128104984289445) (lf 119311039013063) (lf 1144037465621479582) (lf 3195149))) (node (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 450611) (lf 53331750395977) (lf 7584161833)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276699) (lf 51682550005782) (lf 139104127590605)) (node (lf 6644097059) (lf 46734143692867) (lf 105180088500219139439820828) (lf 141304224719037)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 9445746397716005191888) (lf 3162391)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 1053962173398212802) (lf 15772442787)) (node (node (lf 3691175955) (lf 119858981978166) (lf 3691175955) (lf 3691175955)) (lf 30789681315860) (lf 696403) (lf 495455339820105802)) (node (lf 14832345243) (lf 138551150198940) (lf 123709622493385) (lf 508967238281003088)) (node (lf 125905692598437) (lf 954875284611965122) (lf 139103053717661) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 15906513101) (lf 130307766132901)) (node (node (lf 3246879172297385738248) (lf 139650460008506) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 9076653868811560468630) (lf 51132995624981) (lf 59930565189709)) (node (lf 4228112407) (lf 140200551833775) (lf 122610379350219) (lf 679987)) (node (lf 12282290339) (lf 48933166964805) (lf 69825364451359) (lf 3187075))) (node (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879528) (lf 4058707078566841499718) (lf 127558517047462)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 9003002018649834406084) (lf 132507057873101)) (node (lf 1297089471455674396) (lf 6644392003) (lf 51133398294605) (lf 138554908639444)) (node (lf 128104984289417) (lf 128106595147913) (lf 53332690051153) (lf 3326221))) (node (node (node (lf 1946361877) (lf 139648178307096) (lf 1946361877) (lf 1946361877)) (lf 3959873587) (lf 12396644407632502292552) (lf 15638241481)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 729173) (lf 8855504637150434525356)) (node (lf 11476967587) (lf 46734412161093) (lf 105181121531399715324264476) (lf 139104664527037)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 9445746396616225063072) (lf 3162395)))) (node (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 5436448837) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680279) (lf 745555) (lf 495454789460115498)) (node (lf 12684861589) (lf 34638576148511) (lf 123159866671304) (lf 141303419347177)) (node (lf 125355869667493) (lf 1026937276964864197) (lf 6510338139) (lf 140754602934462))) (node (node (node (lf 647215) (lf 3178845) (lf 647215) (lf 647215)) (lf 7449468967) (lf 8707854109071898132676) (lf 9003074085041039229124)) (node (node (lf 88520954929289) (lf 1835104) (lf 88520954929289) (lf 88520954929289)) (lf 466999) (lf 414379549934632980) (lf 68727060930661)) (node (lf 14966595743) (lf 1144019321196298398) (lf 122610245066907) (lf 2007251)) (node (lf 3837174995301750325284) (lf 3837319128084159971396) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 13893198023) (lf 1908841)) (node (node (lf 10404224882845128286226) (lf 128657088397396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270248416591036442) (lf 9003002017000365523092) (lf 130307900350637)) (node (lf 88521290514584) (lf 14161584323) (lf 68725718605853) (lf 2072701)) (node (lf 8560118005452542083208) (lf 119310502109321) (lf 123710025212113) (lf 3260687))) (node (node (node (lf 10182981046451145187346) (lf 109962437656616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550856883) (lf 132505178595529) (lf 15638012073)) (node (node (lf 2214830107) (lf 131956697071716) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 6510288921) (lf 69826572574827)) (node (lf 15235080355) (lf 11953940561512800755778) (lf 123709890977949) (lf 1153060608667254972)) (node (lf 129204361715875) (lf 120410416455883) (lf 6778806307) (lf 3178785)))) (node (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 7315497029) (lf 468429893160960036)) (node (node (lf 100065759912082) (lf 109963645616186) (lf 100065759912082) (lf 100065759912082)) (lf 279253966913847318) (lf 6107586579) (lf 129758144315562)) (node (lf 1302559) (lf 69823216672815) (lf 52233044189211) (lf 141303419314353)) (node (lf 1324087980348203042) (lf 1468216364308684866) (lf 8523620447) (lf 141304358904033))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 6376005711) (lf 9003074083391570215076)) (node (node (lf 88520954912905) (lf 2064508) (lf 88520954912905) (lf 88520954912905)) (lf 466969) (lf 121510599237829) (lf 68727060930605)) (node (lf 12819095703) (lf 1597507) (lf 999920078253801626) (lf 2023603)) (node (lf 92919941079177) (lf 114912455614661) (lf 140202699612367) (lf 3178761))) (node (node (node (lf 14161207443) (lf 1245208) (lf 14161207443) (lf 14161207443)) (lf 131953275027628) (lf 1712209) (lf 7047258185)) (node (node (lf 102814874558611) (lf 123159932829786) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 51682952757318) (lf 132507057823949)) (node (lf 2617548835) (lf 14161633475) (lf 68725987057741) (lf 8389361724)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 141302345490593) (lf 3195157))) (node (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 132506252353741) (lf 132506789159081)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 6510288981) (lf 69826572574767)) (node (lf 2751766563) (lf 125907571876035) (lf 139103053766861) (lf 69826438225983)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 1876195) (lf 3309861))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 7315234859) (lf 981897982156300482) (lf 1859779)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 4093943829) (lf 1080987069898670280) (lf 61030211084331)) (node (lf 10805813403) (lf 139100906021021) (lf 6510288969) (lf 1974385)) (node (lf 10773348923201055662114) (lf 125907840344261) (lf 139103322218701) (lf 141304358953183))) (node (node (node (lf 147339658756124) (lf 3342663) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 14832738507) (lf 130307497681093)) (node (node (lf 13745439023113) (lf 128655343566906) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651925142) (lf 14698569875) (lf 68727060930667)) (node (lf 2080595991) (lf 140200551866551) (lf 414381199000682522) (lf 1153054011328954544)) (node (lf 12282306727) (lf 113263121064130) (lf 8523604059) (lf 141304291786976))) (node (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 6375989319) (lf 15235342503)) (node (node (lf 7969822186296669536392) (lf 128656283091016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416516248) (lf 121510330671253) (lf 110016824881924623630434348)) (node (lf 53328528793625) (lf 5033746499) (lf 53332555817037) (lf 16980549861)) (node (lf 128105521160357) (lf 128107132035271) (lf 1144037465621381278) (lf 3244301))) (node (node (node (lf 1677893651) (lf 128653061865496) (lf 1677893651) (lf 1677893651)) (lf 483379) (lf 62127843418185) (lf 62129453998121)) (node (node (lf 120409073901723) (lf 139652607492186) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 1777753) (lf 139104127590573)) (node (lf 6644129827) (lf 46734412128323) (lf 105181121531399715726983196) (lf 141304224653533)) (node (lf 96218878664867) (lf 50033081278531) (lf 8302034753247350751392) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 1679437) (lf 1876069)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (lf 32988704571412) (lf 6107603027) (lf 495455339820105770)) (node (lf 10805813397) (lf 138551150084252) (lf 123709622493337) (lf 508967238281003056)) (node (lf 94569275629730) (lf 1026932878649893058) (lf 8265136760400524181660) (lf 140754603131102))) (node (node (node (lf 13691617436) (lf 3178833) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 14832738501) (lf 134705812644037)) (node (node (lf 3246879176145877778440) (lf 1638472) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1515577) (lf 46734814781461) (lf 59930565189677)) (node (lf 6375858207) (lf 140200551833759) (lf 122610379350171) (lf 6577340466)) (node (lf 12282355879) (lf 40136939708425) (lf 8523604047) (lf 3195139))) (node (node (node (lf 3422773267) (lf 3342703) (lf 3422773267) (lf 3422773267)) (lf 1369155862660497452) (lf 14027448523) (lf 1108013066850189478)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 8117540287063797563540) (lf 132507057873069)) (node (lf 123705863954589) (lf 3615931174303144902723) (lf 68725718605909) (lf 2089207)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 436900847076180048) (lf 3162383))) (node (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 12396716465226540220488) (lf 15638241449)) (node (node (lf 981886983818403986) (lf 138553498501216) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 5973385241) (lf 9298240007368015970476)) (node (lf 12013838499) (lf 55531042054213) (lf 123709890978005) (lf 1153060609204256988)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 1859683) (lf 3195163)))) (node (node (node (node (lf 145138219417609) (lf 3350935) (lf 145138219417609) (lf 145138219417609)) (lf 15906218155) (lf 6241787981) (lf 55531981545509)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 279253966913945638) (lf 680003) (lf 130307900137643)) (node (lf 14832345237) (lf 69823216705591) (lf 123159866572952) (lf 141303419347153)) (node (lf 1368103) (lf 1630279) (lf 53332690034767) (lf 140204243140798))) (node (node (node (lf 148439304618014) (lf 3195229) (lf 148439304618014) (lf 148439304618014)) (lf 7449600047) (lf 1695823) (lf 9003074085041039229092)) (node (node (lf 101715631349911) (lf 1867876) (lf 101715631349911) (lf 101715631349911)) (lf 3825655833) (lf 396363501956268052) (lf 62129722662989)) (node (lf 10671579287) (lf 1144019321196232862) (lf 122610245001371) (lf 2007219)) (node (lf 3837174991453258285064) (lf 3837319124235667931144) (lf 123710025195679) (lf 3293443))) (node (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 14966972619) (lf 7584161893)) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279255615845777434) (lf 9003002018649834291348) (lf 139104127639757)) (node (lf 123156108132508) (lf 15235326147) (lf 53332555767885) (lf 68726792364093)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 141302345490653) (lf 3293455))) (node (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 12282388643) (lf 132506252353743) (lf 132506789388489)) (node (node (lf 1946378261) (lf 138553766936676) (lf 1946378261) (lf 1946378261)) (lf 4094124077) (lf 729161) (lf 62129856929871)) (node (lf 12013887651) (lf 11953940565910847266882) (lf 121510733455565) (lf 1139544861982818492)) (node (lf 129205167055019) (lf 129206509478091) (lf 7181459523) (lf 3211553)))) (node (node (node (node (lf 11275534473) (lf 3342661) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 7315628109) (lf 486444291670442020)) (node (node (lf 100066162573463) (lf 116560715481146) (lf 100066162573463) (lf 100066162573463)) (lf 105015777091751) (lf 14698586323) (lf 1062978719843958954)) (node (lf 2214846491) (lf 69823216672799) (lf 51133398278171) (lf 1153054011597586640)) (node (lf 100616656707747) (lf 113812943986883) (lf 6510338079) (lf 141304224686305))) (node (node (node (lf 13825851550) (lf 3195235) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 7449747535) (lf 9003074085041038983332)) (node (node (lf 119309428072601) (lf 2080894) (lf 119309428072601) (lf 119309428072601)) (lf 3825541145) (lf 134704738771141) (lf 68726792429645)) (node (lf 14966579351) (lf 4765294659) (lf 990912328639266970) (lf 1859795)) (node (lf 128104447402149) (lf 119310502125765) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (lf 131953275027624) (lf 62127843434573) (lf 7047258153)) (node (node (lf 120407060603027) (lf 125358956118106) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 51682952757270) (lf 132507057823917)) (node (lf 2885984291) (lf 15235375299) (lf 68725987057693) (lf 68726725247036)) (node (lf 58827831894059) (lf 8560262142083443769480) (lf 141302345474257) (lf 3227925))) (node (node (node (lf 85772108734610) (lf 128654135607336) (lf 85772108734610) (lf 85772108734610)) (lf 837769598262853778) (lf 132506252353737) (lf 1080992018976014504)) (node (node (lf 6241394717) (lf 139653681234026) (lf 6241394717) (lf 6241394717)) (lf 68723570860061) (lf 53332287332377) (lf 69826438324303)) (node (lf 6778298403) (lf 117111747289283) (lf 139103053766813) (lf 8523726942)) (node (lf 1053944578930204834) (lf 120410416439491) (lf 15772459235) (lf 3211559))))) (node (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (lf 4094042157) (lf 1053955576194228418) (lf 1859747)) (node (node (lf 2080579607) (lf 1490998) (lf 2080579607) (lf 2080579607)) (lf 32989107339300) (lf 1080987069898653896) (lf 59930565173291)) (node (lf 10537361557) (lf 103916332482716) (lf 6510288921) (lf 62129856946281)) (node (lf 125905424130211) (lf 125908377215173) (lf 139103322218653) (lf 141304358953151))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 15906480331) (lf 134706081112293)) (node (node (lf 18143619751945) (lf 131953878499386) (lf 18143619751945) (lf 18143619751945)) (lf 9076626847213796245654) (lf 981901281160872082) (lf 62129722712141)) (node (lf 4228112411) (lf 140200551866543) (lf 423388398255423514) (lf 811091)) (node (lf 100617059360931) (lf 1646665) (lf 6376087583) (lf 141304157569248))) (node (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 7449731143) (lf 135255501324486)) (node (node (lf 7969822190145161576584) (lf 131954818023496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 134705007206549) (lf 132507057873125)) (node (lf 53328528777241) (lf 5570617411) (lf 68725987057755) (lf 16980549845)) (node (lf 101716705222793) (lf 114912455614601) (lf 1144036915530023070) (lf 3260685))) (node (node (node (lf 46730922074131) (lf 131951596797976) (lf 46730922074131) (lf 46730922074131)) (lf 417827) (lf 62128917192781) (lf 7047028777)) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 6510288981) (lf 9298240007368016167116)) (node (lf 3615787041520735256611) (lf 55530505150531) (lf 105181121531399715726917660) (lf 141304224653501)) (node (lf 102816082665643) (lf 58829979639883) (lf 9445746397716005191840) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 5167996997) (lf 57731139264549)) (node (node (lf 10256632915856673923090) (lf 125356540198966) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 32989107224596) (lf 5704933443) (lf 495455339819909162)) (node (lf 12684894365) (lf 1564735) (lf 119311307448473) (lf 508967238012370992)) (node (lf 125355601207458) (lf 1026937276696404162) (lf 9298167940976408625308) (lf 140754603131070))) (node (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (lf 7449468971) (lf 15906480325) (lf 128108474179749)) (node (node (lf 3246879176145877762056) (lf 1736788) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3825655849) (lf 51132995510293) (lf 68726792478797)) (node (lf 10805829787) (lf 860289795624386718) (lf 121510733373595) (lf 2023669)) (node (lf 819750800968704162) (lf 48933703852103) (lf 8523603999) (lf 3219847))) (node (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (lf 1369155862660481064) (lf 14027448519) (lf 135255501095078)) (node (node (lf 50031738740763) (lf 123159530176596) (lf 50031738740763) (lf 50031738740763)) (lf 279256166205636650) (lf 9003002018649834406036) (lf 139104127639781)) (node (lf 123705863954585) (lf 13356277955) (lf 51133398294557) (lf 17114783927)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 436900847076180000) (lf 3211535))) (node (node (node (lf 5704458261) (lf 102265856147496) (lf 5704458261) (lf 5704458261)) (lf 3959840803) (lf 123709085573325) (lf 16175145161)) (node (node (lf 981886983952621714) (lf 139653010145376) (lf 981886983952621714) (lf 981886983952621714)) (lf 846779546229620890) (lf 6510288969) (lf 9298226494919463764140)) (node (lf 11476983971) (lf 55531042086981) (lf 123709890977997) (lf 1153060609204256956)) (node (lf 129205167038635) (lf 12175328519692063703115) (lf 7181475939) (lf 3244315)))) (node (node (node (node (lf 145140366901257) (lf 3178821) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 7315529805) (lf 486445941139456068)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 279253966913945622) (lf 679955) (lf 129758144512202)) (node (lf 14832607389) (lf 69823216705583) (lf 1794139) (lf 141303419347121)) (node (lf 30239321546787) (lf 4899528771) (lf 69825498701915) (lf 141304359002353))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 5436465227) (lf 8707908163813707907236)) (node (node (lf 119307817394327) (lf 1917034) (lf 119307817394327) (lf 119307817394327)) (lf 3825541145) (lf 414377900465750036) (lf 62129722662957)) (node (lf 12819095707) (lf 1144019320927797406) (lf 999920078253867210) (lf 2023651)) (node (lf 3837174995301750325256) (lf 3837319128084159971336) (lf 140202833862863) (lf 3326211))) (node (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 14966972615) (lf 62129454227529)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559987) (lf 5570617367) (lf 139104127639725)) (node (lf 123156108132504) (lf 13624729795) (lf 68725987057749) (lf 8389492828)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 141302345490649) (lf 3326223))) (node (node (node (lf 117108257235091) (lf 119858042454056) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 123709085556937) (lf 132506789388457)) (node (node (lf 6241361947) (lf 139653278580836) (lf 6241361947) (lf 6241361947)) (lf 4094124061) (lf 729113) (lf 62129856929839)) (node (lf 8338730055520019054755) (lf 112713432342723) (lf 139103053766869) (lf 9445872510601273245884)) (node (lf 129205167022243) (lf 120410282221763) (lf 7181459491) (lf 3277089)))) (node (node (node (node (lf 13423018121) (lf 3162439) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 3984911095072614334532) (lf 486445941139210276)) (node (node (lf 100066162565266) (lf 119859250413626) (lf 100066162565266) (lf 100066162565266)) (lf 105015642841255) (lf 14295916739) (lf 129207784521898)) (node (lf 2214846487) (lf 11732412989545260630046) (lf 423388948615282762) (lf 1153054011597586608)) (node (lf 11342766243) (lf 13490512067) (lf 69825498701903) (lf 1157564759124345056))) (node (node (node (lf 1204243) (lf 3228003) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 5302214727) (lf 15638225063)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 119311307415701) (lf 68726792429613)) (node (lf 14966841503) (lf 5033730115) (lf 999919527894007962) (lf 1859763)) (node (lf 97318121824393) (lf 128106595147973) (lf 1144037465621479630) (lf 3227913))) (node (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (lf 131953275011240) (lf 62127843434569) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 48384015122454) (lf 139104396091597)) (node (lf 6644080675) (lf 8338874188302428700867) (lf 68725718556749) (lf 141304224719085)) (node (lf 58827831861283) (lf 8560262142083443753096) (lf 141302345441489) (lf 3277077))) (node (node (node (lf 116558702747794) (lf 131952670539816) (lf 116558702747794) (lf 116558702747794)) (lf 4094058533) (lf 1008921229322191048) (lf 1925227)) (node (node (lf 4093878293) (lf 138554572243056) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 5973385289) (lf 69826438324271)) (node (lf 3020234789) (lf 125907840311491) (lf 123709890928845) (lf 8523726910)) (node (lf 1053944579064422562) (lf 129206509461699) (lf 15369789635) (lf 3227943))))) (node (node (node (node (node (lf 141841429446674) (lf 3309867) (lf 141841429446674) (lf 141841429446674)) (lf 4094009381) (lf 1053962173398221003) (lf 15772442819)) (node (node (lf 3691192343) (lf 116560447045686) (lf 3691192343) (lf 3691192343)) (lf 32989107339284) (lf 1728595) (lf 61030076801099)) (node (lf 12684861595) (lf 138551150198956) (lf 5973286937) (lf 62129856946257)) (node (lf 125905692565667) (lf 125908377247941) (lf 139103053717709) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 14027432133) (lf 130307766132933)) (node (node (lf 3246879176145877778452) (lf 138550948364346) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 9076653869361651826838) (lf 1744981) (lf 68726792478821)) (node (lf 6375596059) (lf 140200551866527) (lf 122610379350227) (lf 811059)) (node (lf 11745419427) (lf 44535120453701) (lf 69825364451407) (lf 3162371))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 7449862223) (lf 135255501324454)) (node (node (lf 7969822190145161560200) (lf 138551887888456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399019) (lf 134704470204565) (lf 139104396091627)) (node (lf 1297054836638056472) (lf 6644359235) (lf 53332555816989) (lf 16443547861)) (node (lf 128105521225897) (lf 128107668906183) (lf 1843297) (lf 3293453))) (node (node (node (lf 5704425491) (lf 138548666662936) (lf 5704425491) (lf 5704425491)) (lf 417811) (lf 62128917192777) (lf 16175145189)) (node (node (lf 837756402579759250) (lf 128657893703776) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 5973385289) (lf 9298240007368016167084)) (node (lf 11208532131) (lf 55531042021443) (lf 105181121517887267174711324) (lf 141304224522429)) (node (lf 129204361732267) (lf 58829979607107) (lf 9445746397716005126304) (lf 3326231)))) (node (node (node (node (lf 13020446866) (lf 3162431) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 6241755211) (lf 59930162520133)) (node (node (lf 87421443301523) (lf 128655075131446) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 5704933395) (lf 486447590205374506)) (node (lf 14832378013) (lf 34638576148527) (lf 123709622395033) (lf 508966138500743216)) (node (lf 125355869642914) (lf 1026937276964839618) (lf 1826911) (lf 1153061708849987774))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 4228243495) (lf 15906611405) (lf 130307497435301)) (node (node (lf 101715094462613) (lf 1785946) (lf 101715094462613) (lf 101715094462613)) (lf 3825655833) (lf 414379549934633028) (lf 68726792478765)) (node (lf 12819112095) (lf 1144019321196298414) (lf 122610245066955) (lf 2007267)) (node (lf 1384489) (lf 44535120453641) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 14966989007) (lf 135255098441894)) (node (node (lf 50031738707987) (lf 125358553464916) (lf 50031738707987) (lf 50031738707987)) (lf 279256166205636634) (lf 9002984002601856041108) (lf 130307900350669)) (node (lf 123705863938201) (lf 13624713411) (lf 68725718605901) (lf 2023607)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 436900846807679008) (lf 3244303))) (node (node (node (lf 5704491029) (lf 1376296) (lf 5704491029) (lf 5704491029)) (lf 3959840787) (lf 123709085573321) (lf 16175145129)) (node (node (lf 1286173) (lf 128658162139236) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 794713) (lf 9298240007367613317292)) (node (lf 12013854883) (lf 11953868503918762827842) (lf 139103322218715) (lf 1153060609204125884)) (node (lf 102816082649251) (lf 113813212455107) (lf 6778806339) (lf 3277083)))) (node (node (node (node (lf 145140367032329) (lf 3195205) (lf 145140367032329) (lf 145140367032329)) (lf 12685025453) (lf 6241755205) (lf 486445941139456036)) (node (node (lf 86871620378770) (lf 1523770) (lf 86871620378770) (lf 86871620378770)) (lf 252231819058266134) (lf 6107586627) (lf 129758144512170)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 52233044189259) (lf 141303419314385)) (node (lf 30239724216359) (lf 5302198343) (lf 6510338127) (lf 141304359002337))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 5436465223) (lf 9003056068993060733092)) (node (node (lf 119309428007063) (lf 1966192) (lf 119309428007063) (lf 119309428007063)) (lf 466985) (lf 121510330785941) (lf 68727060930637)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 999920078253867162) (lf 2023635)) (node (lf 3837174995301750308872) (lf 3837319128084159954952) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 12013723795) (lf 102264782405656) (lf 12013723795) (lf 12013723795)) (lf 97318457409704) (lf 999913480378728646) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 6375923735) (lf 139104396091621)) (node (lf 1335331) (lf 15235342531) (lf 53332555767837) (lf 8389492796)) (node (lf 1400875) (lf 7969930299079227113608) (lf 141302345490641) (lf 3178773))) (node (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 132505178579145) (lf 128108474212521)) (node (node (lf 2214830101) (lf 131957099724906) (lf 2214830101) (lf 2214830101)) (lf 8389107771) (lf 53332287332425) (lf 69826572574799)) (node (lf 1351717) (lf 117111478853827) (lf 121510733455517) (lf 2089087)) (node (lf 837765199746654370) (lf 129206375243971) (lf 13060772240729089523746) (lf 3227941)))) (node (node (node (node (lf 13423149193) (lf 3211591) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 14027432139) (lf 130307766132963)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 7010591510958326464662) (lf 14295916691) (lf 1941613)) (node (lf 4228128799) (lf 105015911309487) (lf 423388948615282714) (lf 1085497268139327664)) (node (lf 100617059377319) (lf 13893181639) (lf 69825498701855) (lf 141304291885296))) (node (node (node (lf 1543675923) (lf 3309923) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 6375989323) (lf 16577798311)) (node (node (lf 7969714099905612644488) (lf 123158724870216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416630952) (lf 134704738771093) (lf 110016824881924623630630956)) (node (lf 8191210140627843104918) (lf 5570601027) (lf 1810525) (lf 1728691)) (node (lf 128104447402121) (lf 110514274869385) (lf 1008928926708908190) (lf 3178765))) (node (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 62128917192783) (lf 7584161865)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 51682952658966) (lf 139104396091565)) (node (lf 3422871587) (lf 1613893) (lf 68725718556701) (lf 141304224719069)) (node (lf 10994520702001000833058) (lf 1663051) (lf 141302345441441) (lf 3326229))) (node (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 4094058517) (lf 1080978823360118984) (lf 61030211084387)) (node (node (lf 6241361941) (lf 139654083887216) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 48933972287513) (lf 13503521126143666798638)) (node (lf 6778331173) (lf 125908377182403) (lf 139103322218709) (lf 8523595838)) (node (lf 1417261) (lf 129207314800843) (lf 15369789603) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2311890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25aa56cc3190ef92b5e2cc8a1495ab00640634ad38b461dea560c27905d11f363a5878c8f832b1437d80330f9a21443e08ac10d5e1ab40114ad18e7a1ce43234acf83ca0902566c13705d12b2e36486cb00552b2607f87588f971f2c0194ac7842607e2562c55b15870bfc3ac4ac18eae1d5417f82fd0ab2008a55fc23304620a4a55ec31b0b3e1dfa55dc2ff0eb22ae607f82868f8f008c41c87c6956f168c55ac49109b12ace4688ab18d461d5a557c261010e0abc14b47ab8f56001a1a2c3450e5524ae12480231256202a40cc84d10310896113822505252ab61788061050d205e4288816955705a40c74aa980a2041403e4aa788761c3a552c16f02da0b9a31dc6010c8d18d631a872f0c752a8e0fa82e695430d7c30c4a9f8a8a28c254ec5450ea92a6e24888ca95331b2434a4a97870618c24d0c2ef05ce041c49946e78db62682372c6e500521b9a40ec84f10392a5630b861d0bde0dba549c1a30541246e48d8884952306a41544a8f804e009437443318a6a087c197c107129e00aa153c331006a0cba14fc2a70e720a7a4cec74f13392a3604384de9517156c3ac80f90b992a2618d85ad0efd192e302874f0c952a1e1d1844d0e3d2a162c4858700552a0e2c1858500552a062cb85cf14ff10dc26c4a7d804e00a41824a7b827a0cca53cc4e5142d29de12f874094eb06143194a73864a1e3250cc4f709162862538c26304c2220a52dc00b001a296a3e5c84f0f9529be1a7840494db044436f4a6b8f4a1e2a534c033011a1f4442387e494cf098c1424a6584c2250226bc4d70769298e13082b10529298602d80e694bf05fc1444a5d8f2a28fa52dc27b0e8129660ce864694af141c52ac0110765294e3a7864494a312442c884ef09b1293e23383b0949b16445174a4b8b2a1dea252c009001a1292524c263050d291e2f68616948b19ac31847cf8f9e00ca521c6670c6129062fa872a947f1d2c3c54a3d8dae281a51dc49109b528e6189877e946f12442c884da9413002c0728a08946b14fc3aa4a33872601fc26f475b8d3e1d6a518c6b10ea9255e3048956945f119c28185ca945b09841424a2b861a1e32514c17f0c31259e4b38032944f01b414449df8a02277a512c6010d29288e130872a944313a450fc48909b527be2f689ee943b13ac4f04a1b810e136a50cc36b095d285e24484ae942b1bc43bd4a138aea14d2508c5ed0d42185a507c2f10ee528360a185ce8f7f008c1f488250f7d282e0d4864e8c9706a43254a09880a14f2503c7950ed9281624484b094071e543b54a01880a14ea4ffc4670e1127f6233870e93f7124c3d349f98d4e1d5a4fbc48d091e24a24fac5ed0d520db430a493b8bda1a8432986148f5721443d547ad8f5a0d9c49d492f925e00ca4f9c08704c20a5a034c069050d25ee036897a93e316643bd49ef8d421ea24f6c6710c8927ae3df802293d3098c4f3c4890e55279617b875893b315543aa47a98cb227623d3c7a90f4d278e353875493c312244efc06d09612776036828693b71a8c3aa49d986d618524ebc0330dfe1f4c41c8848904b213c4124309869e10841c743078612009418349d5893614da4e9c7450ede1db42c486de93a3068c0e949cf834e191a4e6c94f0805272e2158388939310ac1c749c5938a2724438865711812726331865510f127164e288f0938f17e431b40ad802202b24e2c8c50cba21f249bc57b126d270e33686469383064c0d949bf8c0a191a4dec2530e4526ee1cf864493730e4c32749b78626261a4dac21b005526ce0c986469363180432249af80660c743e88847102126b62fd8740932b10e44ca47d58bf2191a3dbc0330f6e1f524d5c2f7059d26a623385ce934f12442c8851e934b1ca425949a381ca0bba4d0c6d90055267e1c286308dbf1b7436f499d8346191a4cdc27106460ba24ccc23f0075265e2ce85cf132b10ec3bd46df8dbe00aa4c9c3810991264613482928fd3213c3f4498f8b1e1dfa4c6c13d0669262e3bf84470ef9262601980d30f9a1fae42887ea930f16643bf4985861a1dfa4c1c4d9088a1dea4c0c6f70ef525fe2d1877e92fb0e1c015497b891212ca4bcc6e3005525de130828892eb16543bf4971893625c24b9c4010a7925c62b5853692df1e6c36b876c92db15143ac47fd909a1ff24b5c6cd0ed925a61c984d892cf1f3c410c84d104125963cd876a92c7098c17b8284855b0984156828892c30dac30c495f89161caa4a7c423129d2576412884f1029256e31b8633085a1b6c01549598c6e18cc216838892af07d434e49558bda1a84345495383de0bba4a8c4250a75253e212876a929b0794175494b8bfe1d024a4c7950f15251e3508614928b0184144494381ca14da488c911096525060438294927f1d2c3008740927b1cd434a493b8f56001a49cc0670961249e0038181124d24de2bc802a926b0c0c49149338d2e1a7410f8931884a00aa497c7cd125b008c495c7ad0f811e9e3d380069253001c493c0230f4e213c3df49258ca6185a491c6d50da600aa490c3ff0b7214d248fc7450ee5247639e87391219246e189877c923311542e1439b8736245e1fd835c922b001c01987ab10a21f32489c7cd0065244603f806100bd243e1a9834f0d2924360d1864a921713bc27988be92130ac4442490789de2392482c4e909de2332481c1050055) (q (ReplayFast.packedGroup 6 0x17ec3688638974300441db4b9f942a23f43738b9d8bf22e6e333863297332e5445646a98bda1bf43544b9590de0b145ca4b9782fe299a5cac7450aea1dbc3b5821f0d3e126c1828331020e044429d84d108a60d7c53786cd0d8e22cc59c8b9382fe18725c8c5cd0b9e104c01188370acd2626116898886631dbc3b583310a6d2e3e491876c971b114c5374b8b8b52169c5ad85f50f562e2c4894b6b891612bc28f851d0efe1dec066840d08822daa5c5c3150dfa1df25c4c5570aa624b25c3c2b7036f098c0db49f7851212ae39284ab0c3105f60bc817d13ed2e16246848f0f4d2e0e24c87ae97031d1445a8b7f8eda1dbc2c489228d871b0c011884496fb119c378870896f7199446043a987520e9c2e54b5b8be6125c3954b598a8611842e54b4f8c6e18c410e818a836f0bcc0be8284836b06dc0da81590331294e40e8814913b1d1c366889d150a1daa46fc8f708ce230a44ec6e30e8e17ec3b6858b84221a5a079cb3d01e62d6c2c588d511c223ac48084890a82139444e458b8c162cf4482858b11da235c5ac88e2913b12c428f877f00da03345a7458b967a24142c58b7b11be124444e85f909b228e41c98a531115237e46584890bf2136451c839314a6222244ec4910bf222b42a088df113a2c4a46fc6d70e3611642e5489d8e9e25a4322458b91be22742c588e70cce285447448df8b1623743338a1511bd2276248877f062e0c542c5866716fa150444e4b7d91a22854469489d93be22722c5c7430bf61b3434a876b0eda253c2c54b7b8e8617ec366876b0eda18c4215858b822a162a5bcc1ad001a059c4ac4b7796ee233427388be96ef139427688bc96eb0c4c14a4b5b81e62d6c45d4b69848a24ba5adc86f167a2d6c5b44b73893a0dfc1ae4b5b8c1622bc25388b10fa31dfc18a83170ef61c9427784d909b60d1c2228b5d0f9e05e45ad87d096e31cac5b7c491115d03ce07988b296cb09143864b5b8f5e1a1c5ad40f38b7a0b145b280f28d53185c48986a912592d965b28b6996d222ba5b6c31716d70c544974b6984c62d9e248872a96cb22c459e88bb115e21bc39284a702fe13bc26c84db16ba1dfa5b1c5ed0e552d86067892896bf1f6c3e14b5d82520c543bd84450f8a1f2c3ee87f516be147c2e680cb16b92d7e13185470a8627ac179828b14ce00fc15a807096bb0b240a382b514cd2d6e0238524886b0c543bd844512ce0e62079c435061a28fc0794b5984c612242a0872b09b2172c5abc347086e12bc1d3841116a103ce59e877f01e52d56131872a968f2d1c0684b538be210f25a8c371102a20741cc4b4f862a22725a6c31514d12d2e0a387b50fe910f621e80078732001c4114b498aa62cfe1b684ae886b1e440798b3d120a10d40798b3d167d03ce59e890511ea23b444088a911ae238c0bf84910a820adc13184af0e560db41b384b1050a147c2f8804101e60bcc4944a4b8fe2051a44ec48b0a82172c2e689950f8a1fd40a380f10a3d10d644f889b113a15042458a4b0962147c28e84db0efe172c2e680f70082048c068843504662d1e3f58912968b17344cb8553125d2cfe59f8b43856e21ba59fc77f115a21bc45888b3115e122459f4b41856e0ac44354b3f84c605fc2a082850592147a59ecb3d0b32168c46c4b3d91da16444714b3b83ce1a6259cc86f0cae22da59bc1f513412cd6232845f125d2cce1e583cf0e3d2cc644786a711192cbe15d8011036d2cb6476854511c52cae0d3864e965307d45658696964f2b2c34a4b2586fe2c8c26785770a261b9c33986309647133426883770a252c8601c8453163f1a7441e81f6963b19b43224b1b8276026a58cc85714722152241c44f09052c5658a8896962f0c4c4424b1594722212587cb0f11f61a9c47a4b139472224450a888e962304dc0734b0f91f62c2c47a4b0d8d4e1852585c5ed0c292bfe57f88f70d4e23c257ec5fb108e2bf22e0c0350b8516f62e080370b792c263888694960f12743038740960b04ec04b4b0382760272580c6030c892bfe35186b111dd2bf624d87470bf60dfc20084d10d2a20f429d86cf12052bee426888c95f313bc27a885e90732bd441c4af7899e044c26448478ae6211a57ac2f70ead2bb610686969523191c32783c70cf5214601380e6909f1a5441e86ee907705a441d484d82fe258a423c5290aee20f4015483990721d5241fc40106b920f634a82130d3920ee107818a9073227c2a2889c90671d3c5484813846a2bb2011c8130045001e40980068fcf204c3f347df90261f7a019c83900651ece41c87b28f8b211c3e247b5908e1ed23d8c8470f611f4642687d08f5f21343d747f7909a1fda3edc84d0fb51ef642687bc8bef21442fb482790a220ca407c851104d200e42888028fb321443ec4801909e203a3f0c84f10011f4e42787e08bef20ec2fb47d1907a17da3e4c83f0bed00ce3e980328f8b1f4401940238f92008a3e1c7c300451ed63e28022800f1ed400347b38f66001a3d8c7b1000d1ebe3d780069413128c5044a9184e62a42575c74f15d52a4e3a78a9295e718144e74af18c021a72555c20f1555246609d891894df10845374aef89ea286a576c20d04b12bae1388a9295d304542c68ae780520c2a572c6f10ef92b8e1ff853495c30ffc34a4adf87fe289256ec073022d2b6e1ff845695672acc469496b8e86) (ReplayFast.packedGroup 6 0x15d429a89d507622ff46008c058e061e8a600c77f0e8a027c60184d108420d3c28282b700d22e1c18a83170ef6098c28983850d5210cc2228997080a137c050828705120bc40bf891f0d8e23c2354c0331092300460288f102fe1aa437f4c05856e2d14459891f05e22e5a600c65b180223c2601c10500a201ea600c65b0ca21d145a2899f11651fce43a8b6c87630adc3bf8315062e1dec13182c510b213bc5c38bfd0a1a22ac332883517b61fcc60084610fe2172c3e58417088a0ec241ac77f062a0c5c13182f5157220d41434c01925a051c23085ce97ff1d1c4794bfd8e8a126c2ba84c9099a275429a8061020a0144073834f08420a1c01b82f1080a2f9e491891e969b05e403882889573098c55c4b458dae1b1c45988b5131305fc32d86a880cb019445847c984c60a1c16782cd00ce049c4c444fb965a2ff4209892c86c70c541898317165a2d341b187cf125a0014410848909ba12bc1b4839880cb2f9c2cc886f168a0194456417d8e861b343b940658aae154c03684fb056a1dfc18a83170ef6098c5c3828902fe05e403287c70df605f43e44b45968a22b255cc2f515712d162ab877f062a0c5c5c38b4497fb1de45968709083624b25fcc1e105a52f9e5f3859910de22b43bf8315062e2fe25fdc17905112fe627d8bbf00c92fde366863880d3098c17a806880cb01b415a8263170e0a240bc806497cf2f9c4374be9969a136a5f3c599115a1dfc18a8317170e2d145eec2b717552f5e17c875704060b325bac6f916c92cb618b8315122521d64ca844507690d161348b74824701dc08b411b883e11f2079c0f30236048c59689e48247046c0798123056e046c0798345024721dc0918874868b046c079834517ae236417b826313ca0b3c28c877e933f17e44cf4bd785ee299c0bc8263050e06dc5cb88d9062a0c5c162883913ca106c2a8892d0f8e244c40388430b4e2e6c5f18b5b13021b02525c54b13c90d16079834502462fa241acbbf0b9a1f2c07b8a4a868b2f9c091c54513c9046e41a8881056e2f5c41a88d709362204476851501e60d144f282f704c60a1c03081b711ae2e5c47a8747158a14fc2ac84cd09a21f0c27183850fb60b3c4648bdd0082048c08d8071002202aa1a2cbd7106a235c24d888111da0d140794bf5824a2f721a2c2f713ca2b143ab853f0ab20bdc46b8b9711ea1d1c1318a67036e0a1c0bc87c30f8e01843ed8807099a1344271835f070a23243328b9b00e22f8c00883b3068e0d125cdc041008a0b44395822b17d520d65eb851501e62e6c43b82b717e915862b087b510692fd617b826313ca1d5c55c8bf18836158441b81b700452e6e5cd898696bf2d7c0384be984c60bdc4f28ac5059e1dfc2ac859f17b92e6e5eb80f317d214545f882b909de0c5418b88730b320bdc4f287570ab21dec34f8ac50b321f0443d87f3125a1ae435e887d10f21d1c2fd869710762e6a5f9c4450093137c26c804901192fc618a831704c60bdc5f889e5158a1d5c53382870ab208240318599125a1ed44f587c70ef6244c3f787e110861f0437b80d30d820b440bd81e097e313bc17b89e5158a1d5c533855904122fb25f7c03f092a136a5f6c92d17da244a5f4c0f3056e2fa25f6c59d177e26542ac8b4b0b9d2fae34281e097d314545f3c9e50ab22b1418a831704c60bdc53381b717ba05e449687c705a2244c403859d03c21f043bd4be58e8e0e142644be394ce06dc0bc892897b7166418a831717b52f8624a804709b52f7e1bf84c897bb098c0db82870f6a01043f780d297b71fcc5ecc1b712591fce3f98913132a051c2e74bd781e62f5c5e888ec97af03cc5eb8bd110ee098c17b82b7172e23943ab82cd0efa1a7c34181d70bf21a5c4734bd797ae03ca4c1c5ab13052f5e5eb8bd110ed2f5e18a83170a2a2f5615b826305ee27943ab8b8714ce2eac143841b02f2019c25489eb0f861ebc39587e90fc217cc0698bd383c20b425e8c55513c92efe2ce8bbe86c71f2c1b1891297131dbc3b686e3126d019627c87cb12262e24032848d09610196035806506c727ac1b187aa979f111426c47ad979a1cac30c826d0f592f362f885ef0f552f2e2f8819881e703cc458448f940a105c259422d888e12242d6872b0be217bc11640f381e622e2246c48d091e1eaa5d8c5fb0c652e660b681f6969b0c5c5a640f3973203cc5d888ba979309cc13a800e97632d0c5d84bc78b32287a5e0c36b09652d1627c8bc1028e2d125e2c7bd002908c61b5865d095e1c944b04229845208c40d847c98e5612cc1a087c8977313e45dc4bc386821caa116c7b10f5e1fbc3e780d3045a0b4a5dcc7cb0f9e244c4f58b8906c624e43d74bb190de16645d84939891e24e21b1c48d06c612ba5d8c2630efe0c5c18a84f9175606dc5a28bc1028e01b45dc8289050e2ec40bf82f111661d0c3b74bc18fe21fcc3e58b89177f26542e54bb980da0a240bf88b30e862ee25dec6010d2d2eee1b5861c97731db417889dc976f23c437888ee976b22d45d9c6f1116d2ec634f857b126e248c36f86e3116a22dc45985ed02fe195c30b4baf8c122eb60f586969757098c17a806f050d2e660798b9911712ea6399872d0e5e0aa448c864e974f1fac40181e105a201040694ba58bf21b145cd4b9f942a2e7c47e80770bf2199c3a786470c6e06a41bf800e9747))) (q (q (ReplayFast.packedGroup 6 0x28544b18179036e098c17b82870fa62ae44f247d3862a0c5c5d38b2c8f93122443947bd843e0c1227dc3bd069a0e2a141c2831225135e24d856b099913561aa8451074510d60bf8a1080d301a443740ab862e10d2034cc05015601a445c448f862a0ed637c877c86c71b844bc4283979a1caa055c0ab180a22e415b8283056e22dc3308b870efe1dec50a86f7116a1f4c4598b9705e20bd45c08b6d06c622b21b4c7450afe1dba1b1c36d0d662e4a116c38517ca17e433489c7169e1cdc0b0c1670c8d02ae602848f0f3e01a615b80ab116e01a433081b706c6262c3be88ab10b21bc437c88b504c6163c16284f30b5a168c48988af0ade0584456848917561f2449682f106d205f425988b300ce08b21b1c85904c6163c16285a306c622bc45681618a162ff2034c8b7056e171c3308069115502ae2e382c5116e22ac055877f14721dec50a8b15062e0c5437b88b50f8a1f940b0839309e601220b0c74f0c02193c32281ab035219ec3a186cd0d2e20ec0fb863900520844487817d0afe0e22055c8ab0efe1dec18b83150dee2cb43e287f502c101a62838069002206dc2d685ab076a1df437c87c512261fd441a814908c6135c05543b58ef22db4231870908322e820b0c661056e098c008850700d220d40a4846301560ed43e884d502f21cac0b081b2891f30143de879f056e0a0e45b84fb0fd61df42d185ab0b5a22dc27d87eb0b1e0e9413182c50de21be4457848f179622b43e78bc505051fae15b8661170e163c13182c50b460d8c3f588ae89f722dc27d858f0efa1bc42d182b504c60b1446e88af091e22b4036828902fe22ca46ec2b504c60b1446e856f091e27845ed82f102fa22d24f0c7d311a123763e988dc89f70ad43308b8700d2163c13182c50b5613d42d184fb115e27843f5c8ad091f14245fe42839226200c3f58b87056e098c2448bab09d21f24395892d091e098c14180670366034c0b08bf8985701b452f4c2980da12ca1b1c5ab175613a427d893906c5309e2848c258ad6126c5f247bd8f7a1dfa5e5c661116d1ef618a8313062e0e94131877b11722d0c45b8661142a1bdc45a8b2d0f9e1f4c3de87fd11662e1c0bf8b9705ea2db461286b3002a185c5e581b2984b05fc35982890c2e018c5e64c238e4a1362610c5590d6e1d5217cc2f90d731ae43ab4c1f84121d5a60ec3850e8e18c260dc6af0ead30661c28747169d283e29f8a0e8fa718043a186cd0cd21f4c34b4c17899230561a78c1388420e2a608c599145d303e29b8c0d980613424cfc669133d302e24488d6981320ec34b4c078be61caa602c065117530061ca8ba897eb01842684bf38922147a5f5c745093615d4266416382c62faa592c7c7100e0bdc1318b2492d312244b44bdb856a2772592c96317ea2c925ecc49b16792ea624984d8973f091c35c870a97231be40f087c7100d2c96168817903c12c8e24484d893830bc41674997868e0e6248cc6950ec614d241ac2b500d22f623f9c04105a51fc6178828688c3114420240f388c214d2032c0f300ca1d443d047d3907618ca276c4a304ea1d02224c6670bf21b5c31943b18a8e0ec21f1c92d13d6244c3d386f707c6112207dc4ed08ce28bc07d85ce80cb019445846a588c61a94384479d84e618243a043b18196147a052c51f081e1492032c59900ca129c1d8887f014a13bc5ed82b70efe0c5418b877b147213bc5c388351722051c3f887d317e61f2a052c3b110fe0adc079879d0b3201942538b8700d2246405288e1180214143bd877f0cca00445ac87f2814b21fc15b850500d2129c5c385151722098c4cb872f0e5a1d1c479817f0cb60a2405280a10366137c4dcc1931371265e43f82b70a0a01a42538b870a2a2e4451c88930efe1dec15b8069062e098c3a7899711f21bec4c48b2d11e6199c2fc86450726137c0508bfb0fa1265e3a7849b0c021d0413a8273001e100429a8577164d24662de83b110fe0adc2828069170e166451c88930efe0c3403284a704c614545c88919056e1d1c479817f0cb60a2405289c1175124661d8887f056e01a45c3809f0b3228e444980f30f3a1dfc18b877b00ca098c24d82b70e9e265c47c8b23131223cc33385f9164a191c32281a9035611540078919007609d409b805e93131bec4c44b2380c20a240bb817f173e23ca4cbc74f09361804423874104ea09cc00784011646300c29d43b1876221ba230c1370a750ec607980650b320ec4230899697b70adc3bf8315062e20d45ed85430b9a2efc5a2c1470f8a1fd24cbc4ef0efe0adc18a8317147220d45ed89970f8a1fd40a385cf082617324cbc77b088a265c0a387f10fa60122230cc0508c216f243ac665002221d2354c1ab0c9d11862ba8505056e1dfc3bd826308c2111437d899709be0284143828905e205fc48f86a90d8e22d2354c8f702fa23c2230c5750936141415b8069170e027c3a28b2d125a1aa445585130cca1184264835f17411aa6596857509360adc0348b87013e1d1418a831704c61aa41c284d100c2300c14382890a760bc4163817907be247c0be87d10d3e2d1426d88f70e4a1a3a5aec07f01511f4604087ab09261cac1a384d8876316643bf8065094e098c07983b1115e13bc248872b0fa2136426d817f16b93006282877f062e098c248872b09b21f442f7843487630adc13182c50936) (ReplayFast.packedGroup 6 0xac45164c598c021d3c3274c578c0231563a5864e955b16642e547758f2e1daa1b3c36d06ce1dd21f6c91f155a13421a5c3ed0695110e26e844309b5314e24484b302fe31441b38289051a1c9c1338b970c2e1ebc10587c298a305ec1328288989f098c5b14c4d80da1972625c60116d931262c784de988f1e543c64c458b462852621c66f133930fe3a287408cbb197461f4c4180fe0aa261ec491187930fe0bf8a5f0e4e258261ec5a309b530ee2aa8a168243122426e411f823e04843bf4c398472096261bc3230f2530d6099809682bf1e5c3e6415982be05641424bf78bf62fda619c54b0eb130c6245854b096130be3a58792985b07cc1774c298fee060a612c1f3064a0bba5ffc1f905d916ae2d5839709b12bbe2c88aee97fb06b43274bf98df61f2a5f8c4510c9d2fa63bd84410a492f7635d8b93082e1d525edc04101a12f56173823b03f11ae617e86b88107020c14a4bd3893613425e5c55d0ea90fa619e83e88caf022c26d44358cae10d25e2c06d0d0d2e9e15c89dc974313a45024b9b8f2e1e2a5cbc10101fa28125cac5910b952e461868792971f1bdc2ce877a97170d9c48a49818b5626025c0c319157e1df25b6c1f30d2d183e30787548c27184c259460f8e56183c2574b6b8bda279a5a6c5ed16cd2c9628880c2963f196c0bf8616954304f409b82ea949716d44a44a478bde17c43d349e1891226262758a1a92fb24e40c0817b12f301bc4b7c36d06ce24a2493c4530a75237609a832c826304c40a948db8302291a465c6d10d9e00aa376c027004a1bb243ac76d0ed618cc08a89b4909b0c041818a85005610b43b54841891213ac614483188f617a2405c10905d91ff610982ec8ff70ba410882ee8fcb04b42f141798bd61cec0bc86148fc71c9c14247d1826205423dbc32305cd1eb6206836e8eeb05ec49346ff85fa1af43ab46bf8be2099439544ab925a12aa343c2f7050d19fe30185638c0a003a255c4430256244a24cc295045e0a5a20ec493072a13721d7c06304ce0a1a1d5c4cd099e04544be43698c5218b421842c98e7a2c7a024c2c900920c5418b8a4b17a90b2602482f710860adc4568b9711661d1c3ab89630d3e0b22116c2b7172d05e61af84c88093210c6028049045a05e217ac38714850bce3a1876a836b169c3bd417991720c541898703170e0bcc0bc81b509c62e1c5ee82630f3610ec29f856f0b0a24e4457848b16d62e3c3958b8b11690bce3cd89d3115905960bf865b148d01264218c0500920594116c8b9056e0bc45cb88b30e86098c15b82f10dae0bca0b2c2b7045a2e5c0b288b885e70a14164c177173908b645c870306260c54179817902cb05940dac743116505e615b826302fe196c144806709561eb43fd872a82cb25bc45940ab8916147a053c04f00f501264218c05009222b415b80a7172e0dcc05588f3056e098c14380610fa60592053c2f1014e22e20b2c5a311c101264218c05009222b415b8b97108630141b988b901571e6c2bf876b0dae22ca053c79b06d10126053877b05920bcc17a82b704c601240558b2d16da1f640528499092e01c45fd87aa8157110424885248093029c45682f50b8e059459688270ac61c0c1798315062e00cc406824b05ea2db43bd82f1056e098c35f822d13121f441b98061051205e402484f30cfd01263bd8315062e1f3c3fe87c50fca0c4c024868701561ebc3328495036a1cac1d783ab08391a1e189800309262fa2116c7b710961dec38186fe82cb1dec18a8313062e1bec22282f305ea0bc415b82630d0e13cc45682b70d7e05940bf865b05120184405822d007e1382343c04909b21f8c3f2849509261f645a687b082cb0dcc0b2879b1701029e3bd82c905e60bd405384f509221364292851f088a103c5b6467f8cfe1e6c3ba8b950dae236a33fc8e111e63094463441d8cfe1a1c20e480b8e061afc3e8865b045a1cac5e687fb8be21fec4058199049606c2116c4870e4a2a84265416591e608b446340a78ef60b1c17982f505e20adc18a8313062e0c3438182630b8e13d40b28b2d0f6e1f1442587f50292029c03086ff131222b43e8c6bf06e6135c470843b8f361dba1b9c74517fd029e14480a702f21f420b2c4f50ef61c0c37d843b0882111443a84df09b201fc04084870e4a124c0b288d5119623443cd856f0d8e1dc20b2c2b70b8e05941b9828900c21afc26684cb0e8a1d1c1af88f30cb6186235fc57f0ad623821b9c17902fe1ebc3d388410f86205435f83730839059629f856310621e9c0bc828902ca01840c984cd0e5a1ccc3a282a91125210e034886e8d07056c10081e08a33194c43c43e382ba060a034c069180a0f8c28c8682906b1ac4384446388c61c223e9c74709ad146617b8263056e27943ab82f9050a123c55c86b70d4605e428c82cd17221df228ccab904c60bdc4f58b250fc214645e9468385ee098c2e382b7172e2e1c4f287571572106c3e388430d821f4c16686830ef91f4e4f282f70eae106c15b8ab9062e0c545b685a717aa2fc21f1c06907c60bdc15b8b97170e27943ab877f0ef62ae420d8b6d0f8e1bec42186c087c70adc1f145f78a9e15445b643e38efe1f4c248896302f206dc426877b0dee2cb44018a15062a0c5c13182f7050e1cac4f287570bee0d1c55c854f0e0e2e6c1f147eb89d22c8a3e9c77b0dee)) (q (ReplayFast.packedGroup 6 0x32be13c82ee86231284657430f861e0c444894d9d8d62185a6cdc49b124e29bc29d4d998aea126c3a38b8905e61b341b181070222249c29d8a6f09a1365e390871b046a083433a82569b2b142468a4d938bf21914327866b035936462fc866b1b1f06144ac4d8d8c9e19242fc867a9b1717e4335864696c3032c5b04d4b8bf2352a6c4c091058534563a385f90cd23452566c13704e20bbc566821103f1361e0cf82a89b0b05ec3d34d83865600ea57bc4cf15ee01ea6bfc5d51afd3606338839d123935fe2e984c8973716d45cd4d7d81260a7a6bdc6a315e924362fc890c9af318143274d77857a35726bac2390e4135ce3fb87c29ae3100434a4d6f821a05426b6c6a30e1535ae0158387099135a6301800e9acf11341d14d658a1615f42664b25803e2c926b1c0c3017a040c0a985df0f1534362d98d0c9ac3094c38f4d5f8e8e34525fcc6fd17f135760d1874f0549356e2a585229ab31c6438882209aab355429b4d57893627546aac53501ba0fe40154ca98afe1d1465442b390b20acc44247d18bd21f442f04d538e9e0ca43c945f7830a18da2d4c48f0b5217dc65dc6f7036917de18b82f90bee1f2c17d45a9891e0be43bf898b0b521f2c4898cbb05f535460f8803a9a9f15fc3ba4d4d8c9e191c33483a29a9719a44dd4d498ee6351e1818d45860200aa6a1c76f0ed60c0c1b14d4187c224ba69fc301150931e63ca8c7898fb1e6c63e4d3d8e6e1cec3c98d3b88aa193a69cc0e9005604d418081e905cd34de1718d169a6b01d46654d3391e6196c43f4d318cda0e7c32448e191c225fc4804d2f8e96270c322839f133134b636386989a5715dc2b9802a994317b46504b45950a1baa4efc599091213bc2aa89f1158a17344ef8bbf0efe047c1198b449a5315544f14d2792461a5a692c74f0c8d348e08486549a430c943c94acd827a2b3268fc7391601347626684d10a120e2a2bec57d0b0200aa68dc5730a75346634a86990c12345e11e81f69a2b0e145f286310c6e2bdc217821d0055344e22883550805344639885710a6d343e00683fd03f134361fc802b0ae2035c29b4d0b8016025a32ac1330ca91c4e2f287130bc5342608581509a0f199c3234d058cd2191a681c30d131d340639980dd05d933fe0f6869697b7148c28e812717b533f609c805e838b071400d411b8896046a047c08f001d33ee10682568097012c0684cf98356191a67bc03d0f4d33d609e872d0e5e191c3228455133133ce10d82e688831dfc3bd851d046611044eb4cf18e661cbc0d38174961b17b45864cef884610125cac4e5172933b6450817f10d92bee57d886a99d704e41964ce98e62339e29e85350212039a527c8a50d62228232ac05501cd13de32a836b09ee293a672c44b083e1202649c3090a7a14d4084842b0b19322e0cf82a0991304441854c2b86521e325abc72516ad01a60d7806894cb0ad461548438eee210a1f7c60707dd236e1578a6485eb1d1c17a464d8d56236a324c64d0c91200617f8800809306bc02449a58a022692034c77700d101963bb806487df0fbc6454bc584c62f125a9c5ed19110bd636c82f4887b0d0c21e434986922d4a597c665165d2cae3028b2a990f1824643499f8e8e267a3d6c33d0f591ede13887b682c7080c0b14b738bfa2dca5ccc23b1731188e3118c9298b705a462d49bb937600ea61ac0551869338e3a3838509a129e62aa8a7899c309dc3a04cdf8b2a15142e5406380c60a2265fc3b5197d3376537853499b71d34138832305413366004807a99af002c07346638cc62df266ac3a30c89334e3a5874099a309c44d64ccf82de06b23e0c6fd0f8133362778a36999714342664cc983360a82663c3550745331635087089423194c50849c38e96270a5e3c4e5178d1ad635a89ea99871e843904cc18d8e1daa65fc6f90e19145e28b8688997b09841434bf597ea0a1a65dc5510a9e24b265cc1f50d2d32de3bf8cb58252136a659c1a30c9d183e2748a1686e3183c1b84bcf82da0bba56cc6f915b1111e2238bce9287128c4a14cb18872111c3844caf880214d2656c26105252436335890c9957002c03d49dd85860a8a4d2c2b913ba01b44d24ca98f2e1dba653c0e505d9329635d87549947153c3aa4ac985fe2b241464ca18d4e185a340c51d0d021dea64fc0750a2532762a58754993715544ed4c9986a60e3a64bc0e50a7532561a9838a99270d4c6344c9180b2015c3a0412189d204825fdc26517f5323e06380c5009e0272326c7350c99297e15b8a5e991b1d3c3a04c8b8d9e1a5263ac66b18e9322635086889827243c6094c8783ea1a6a222c5990ef613642228398990b09dc641c279001d0ed611383b485f71d543ac86b705f627aa640c73905d20bbc08a821100552e0e21781150055125e24b8b8298ff09b43954c7d98f2161454186df18f70c043b64b478a4a147409280f5168d31e63b7876b06061b7a63bc47b0a1217825cfc66f16d30684323480185ee0bf418e880113d51a963848b9f0e161a9422e8b6898eb19bc3774c73804621143604c718c221f8a493c49b124e2752556c05916091196232855315592ea619d8ba898df12245114c6d8f4a1e324bec97d140931ae088807a98d310b41c54c6789921344632c50d00f5318e28680be98c310842014c5f820e039a62ec57f12c9316e10781f6945b) (ReplayFast.packedGroup 6 0x36c266802b0e5e1cb43c58dc5065a04d46f18de90bc605446b1829b0c9d371638c8679031a36f61838220945336f41848e1d1c0a28a46e28e070f0e37e43d185af007528a66de83091c3a371470387870b1e0d7c18686510cde1dfc47a88fb0bda28a2703c76b0ee21cc47034e1d9c0a36f40bc8e1f06120c341af86511b82250c70cc5350942003a702cdbd061237e40bc830d06be00e41928e150a7614d416c858f1c3a1dc470c8e049c3b0d7c6d9c58f1b6536f60bc8dbd1c39387e1848df91c3538761848df906660c2470dc03b1c2f16e470a85349b7b00d418481791c2a14ec6de85351c2e163c11c80391bf60c341af8e050e4238663cd85c29c2f00d43c38cd78ee229f40838cd7071d36f618481791c2a14d470b8dbd0b1e0d7c1868e049bc701446f14dbd8b6236f24ecc94715fe185446789d911c936f61af8dbc9c2f08e46fd835f0e42194418687871b81385625084a3001d251e47988f9128e23f2709caff0ead21461c68391001621426fdc3cd084e0e42674c4270e4132e61de834d071905e60bc8cb91bea00ec6748e0f1bf6384a707c5ff0c5a383a709cce91972366c16c891f093605e453785350b1e37d401d83251c230c341af8db299d305e465c8df5007633a43168385133200ec11e85ff02ea1ce40068dff87462caa6fac13d026a2752674cdfb197200d411f823d1c220f3c7098177001205e45378ce91bea0c341af86510b1e37fa709c49b0012366c6f184cd0e5e1ccc0ba4ce9893614e46748de30999384601a8cb9001a00241c5802701ce366a704caff1c1223ca6facdf51bf718246fe4df582f200d465c849b001a00245378d9b0a6a039c3c4802707160ef45954cb982f237d46fd85ff0c5a383c01d80e3027a14e465c8a6e9c1f09dc11f8e0d83de05d2705c3251c030c9c01d4dfb9bea05e4006830d06be0c241c68c87077a37ec09e803b13320c947004e0991f21a8447e4e0785b214ea702c77f1c0723d447d893b11fd38060f7858f04ee1944302817502ee37fe3bf88f51b9223ea6fdc5390a6a038c39b8b2b007537d60bc8df50cd237ea6fec23d0d2d37ee0bc8df5077a00341c783091bf2009c004803b01ce14ec39b8b2a9beb00341c683890bfe18b401384211bea37e609e81350a7137d6004803b1332039c11e853b0e7e05d2493c329007505e60bc89271be700dc01c83329bc704140734db38ca2340a493cde3093605e401b800906be16e44908535124e0fc422880e7020e247c6f983851b6526ae13189aa9b67194433686711bea36cc57f8af51bef21b45c988a09beb23dc47888fd10fa1a9c5c94df3893600341c585ff0c5637963a5864f02de1d026f1c00d1bc637941f88df18cd20e226f7c0c3018a042c03e4ded8912234a6f5c8d312f621926f4c74d14d537960bc8037007237941994de78912226a6f2c179006e003400485b91bb6039c0138389077a0f3422b4dcb9b96233a6f1c179007200dc1848009001a0e3c01380e70666376e2dc85389b83163c681c77f161d05e60bc86671b82249c16c891f1bb6114c643865106be05e46f18d03161d376e0bc8dc1093600346ed8534961f2c3c4804de3801a368c6edc3f11b8719b41c54dc182f20c346e18ddb1b82163c3bf88ba9b8305e46e186731b81378653c89009bb719cc2dc8dc09ba31dfc5144dc3801a05e46dbc66d0719368e2dc8db69453220451488f49987095c6614d4991fe1664474417982f209dc01b8d490bfe18b46e1892705c6368c0ba4dc39a9218b43158179006e370c22a84530bfe374439b864f1b4706a46d14dd184ee1d0429d863f05c605d26e1cdc31a9129e64768a7911ad37362aa84ae9a9305e40068dcd124e376c1f8853308960e2c1e78dd11a9217826e8c1791b9a249c16c8ddb001a0fc41c583ff123e0d7c3388dd11bbf23f447c88f31baf10d443f4dd1861a19446eb8aff0ca22c3c2cc8dd110ee05fc4724ddd91ee21f40b288f09bb7373449382d9123e126c0bc835f190e14d46da858f061a19446ebc77f161d375631f81749b9b05e41af8309190e373439884871baa16bc6eb8dd98f461daa6ebcdb5120a371c25785551b6336c44744dd5861200346db4dd391fa23e450888f29ba32c3c30e8dcf8b3223926e6cc870a6a14ec2d782d91b7a1e8c3b84dcb8aaa23926e4c5ed0c31371e46788d11276234a6d8c8e51276239a278c863127621820bcc00d0b7236c40bc44eb89d6217427888cc89d71394275885e9b6337141f88d471b61371629a85390e620b643b9417984ee05e42ff862b1b8a126c6694dc582f216e46e1c6691b8318b42ff8277001a0e2421084270a72115c1718dbf8c8205d20bcc5b902f20b6429c8927061105e62dc8179147d36f66da8aff1b771d544568db98aaa22c20bcc5b9064600dc00680090ca21e946db83f108960c240bc838b124e142426383d305c603742f1809d0056054406182bf038e070c1104db78a6a126c1c7838d084e0ef422b41798f0a1e9413b800d06be0fc41ff83090716126c284874102f236d647e8db391f224ec479417995fe05e44594d4987e200346a4853705b21e7c6d8c773123e18ac1c74d498e6235243cf4daf879636b621383889b57104c2b04da981ba04441764da780560fe45934da5827204cc1774da3847e0cd26d0c13300aa02726cfc6731839)))) (q (q (q (ReplayFast.packedGroup 6 0x139a71cc77f119223b451788fe9bc315c40154dbd8f1205e46de8575053615ac18686671c711e2614d8927027a18843c485b919ba3782514c9e514521d52718c48911a924f644d884311ad139e27389e51c61249e49384a1069e392c0bc44e791362264273893c9c63235446384e7142d249e14d81791b7a249c7188e4c866f00dc19b4e398cd638e2726c66b0aea15ac1868e389c63199c14d4de9810e215a6f3c5750ad637063a58a6a924f05e414d862b0c4236f424d8e310c5a34ac2ba849b1c66249c1964dbd853605e4590c66913952b6e4828c05127b226c6f384ae924f08f411c8dbc90bb13d4274885c85370a6c0bc893d0a52249c09e8adb0ad62c8456f85c2964304f471b4adb8856272464c800d164124f614d8179085613ec6e083cd1c9a126c2618d2b06ee24f43368adb0ad615d429f8de9136f229c4758893136e24026f4c75513ca293a56dcadb175e37a256dcadb133231626f4c139026a003c13a805e927b05e414d8dc11c9a0ddc2618e590aea15ac6f48d2b0aea15ac24d87a51279394e45c889705ee394a49ecbaf0f161cd439c893d1bfa14b46758e5b80be003a72cc1790cda37062158e5907211e1670487551b690a6e328835f061a1e140bc829b0aea37040bc829b0f0a15ac1af8e5b1cba38a67148dc49cbb0a6c72d878502f219442ba856b0cf2374272dc17908560a6c72cc49b182a392c1c54dd1980a228c45088a719da328219bc039066d1e160bc829b0aea15ac29f835f0ca21e1409e87890b7233744cc8d631caa16e43c3813d007608e46e84e558bd6193a3c2c29b093605e43c2800b069e39223c2c29b093638cc0bc85750ad610ac1c587851ca9395e27788ea9cab0cb43368de89ca71d6445c4e33806e04d4537853c9c631d34702cbc90e811e160bc829b079a15d42b5835f04721e143c5866d0f491e163c287211c090a6e0bc842b061232e44e48c990016128414d8e330a7a38c409e8e51866604f42b78e2a9c9f285c4674e3382f210ac64c89c919720c24186835f0ca238cc6e081791c9b272425083091c97002c724c29b0a79391e30788d49c8b38243aa4e3380160a6c250853d1c6304f43c485b91bc326643274dd18e4229267048755128d0a6e084813501cd05e60bc829b149237443108dfd1bc20dfc6fa8e311c86003a718ccff1aad378614d8dd10c4237f452481791bc204f47218e3106f2003a718ca49053638f47184de1853637445248de10cd238f26e8ce331bea29247228dd11c860a6c0bc8e4706ee003a723cc151c6137e63a2876a9ba339142c78e331bea126c524829b02f20c341af8039064a08f46fe8df91c6217ac397873d01ca0fe460a82ed079e0f3469a84cd00ee00ac2e183010fa219443cf86791ba13916524829b02f239061888e359286003a719ca4905360c24718c6950d321cec171853a9bf3243c0074de18a6a14e439d82e30d352b8e4cc8c5694930a6c52486211bfa05e4571813d16432c8401d4ae3853629243108dfd02f20c446f0800f09462b8c01d4de1826a003c25185369a3338f434a4a49949205e414d8d191bea0ccc0bc829b1a3237d4524849b124200ea609c49b0a6a14dc60a8de3079e1332524c179053634646fa849b06be37f4493890f182617ac39787350e7a0fe400783cf1a6a13346f189d50b1e378424d84cd009e018411f830d1bf21dcc17882a7054a0aac3bf8a49115137e6153804f047208f411f82a51c6a070c1614de1847208f432887870ed638d40bb8619116534661848df9124e00ec70a8535164232640148d18924f2cec68c429b82f20a6c31589271bc21dcc16c83010606366c015838306fa39026f0c1790536249c6f0837f1b363866072800e9bc305e414d862d124e38646f04e1b928638b429a4de19c3638c46f083349c3300e411e82391c2a29bc64b853b001e0b6406e837d1c65378670d8e191c620c3418f8de09c8700ec2298c969bc3163c1af803b0b5e1dfc6f04e419c7a003c64bc4a3192d38664a18e2d1c31386e71883251c6e0c9471889431c5a386a71ccd7b180a228c45388a50de238e2559c7590aaa2aca6bdc8a91af6240264dc90111f6235c47f8c9b11d938fe27984e9117938f6210834f071138ee453890100d221fa71cc77d115235ee47d8d7b11fd38de2dc803a9c6b01dc1838e33844200aa493c927054e1d3c7188927066608fc01c829b0c4233743274a2991461a8c452492794521e2414d86211c6216e4537862b02f238543a0853b00b6249c13d4e31806e29bc6fc4e2f980a22a2514c1791452385429b8535026a29bc6d9c039065928a614d86210c5605e43a68e150e8214dc29a805b1c590a6e514849b053605e46cd80e51c5a14d416c891f1bea0c341af8db3064a386a716c34f001d0a6e5148df509360a6c3a28d9b0ed6378c5f583cf182a14d43c385d5066638ae01c85c29c5319c46024e2785622252712c8a31c2322846768dc899bb0ef4710429b945237d414d833319ba163c7084cdd9452126c01c8cdc9c470bc47094e21869a0e8a70fc055012d38763538164853728a46cd8135053616e43c385b11ac600ec11c87211c0f0d7c702cdc51b6a2bfe57f8af49b8b228c450893b1149358e1e6842708f90a6e5148d9b026a378c24d81790a6a29bc210834f089600e4228838b001e07f41e783d300aa) (ReplayFast.packedGroup 6 0x23344bd885e83c30b44167822b03c136de2dd803714de36dc29a4e6582f23a4c7324e959d1200aa749c5b1185d39fe17b88969ccb05e47328e7d8e9631b2732c66703cd394615f80bc9c7316e466e86549b6f1cdc3c94aff81b6003a527c4b301fe12ba4e4c1790fcb16ec3c941e7949e079c24d89c9071e1cc42424655807607f6595800e83cf293c4e481fd03ce03cc1848c150e8a0f3c1e6876b0caa1e8c2d987e50a6d195652789c903ce03cc1848c15079e2fac01b8a6f07f216ec6db41e7949e272471c86550e8a2bfc609876b0baa135c73783f90b5e33740f34e399cfa1952681c8d7112a27844344b13809e003a57fc655149e27240fe817915be39f473287450cf6304c1de8df70b85195652789c903fa05e46818aff0b6216bc537853b0caa1d1473685d50ed519562c7835f071e00ec01380290caa38e47418b129c730c143b94c539ca2233a57fca4f139207f457f8c530e8a3762589cb131c0538a6446888f12762242629caff03fa0d7c714838c95ff293c4e48d0303fa16e4537853b1cde2bfc48f8beb079e29f41c54aff86be19441c7838d004e102c1e783d30ce219540a980bf168624146f58aff119e25ec4304aff9276234443d886300da314a527caff1cfe293c71c8e930b66397c29b83cf079a1f92749caff149e3a4c2d78cdd03fa38e473e8e650cf60f3c1c081e78076180473d869703ce08ec739864f0e5a1332749caff149e38e472f85350a6e0f3c1e683ff07f20c242f18103182600ec015872f1d113a46266873300bd3a3e73d800e9d1b23544bd88669d17054c6314e8983ce1a5a527caff149e39963388e649d0f305434a4a4f95fe07f40bc835f0cf60ef45278df79bee30ba527c651149d37de3008adf0b76315c34b823b0075293e71d8c05149e37da73ec6011cf9387e0cf82a105520af470f4e858342193a741c7330e5a399a719ce090eae36d26e6ce0906be0c2429a85b1120a39246da8dcb0c2a2c2c39288d11b9a239a703ce331b3639a42664b139626371257fc1fd1c0d251e6e28aff128d3a06396878c9cff1cec24d8e7d86121a526dec8a91b7a240273dc6091cf3354434b41fd83fa39de3368e6499af035c0708cd70055362615482a11b12003a73ac9f1116139ce0158e7180ee003a737c5351cd214ea732cc151449389617b822c9b6f14dc481805119af2ebc00741fd9b6e07f2242ca7d0ee507f60fe89c91a0639941e78e6d061214ec09b84850f36335a189c313110d121673284850cf20d7c3288c051c4939b66cd8beb1cd304dc6f14e6583fa27241c5838d14fa247a681c53506121d1471941fd8cda12140fe8e651c7205e41af838b004e39a46814e6b89e6216a681c58f0ca2340a734c5af14de16cc3a7853b0caa298401d8e6783560aa2732c4851cc719bc7314d03961e2c366818b0d114e0c4c4494b0d96620c4c58688a096632cc44464b0d961a228a598c88f16622c2a0fece651c7214d429b8e5f14de10842258309079e19e401b803918ee178c08183070056039c004818d03fa3562732ce5f0cf21214731c6511ba1397e60a838b085614d26dbc49b1b6d39763968c46939315d44e44e598b72394e2dd803a9c7315ac4e44e338a6a304c01b8a6e9c23098c6dec2f705a112160bc835f0ca219bc3a5878d0f2a121447988f910fe05fc6e44485916a384417b82df93f222ca14dc8b304b7278c45a4179853605e4215825b09420d3c1a6890f1c660b7c315862d06f236f449b856f06022e2472f803b1ca612143d18e3708ad36f612d82df06fe0de4316862b053612844878e3306a60d3c0bc842b06be394c71c8e591cba15c401584a11b7a397c19a4e618b5e115a72fc23d047208826dec53f061a0b6429e858f0efe36f272ec3530942393272cc4a11c6e14f41708cd29c73128429f830d0b1a037429e858f1c6e38e2729c66705bd2ffe18f827117fd0b7e12d890f02f214fc1af82df1ca615d43c24e5382f20b7c29f835f1c91394649d88d09c93183c6e34e37864a38da16fc25b06a60d3c14d81791c9234ac72582de9b870ac444642df82f239242ba829b04b60d3c1a6856b094238cc16f84c106a639343d08dc3066939361388c8c85bf0c9416f803b0e2e113c51f4e4b83da1a6a724c1790856383e33683909b7b183c46b4a4988ae00ea16fc325064e00ec2dc845684b736f412d817905be34ac2ba856b0982126c14d842b0a7e2924724862119fe383c19a8e33827a38ca707c039006a383c2e18a09001d39260bc829b05be34ac29f85751b7a0d7c3c281ed1779292624d8271149218846464a4984e20d7c328874f0e8217ac3008a489b7b199c6de4dc38072358c6ba4dbd82f210ac6e142d584ee063212dc2d50cd6096a493c9db116d096e16f82d50c5a188414d832502f234ac260849b04b6199c16ac17905be0a6c69585750982126c215853f06be0e2c16a866d0ce2249c0c6827719a50b5616a866d124f1cf42f58651127e292216ac66d0ce20c9412dc25b05aa334a16fc1791642272216ac2df05aa0882273c60f12790b4e13182d28537139c14d862102f2249c2948694924f139c14d81790f12249c2b58b20924f05e4493857502f214fc729478989421e22493c1790a7e0d7c4828a1711591e2600584011c91139e3c4829b1b7a0dfc1bc8927027a05e41af8e510a7e)) (q (ReplayFast.packedGroup 6 0x1a545988da285ab0b541734da39176333e2c78c9b916a285445b4b2191a62c843074b3183820d3c1a98695094203cc29d8c9b1662199c1788da2966319bc33686670e3203740bc865106a612841af8daf00520dec3a48e4d199e00e400f858f0b8617542ec82bf191e21747468b31115a36fe4f088589b5f00340c6802b0442079401d85af0f41368e76188b89a7b00ec12b8ce899370704250834f01e6194429d80dd06a61a54333866f02f2326c178835f1d863b1435288f2993700340c68353069a326c015842706f61d247268ccf0e4208d411b82e70e72193a667c00d007607e40d682e70e7234ea64dc353199e094464d8220999f00ec674820d05ce1ce41388ccf1a7533a622787209987094c0cf824099370794674802a98a718ac3108740954709dc5514b3784ee3b1a278c90503f9115e44689f310c107f66d080bf1bd6314c4d284f08383079c0bc81c115be312c0fe8e7708ae09dc0fa897b8076038c1774457838207f430084570ce23a1a22bc1c103fa079c625860108ae05e433d83cf1c6a25ec39687390d2a1a5c21083090a6607b401584cd02220ba24bdc00f04f2039464b8e430e820c2409d84c71d2107f60e0860103ce05e40fe838d84ee2cda0fec4570382079c62586010c562b7c0bc81fd0d2a1084299838d0e720ba417782110056044401d813b1cb50e3664189ac83fb115c0e081e70c0233fc6aa41c188ae079c4bd81c10cda19bc1c68c150716366c64b80290322003c13b860503fa1d1448f874105ba37520fec45712f6079c0e0866d1cbe3054079866f192e07f4007838b0052064413b8d3d0b5e00e42138cc296fb372458586a70d492766477887b111e05fc516484d8e8a21320fec66d182a325c3a58da319ba07f472c41c192f6115c0f3817906be19444ec8d9b01c6039464d800f1b5e19c472f81c11b7e1cb46ec8e09161e22ac45b88b116fa22d26dfc19d0c0a09dc3a087451b6a34ec01d81ef1c460b9a0e0c19d04ee16bc01d8d3d03de07026d7c2771b3603741af867b070200ac0f482e705e20c047194c9b8e9638e24ecc97b08ae079c0bc835f0ca20e3c1c683091972009c01483cf07a619c464b80f30a6a01f40c88c9b001e2764552c2771a7927663028dc70b5e27646ec872d0c9e282c55282f102a60afc0638e2904c236bc5d388629b5f22dc6a4c93b116534f63028e0d034e00ea64dc74b0b7219524bdc45703ce18ac310862d12f6366c1c380e501ba00ac43587410c7f18fc00781e902e925ee334866b03ce115c31586210cce18b41af83891c7a009c2058c970a7603cc29a807d193621ac3a0863f12f61dcc16e8175001d25ee726886b0e82027431f86510a2a3ad4219800f0b5e05d448281d712f60afc5924c9b99a621ae13b800e8fcb0984448843510d51a960bf887e83830704120445789361a941c7802919720c246fd838d0e62079c33686710322326c3b987e51bb23ae4251800f1d6616bc22b47e589360e3c014838d0ce2064418484a303ce05e43f2800e99371a9424d838d0cda32e41848dfb0946079c0bc835f1936321c0074c9b89461cfc0078ebb1d66194424d8e6113b12ece479887f02ca23e24ecc9d91c9d1a96251800f1d92199c0f3849b0d4a0f3c71e85111d720e242058daf0c5a128c39f81790ca2321c3f28eb70b5e115c17381d7116a10cc28a8c9b176622ea64dc8b9193622da352c4a3001e3b2424d86690712109c71e866b0cce18b439f81e702f20d7c64387e51d421a924bdce8d1a7a23444bd88629a7b37ac64d86f111ae25ec4344c9b9562276c35181010e161a2c34682050be61efa352c49b090e19444828c3b19361a9437888d3164212ba352c77b1a9216b42cc88eb117e233443b89db0d46157c3524b219642234a22bc73f0e7614e422b82dd1b7d1f9639f87370e761f947298aa51a7a3832764c4a3001e1cc40f38773093619a41c484271c7a199c31684a30e7e1cec0bc8e531bb23ae475b85af0a720b740ba86411cc1394e39f87371ca60bbc29887929d8f07d41774cc3998619ea762cec311e6372447c4ec38eae3b064598ebf8d4e22d275ec55511a1276648289d90bda30ea75dc60501c63a9c177816d0c9d069601d81a51c19393e48288f31b96393a75cc0e30b6614e2729c2dd03de1e4c6ed8e529d6f33747594ea18c5618b45ce879f0c42079c64b85e11d4216bc66e8eb31d6b1d0431f800f1c1b383401d4eb38e6e1952331c66311dd170601c85c09ccb126c7378d9b14de304601b8de2964323f42aa88e894c31cfc29d80f314c1272629f835f15b5079e0f389c9182215d45904c119cca079c33389c90cd2272c2b5866b0a7e30147178899113e30444524eb19cfe1d624e4c1e70cd6199c4e488bb1086225a057c2a1015e0aa2757c4f51cd530ee47c88e718762342702c74f1c093ab642188a49d57210c4514ea980aa003a13ac2751b113a9e39b80f29d4b229c44f855511353a8e60288969d4316cc29c812d0bcd3a7e03c84cc9d3b01e46b24e7995c239e274dc599113d28e64808a39112537de0838a609b6f0ffc2d785349393079c310862b02f239943b989c91bee36dc74c810714c2334a74cc5370a7616e45374df7939205e44908cdd1bed3a5e166812501a5072e00e82c1039527260bc87370946272471cce390f25272639b89c890bf) (ReplayFast.packedGroup 6 0x2f4c2868c02993315ac63b4c938abe15744f54c678122003a629c69f15e930ee084853c98370bdc13182cc8f0316b43c04bd58d260bb25d3cd2b13a92df62028c9696430d740074b179c86250a1a9c3531c2d2c3e1808936961b0c8418f803a9393038c01d494d84f2329a2c6c0e512861fec174853d1a5618fc08a84230b1922f624d8d2b18cd0e6e1cd800e8cc7355431fc56d1bc118ae679818a8bb315ac264452d85fa306a273c2fd0eb10f4e3fd8d2a86a70fec00741fd87f600ea0bcc21b061501f60bc83d3185e01f20f3c4a10076038c29e407d80fa079c2ba842b06a60e44338856f03fa27221a9c07d03ce15d42b781fd0a7e0d7c4a641fd80fa079c2ba8937085614fc1af81fd061232641c88e4b0a5907f603e81e7126e0c042b7862b0cce1e8c5c441e780fa139c1a981e7121e10ac29f835f0ca217642b581fd0f0917661af83910a5b19b4724435380fa0f4c0bc85d9093634ac29685d909360f4c03e84e71a5614fc1af853d01ca18fc33183530ac5198e72587848c7f139c1af86511cee19bc4598b7d11691766273807d08560f4c29f835f061232641c8838f0cda12846498e470ae200ac7258e4489cf0f4c03e817909ce126c695837f03ce18fc296c52d0bb118fe03e84e706fe079c24d86211a5618b41e9853d01ca21ac31f8c5289cf199c33586690c420f4c03e842b0a7e0d7c71e8389094214f408484e70056392c723866313b6231446984fd11792b6e58b88ba934b007c72848bd91a637b42574851919a119c45e46638c1e23422ecc53d09e21fec13c8e2c8ba321e4460866311c9130643988d1086a233a25cc21104810f4e03e84b90982214429f835f1c9201f41e989370bb20d4c1a681790c5a17442dc85bb00761d2c3e6864f0ece08ec71945d18bb201f41e9856f09720d34006842b0a7e05e41af85d1129b19ac56d45d1926e14ac64087fb0a4e09c46c94527860225321e9c4b910a201f429f835f07a613044828e471642276c61d44c180fa10ac25c86671c1d0f4e1e988510b62368a1e9c07d085615c401583d304a2174c2e88720897321442ec807d0a7e0d7c1bf85750f0a214403e8575097217642b58d2b09820d4c1a6800d0016149c4d285b91cb2358c12887210f061aa6354874094370a6c45c46a98d5209ea4d2c37f1cc512e603e85750bb20dfc428853f06be1e140bc807d0a5634ac3fd82710aea17641bf856b098615dc25c837710a2002c1af86511606269472c825103ca04c412082eb03260bc4337801f13b202fc71a49a58bb205e403e852b1a561fec138842b19020d4c1a6800d134a00d43378bfc934b01f42b585751a56170c4d282170f4233a24d2c07d0aea05e42958d2b0aee17641bf842b05d60834674866f1b5d214648785d980fa05e40f3842b0bb237c41c745d98a5634ac2788c830ff513c613b81e905dd0f4e2d785b300750df64458555110d070675e88e6818f2c2c5c9887a80fb07041a784a10a6a07041a9834f0942002c1af807d018e14ec079869518be1dcc48f862b10a219b41bac8b3116a24ec45b40c782f2031c2d88e7d03820d3c1a986950cce0d7c32888b911663afc58588b4818f07041a7807d06a61a541af8651018e0dd470488b5161622ca1bac35f038201f4250834f01e60d4c34a853b00162c440638025069a19443378b0f06ea1e847158d3c86eb163c2d7803b161a0b563a786a883fb19bc6e840c78b1e199c33580c71af506fe44a8a1b10d1031e7568a151d5501f60e0834f094214ec06e82d500162cc403e837d06a61a54079834d001a05e41af80c70b7216c401d81bf0e963a1432781310cf6063411d823703560f3c1e9837509e237ac01541bf9cba31e2063c1c1069e128429d80dd05aa2cc41be83530d2a03cc1a6800d02f20d7c6a2802906ea26945ea82f1018e376439680dd0262002c03e867b0b8624142888d3b034606fc0fe40c785aa05e40e0800d069a0d4c1a786951a8a00a4250853b01ba0df41ba89a517aa0b74178835f1662371c33d800b00fa03cc2d7803b0342031c396864e818f19ec0d0876b1c9a17542ec8e29048209840e381c9174e031c73581fc9b9308ec32749a5838235141ba8029069e128429d80dd05aa0df45988dfb06a61a54079834d001a05e41af86510cde2f546e68e2b01ba04c4178801f001601f42508d3d0ec214447268da113b202fc4598dc91baa05fc4d288529bab05fc4394dcd98fa1e6c3968d3d0e4208dc3274bd58ee61cb43998bd50c9d35160e0834f094214ec06e82d516620df4079817900560e4418087710ee61ccc17381e5007616bc33687a29663247c1bd8d4486fb18ac1be8d450ee50b560e0834f06a61a54250853b01ba03cc1a68651166216e42d8803b1ac6375416a8dcd06ee38e633d84578e963a1216ac1c109420d3c29d80dd06a61a5459885b101e616e401d8d631baa0d34005817906be1944098866d0cde1d2c3278193047606ac6d082d50a22007c485807d017e2d0c22b8c3a85ab19b4337801f0f9a0d3c250853b01ba0d4c1af865106f600ac16a82f105b6334c4ec82bf098e12ec0638e359686115e5be845685ab0b546ac4dd586a60d34315862d06f20df401581e51baa334c3a5866b05b63634719c237044137ae17882209bab079431682510e4208843c182db18a52cc60e0834f06a6))) (q (q (ReplayFast.packedGroup 6 0x181413b8e0b12f53cee007839d16013ce61928c2e9e6f03745548153017d3cd61d0864496fb2e0c38f4ae995ce2ba45be4f3393321922798c035001e09e476b4f2f95e600ea796c42b072137c66f884d89e5711543224f059e0a2342794cded09b13b5e76b82ee9e4f08dc3234f2591ae23fc47d88f513de2322791c23b0c8d3c8644688db10c13c7e44a88db10d13c761b58f1b82fe21c259cc8b31672031a78cc1ed0d961a5a785cca11e153c5e46286f111852ede5db88f49e2b003c200884e88470394211894295cf009c5734f1387fe255a504ca090a713c462288a0a941309dc2bc89371a8e07a60f482ec8847108c5044f0f9332191a2c6ce170b193c363788b529e0b239c47b8f0511dd245e1d089169e172eec4614f09807200dc25081fd0a693c1e130888c92f7191c0d3816d12f53c1627b88c29dcb0e741bc883e9c5b11443224d918bf236447728e15128614dc29a80dd1c5a24c268fc3831a8d0e261c48e211a3d3c0e22883d49e033b7c173494d8426253277fc3f508613bf670b894d10d53bee2fe85ff001d36fe6df8884934709e44d14ef98e721cd40f989a09def095c106821705cd3bd610e818e9de7383c0154931944e24c43184a278c6e087431842af855e289a0cfc253033e074a778c73d055133862ff8ce09c2f385c1764a65910a216443788b304c22992777c8d510ce23cc43f82b5118d3bb612981d29dd7239447488bf13de239a677c53d19de14da260c4c111a5322e138831f19153ba63b984311a8d223e446888f0d422242773c3f51a8d3b962bd893706c63b8e0c486329dc3086c0c84edf843e0c2a76ec3ff1d9b385429d4cc986463322506ca0d007525463778ecd12a13b6e36c8a968dd7009c01286ea9db318e403e86329a6f1a7470a8d369daf1fec0fc4ec78b760c9c3c74e53828a1732587c76b161e1db2506c32714193096729827901ca3092506c0e3166e00d42dd8a0d0802079a729c1f31ca6181c200869c9d231dfc186838c9d1714a449b8763167539b63668bb118b61a5a732c429090125f6274897c90bf126c42f42fb85f20bea730c0191d1503ae00480ea994f1d146534e078aea39826adc5c700c92b3609e8acc9a73122c6ad4a0b8e9e282a222c4ef0889217e70384c88b1b03942c644eb89d6217a075cd3901d501263bb8048994f15d46534e1f806a387a730ce6d0f7538163a28e049bcb18146f24acd806a2b32232c4e508c921d63a18874974717ec5d14c3b8b7230ea71bc7951cc10e6e70a839a8987130c7324e0d893e3a420d2c273034937de13b8e0c9b2300346c84d9d8ca636725cac541172934be3368d2e87571d1c1d54cff8a1633fa665c577199537660128dd88f131e241884d35827a38da682c49f1a69282e3028a0a968b17e4682442f885e2d1268dc49b1a352fee15b8bfa965318245944d558bfe3b1a3ddc5750f7510362068d549a1f11541d1490d8e9e2432630c0391a1d0fa620683e885eb17e417a4b898e862e2216dc2db1bed0d3e1a78c609707087c5c14ed580de155c5d04bb18d9a1d0c5d84ed38082078268cc5fb0d9a34643184ed1884a1ba24fdc49513f53b3e2158630989b36cc3c942b5856a313250eca1d10cd3b3621786ee883f112c20f847e9d9723bc56b88e49d93059c00743138626226a198c49b0aea1d141984d238a6a348c29e4ec78e861b8c0c3863893d327a44394ec58e860d8c3b9863904360c1275fc02708093af64a088629d7722dc50888b29d73228450888a49d6f279c4564eb5951e1dca6d9c0371b653ace1958792994f329c3dd4dcd882e3732756c69f1ca13a162fd8e8497471d1c2bb8d2b11962e8c10786969d0f0ffc41e4cf396aa229a4eaccf313a9304e6098e86943b287446a4ea580f2144a506c327001e128c5064ea18db61b9c06e8ba68847108c29e4e8d93aa2f4c09a8de29d0f27546f18bd29d0b1a5c62d863898770ffc73c8c3b1241355e1ff8d569c9f1e543638e4f0f1539e65658ae09cef0c343c84e6b8a6610c2731c3230e9a1e321e9c52b07a530de3a68c369cc325243a6803700720cb43c84e5d85363a946e58af50d4e239c5e888d09ca70c941c6800e98571d346154e5195ea225a727c72d1c9e24dc5014e4f804a1cd43968d270422281a41fc4a1107d34de3c38d370a79332e03c8cca9c9739bc5e94e478f461dba665c49b199533fe03c84d69237246c44b46d58daa33fa6abc83d1aad391614086189c87008c41b85649c6b07d40ba4e3394da1daa6b8cacb1ae138ae13b82ec9c5308d43904d018e66340406e8e17847a0ba2707c1e505cd37ee2ba874513a633043b586df14da041c6cd8bd29be312244434deb82ee0a326eccacb167527de4fb872a8f77126c6ec40138f76004a6f0c263113d37663a284c89bab12543954cc984e633226e8c75515ea3a926b8c6091cf10ede3038d708027004c1db4cfd8c0e100441e458d84f2163467e803a871b18241c64a0d84f21632235c023125a20bc489846b1419355e6958d56845f1b241fc8477070215cc2184229905611aa113c2290efa089c11781b0907f181c41f4dcd883618526e3c4190ea932962ac8ca49b5f047c2e745d9893614242ec4d638abe358a6d1c55f09d2358e5cb875886db0db435d86149aab10fc1f44d458f361dc269ec12d02060542679c4c9194f) (ReplayFast.packedGroup 6 0x1e4a1bac74b006a304c16fc78b0e8a1e920b2c37502ca199c31b416586ea1c5c50983750b7616e416f803b0b621c5c636874b1bfe079c05e8f5907461cbc324823702ca0e2c63484270e3d02f600f849b0016180c79e8b010c8e39bc29d834d0356132c0738da1057e144c08180bc85bf0dd438b8a130b7216ec01d871905be31a403e42df8e9616e42dd8dff0e32003c1d185b106ea1c5c0f382df0e5e29ac42f42df8cde0b7a38cc3750e2e16ec0f3800b0e32356603e8d9b0dda039a38cc5b106ea180c005866f0e9616e42dd8dff03ce126c38c8c2b0f1a2c0c11f864f06aa39bc29d84cb01ce144c08189a48e33180c33787170b76126c38c8787193e0b7e16a88b9053639443a982df13b1327e00583550c8214ec12080e7004a07ea38bc7951bf50dd62d8858f0e2e18dc1ba853f0aea327a636c74b0342191c7a686488c6f1d2c2dc85bb1bfe17e431b837f1eb10dd638b85b10e9616e42dd8d590c060e8c1ba8649133231b21bac5b103ce381c28985b91ab2180c3a585bb1bfe003c03a8f6506be0dd26acc71703ce1d2c24d8f590c8a396479e834d1cde191c7b284d1034238246abcddd1c120dcc69acaf5114633b475c4cdd95ea227a1b9c3731bae23e238bc58f0b621c5c29f857503ce31e65148c78993f38243aa8c7991fa23ac51788c68e2f16e42dd803b0e9616e42dd8dff0b62079c38b872f0c0617e479f885f001e29ae64f8bd28e2f1d2c2dc85bb1bfe079c24d8a6b0e8e1d0463c83a30e2e195263cc74709360dfc23e8bd305aa0d547374a6b83ce29ac5f8ce09159f394445c4a6b8e9616e42dd8dff03ce126c3a28c3f05b20b5423e800f0e2f014c02d8e9888fb002c13d42d98936343c1a683551cde3d920f3c1e70c02309472c8d571c0230ba0f3c74b03ce11f433387171e721e4c52e878b064e0b64509c53f1435245e301891700750b6624d85350a6e250c06e82d905c607f401d800f08a20fc46bc802b1d92356238bc1e708fa1d2c24d85b90b7637fc38b8d2b0a52284c01d83d3864a0f4c0074a138c0634d472c87cd03ca0944388824100fa19041ae47178e9616ec2dc8dff08fa1c5c01d8563001e09e40728c971c2e272657384048e2f11f40f3866f0e96126c3018d351cb21f3438c87110e2e01f44e48733142614cc1aa8dc905dd284e03e860306ba14ec218864101ba2b3c01549c98936180c726874104be0b9429983550c9e08ec17582f116822fd2172c60306ba14ec32082e50481158e3a28c7888fb1d2c24d8cdd08fa1d1c2fc8ce10ac615d42b58a6a8ac71d2c24d874104f23ce429b8353139111f666e81e7093611f403e8c1514261b9223ec1e70cf6337479c849b08fa15ac4b885351286038c06e85630e5e2f4c264850b00f5158e0fe874b001e37fc0ce8bf088fb33743a5847d0ac621ae2ba8a6a8ac733743a5849b128629ac3a2886b0ac6334a23eccdd1e721d2c24d8603122e00ec76380e308fa14da66ec5b90b7600ec3a58cdd0bf2126c3a3874104f216c42dd85b91bfe120c19287cd001e11f41bf8bd30992144c03c87a506c61dcc7738ee899bb16e40f3867b1eba337479f84571cb13d762dd85b91eba00ea7b4c22512553d760f3867b0e9616ec2dc8dff0b62126c19287cd034211f47ae83a3001e193c072872f1d32327c2644f5d8b62126c19287cd08fa079c33d81a1090619443a5860308ae0d5429d87a50e8a30fc77482e50d3e09045bec243116e22c44fe88aa88fb15d43d241e78e96126c23e84c5182a079c2dc85bb1e5e38843228b01192a003c0728d1a898b1d1c2fc837f19c2320c3a041e79e72397c60a8f3503cd11f63a5849b08fa3ce461b8b7d14ba1e2c3c98799064e00ec79a8f5d1a5613144a6874719c13d7629a89431ea5131601d830d093614fc2bb8d2b02a62534004860504ee02743a08647098a06744d28f2104b622e24a6c00f01ca14f422584510c9206b412a871f043e253279ac74b0c063cd25bec47d16fa3ce424d856b12e214d44a180e300763d4e3a58f5296fb11f479c874b09362df42ba85370a6a250c071803b1ea738b4302835296fb370423ec74b0b7216ec2d8897b0c6e3d747a9803b0f2a1e1c5be847d02c93b7e0d580ae88fb1cbc3998f231e4e0bbc17380dd1dbe2b9c23e871e82cb126c5e984c90a2601d40078603173e059445988b50d4e22e20b2c8b3116a05944374f678cb2196c4384b7d9a5615cc29581e504a211f45be82ea8c6f1d2c3a385f9144e18dc0c58e591ec706846c54f5d9eba3d8c3dd4f65893615d43a284d09ec716c42898f5d0e8a15d43a585b90b7625ec2d8849b09a201d4241874b0076003c3018f3d0c8e3ba40d0869f1bba3d8645988b5086a21ba7afc8c1145e23927aec74b0b7216ec2d887a51ea52bee57d88829eb70e741ea4f598b7233527abc05304f53d560d0864887a709e41e94f5394e600ea7a8c793026a33bc29e8f4f86aa2c027a6c6030745043e0878c8e9e970ca47334f49986a0aa27a3c27107a5252e139894a9e8b126c2dc83ff1aae14f43038e18821f054c085810f09992c1e005800d04f62c1a41bc49b106d3d0e03a84ce906f39bc26647df8fbe20da7a0cc150d323054311869c9d7f126c2688e6f00f60d6c75f4f3f8c4601f274cc49b1d322f4a79ec3550c8936fe6df88ac9bff00346ff803a92f7)) (q (ReplayFast.packedGroup 6 0x1434601853b117a241a163c2c71281241e3a586691c0d22f602a8747017a0e142dd8d990f06051633489c7168a059c33485f9168a352c0d08b4e8287172c2e6814502862cd23c2c7ad12ba0fa2278c53f0f0912062958d2b09e20f4a02ac0550aea1b942dc8573090234ac29f85bb0b1e02f42538ce50012002c01d83d3137e01f41af88bd15f2241c588824f034200640e981cf055605dc6e289631b6922f63a5803d1aae0d7c70483a514e222f40d086470bd62fc44a349bf9a6a138c4df8af89a6b1d2c01e8d351aaf1e946154d359c120e942538a71117a19c40d086470bd6251c3aa8dd699cb16ec2dc803b00aa15d467280bc939f1d2c33f89ce99cb14fc70488bd19bb1d2c0c64c238cfe08da588ce091bba28c45d949bf9c1222f400c867107b922f63aa8bb280ab16ec2dc805500750f4620b84110b95063633881a1137e3cea02ac8bd0b76163c05e83a5094e0f44397872d0e661d140c6803d18460d7c2618d9b01b6015466e8e6116220ca470f4b1195f22c4266ece091a6a36d2611c18d007a002c00483d1117a163c05e849b18ca2be43a2872d0e5e0e942538b1106523a0c0d582d51626191c1e384ca9623382458886511bae191c0d08d34962329c470489470e4a23e426c839308ae34d247cc8f90bda23ca4a3c9471b0a105c2088a29160b172c475418d87a21d1445e85bb017a06341bb8d59001e0886396872f139d06361e8818d160a08844f9c3291d0508860c68af9117a0f4405e82210e8a382439785bb0b7202f4242840506aa115c6ab44858e5a1cbc24d8e6f099608dc0078655034e0dce1e38646846f0e741ae42218b1e126c013840b162214ec1fa8485001d06361e887330e5a22f42dc80bd093614342658e6f00f206341948ede831b339428687451c121b94396872f13e61014015800d06aa0f5c00c818d1bba193c11b823b0442388c1b949f38e8a3824396872f0b1e102c1fa800f034e191c3388ddd090a0dcc2778cdc890b1d143968b2b0726129c6118a710e5a1cbc1d281a70c8e19446ea8d8487a322f405e849b1d7e3414242835f0702130c6cd84cd00b6036c1e783bb07a200ac4f98e131ba7374c4a34e138bd6334a6e9ce0917e3375c57a8dc493e730d424d89f30e9a0ca41518e1f058527ce15982c11b8a22cc4f98bf10bd630fe3a58c3e93e71a7c44787730ed60bc410b821b04221e1c116824103aa064c4f9885297e31854329864903423772242c00b0b72126c5e98e6f080a10942428bf09b0b38244a3872b067e0dbc40a88191b0a28a47098cdd0ab60bf43e14d859ba636144794ebf917a02f424d8ebf06ee130c00784cd0776379275fc5b9017a3b1c45e849b09922f4c2868e6f1d7e10141aa800d0d531d2c3544ec7804e0e0458748bd8b7616e445e803a9d7319fc6694d018e6634047794c6580ea14342654b0f893613246328bd2917b22f41928e7c917b3b1c19280bd0e8a2c3c3b9878305e2351c1808303070222f475c8f65001209e468289a300c22c4c0c7881304760aa415982c1116a22cc76487e58fca0a1a764c67103993b1e3728a8f064a16ec2dc80bd1d723b1c2028d47192e217c0074ec789360e042128ca70a753ae63a2800b06ee22f465385269d3339440f34cd7862214d429b83f901ae2b2c66b4e8d84aa1c7a73cc3ff12ae3d12607c49b181d0b7e39682de9cd71a64106871e9cbf309472c4e398bce142c69e4de79356225a6bcc72d126130ee2ff81870c652e9e1b1802b0ee6086c3194ba38e3e2c8634f8ace95fb16e42dd885f0e660c9470b80e50e661cbc174853316412b8e12a81d510d7087438f485f84ee00ec0f78e0b05cd1ef60bb8a2c8c6f1dac3b78a8f0f790b6673582e883d71d14426876e83cf23cc58f887e82cb038467740bd8936059405e856b0b6225c44908311185e04d41d18ae2817b0594300874b017a07ac0f3857717460dd473c8e2105b1079e0b281e703d630bc3c487470c021d2c24d89211d1a0e8c16cca6b0c8907ae0b2849b0e8e24fc300874b0b7216ec423863715fa0e8c32a8a6b00a62f4a05ec1650c02079c3a5849b017a30bc3c587891cbe0b6461d83a318ae19144cc823f0cde1c4409a832b0d2e2e9c0f581ac85b330bc3a5837505b235e21bac74b10d50b66617849b124214dc1ba8135007502f60b2860103ce1d2c2dc85bb1cb2211c16c8b9f0e3202f47ac47198c021c6420083a318ae266411d87cd0e221a5a38cc6010d3a2c2411e87cc85b31d2c2dc85bb1bfe059430088471cb2079c24d829d07460b6400584011e2a14ec0138b10853b1d2c71c864482cb079c3a5849b02ca1c6442f87470bf21d043a587931826191c14e8de69c0f17e47168a6f0c621bac4984dfb8cbe23026f3c74b0f2631346f386031e1d379e3a58793065a313411f83a30c91304e3a58c129af3126c29a8e8d1af21cbc7164dd791fa194c4794d79893614dc74681350e5e3c3a609c0371ea12ff65a182868e33059442f86671bce217c535874b0e8e05940f3871894d7189c03e485f82ca079c3a5885f0e2e1e4c5098a6a96031d2c01b8135065633bc29e800d0c060d545fe4a6b861a1c5c24d85370192286c56788b90ea626ac45089f91145217e0b28de702ca079c42f83311c122b3c198c7970661217e0b28dc10936059429a8c1503ce1d2c3a287199d1a) (ReplayFast.packedGroup 6 0x3a844cf41cd817a014402782cb186e096c2b980550e2e0ab41608d2b0a7e19b401d847106b6095438f821d039a064c163435b80360e7c1ec433183f21eda165c0bd00a219b4027805505be1cb4397849b0a6e038c4dd42c785361a1a12dc055009e02f4028866d093614341658573058e0ab412d42c788460394163853c84b7013c02880bd0cda015428682cb186e15dc29f871704b50ab6071832719021e4a12dc50d02a600ec23883dd0032096c15f8061013a030212dc8b304b61a9443f82ad11250b2e24d85350a6e038c01d82c788e23c0a02ac0510e2e02f402a853f1a56275450d4055809e014401a80bd05be1cbc3968d2f0f25013e02a80510e2e013c29f80bd070a286a0a8c1a1017300640e7405580a216e42dd8055007602f402783811b36036c01582510e2e0b1c33680b90e5e1cb458e83b9174502e602885b90b76015401d80bd009e0e046cd80db0056094402d82c70e2e0e145c6849b106e384c1e583cf16661c8c34f82130f0e09040d08e98809f126c05e8055009e1d1c05c8af900a219cc2dc85bb0076002c004858f0e2e054429f85771a560f4c37382510e3e11647588b0482a3014405e86730e8e002c004849b058e2f4c03b8e6f0dce101431a802908ee35840c5404f80a2013c29f807b8e2e286a027c5b900aa16ec01d82c7093602f4632800b0012013c397872d0e6601ec0a88c3516260dcc26541518652054203dc5b900aa16ec01d82c7009e1cb4397849b017a31940288717138619b458e8f27032612fc34380611ca2132c34f83c10e3d013e24d80bd00aa31942dc85bb0076014438b8bd3009e014c73783df00f61d347a542c78016014438b80e5192e09e419289c905d101ee45982b3116a22e444b86a70bda27e4347888510b20b2c16340558b7616e401d80bd00aa0e1402887171426015405e8377001e01441c287170b7601ec6ac89ce80f7366c02885bb0b721c5c42f80dd02f22a9202ac5bb0b7200ec24d80bd00a20154294867f00f5015602880bd01c201520a8c46f13b90386396872f138619b40d38f3a80f708dc4e181a7001d01562dc80bd093613245878ec717a6143463581050a761014006835b06aa1aa405e80511c2e1ce458e405180aa126c03d85b10ad614d41fc80bd184e25c4490850902a2014407084d709961cbc39684fb0f25054602a807b0b6225c405e8c270662126c2b589210622054401d8df5185d054601a8151001e1824278407b80f61bbc05e8381070a015424d874b06ea30bc30089211bea13ea377c8bd017a01ec1c0838500aa126c2dc85bb00763094423872f0e5a1ccc3a284c7109e14cc02f807f09f6251c3778219042609040c981a103562d044a849c18cb621f24a8ca71052e2bec449494780fa3c8c34b44fb93323c3c27d864e908f015445e807b017a126c3a58601127e211c02984cd07760f3c32248bd917a01ec05e838106ee0e1402a849b0e960dd46178601124237d478784fb0ca922f603d8867817a0ddc3ddc5bb0b721d2c32a8e59001e0ef44e746e59cf2283205cc50d1e8501ee03d837501711a1e4338aaf112517de01b83ff19cd176616081cc82a300d461280e6817302f424d88bd00f702e403d85291a56054402a8e5916422cea278c027004a213c37784011d1d121633b85f689032bd4441446f8652361a03dc49b017a01543008e59090a1d2c0a880b90b7616e42378747090213c429983730996018403d804f13e612fe5388909112e1a1c45c407b80f6003c01289511cf50dce39984bf0bb2017c58d82d503560dca2ecc655001e0f1c11044f18c02126c737869d099608ec79186711521121600584011845120624d850d18ca132c242807908020fe4007802b1aa239ec10e8cf088df0154300874b017a126c2648bd3127e051473780530802003c66e816f152105462dd85b900aa043e612803a817316ec2dc8055017a126c2ba87bb1eca397c73784010e8a1d2c49f8053001e00ec32a83c7139d015605e849b00aa15ac2d8850912e2309c19885350dca043c537807d006e11bc22885e307b6040c0a880b909ae1cbc3968e2c821f126c02a85b10ad602f44b885090bb2132c396810f07af12046f1410f817a01542b585b10a12126c29a84cb12e21764601810f0e5a038c690803a821f11bc22885e301720f5a02ac0bd128e0e141af89c109e2126c02a8535128e29bc22880bd13820e14372807d06be043c3a586450bd6374a4e0c947093601542ba853514de02f408784c317d60f3c1dd853701921d141c2835f0e9619243c98c4d061a068c6e28b390d3e1dcc13189c093ab1d1c4dfc6690bf2289a4aec45106aa33ba4a3c9470aea01546e04947817a015424d88bd8a6e329c6e04481826a1e4a16fc49b13a9050e1928e0e821f01541ba805505be126c02a853701ba14d44a180bd161e386c53784511bc9015645e8d2b03fe15d429f85bb0b72163c087805515f200ec1118a2911fa23ac0a1886680ab02f402a849b0a1a3452087c8bd1a5602f402a83850e8e16ec2dc849b021e00ec19281e513462bdc2948d2b017a0e143a383251df6120451383c716e5043e45e810f06463d1a087c8bd00aa16ec2dc803b017a0e143a3849b0a1a133c03a85290b760c9477d84811abe2dcc33b83c9057e043a483c5f919a522f602a8747017a0e145e9849b17ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c004800b01ca18f46c48e1705e2276202ac0b10eba1d8416c8054821f0c9403e8eb91c26268c64b81d707be039e34787070d2102f603e873d04f209dc007839d1846193c29983f50476351c175405b91ce239421a887680a3014402785b90b1e016c29f80bd18f217e42dc874b0b7637fc70a804f126e15ec2bc81310e861d0407385f918da0e245a740e7809e1d0c2dd85f90dc614442c78a6b0cd618e400f821b107608545c48787048206ac15f81bc817b02f43288c6d138902f64828e49017a172c46f80e703923d7c0e385ed021d072646283a91e51071e3508f5e821f043c091c8c50f5223c2087cf5f12fa185a073c85111a5016e028804f0b1e016c45c88b118f22b3c3a98ab280b716e43a585bb1bfe3854028810f00b61e1c11f80e70cd617e43a18b891b1a1d0416d83a306aa14ea073c5b90e9616ec6ff8e150c6e1cbc14e83a306aa002c29d80e718be2a3c3b8410f8b721d2c2dd8dff18da043c2fc87430c8a38845a7410f8b7231b400f874b0b7637fc70a8051009e14442c7810f02461cbc3238f590356002c04e82bf1bde36fa091c01f0a221d0430183a30c9206ac15f8123037b323c6df412382a6043475a410f8b721d2c2dd8dff1c2a1cf40878f59035611f202dc5b90e9616ec6ff8e1500a2048c535866b0bf21d0c7628741004e00940fd825d048206ac13d800b00b62802091c5b90e9616ec6ff8e1500a2013c482858f0cf6068408781bd038e1cbc32783930746327c0918f0511661a8479441c783421d0433f86030ee629f4202853b01b60c1412784b8837b19ec0d0869f024609040a1c21303f5048e3288b7c821f1cf4399864f07460d54005853b14c2317c75a40518e960c943c687a500a202c649b852b0a4d01f639f853112a63852028c051064a16e403e800b13460e8c11d864880fb16e42dd8dff1c2a0144636801f009e14442c7800f0cfe191c79e81ab0a76027479b8dbe80f727bc78d8a1080a30c9473e874b0b7616e46ff83250f1a1d443288483009e16e42c785151c2a014403e80550052102c2188eff07be14cc1d1800f195e09e40eb88130476385c17887610e8217ac2fc8d8d031e09e403d82a900fe2884456407b817a00f40e58909013e01ec058806100be01fc51080ff00e21f7c2b340b1821e155c0588287051a3c1c1b38614821f32f444340bd9dd6233203dc909120a01ec030805f00fe02f42e588df0d1e1a4438388b6817b2884466407b80f6172c46f868f016332f4447407b940a233202acd471a021dca028c3250f1a1d9402880e515810146192878d0eba1d9470a804f001e01541b180510052149c10c8143072214cc1724055864a2a3c06e861f0a760bac1aa8dc880a31a7c328804f0a220c9448285bb0b1e0d8c015867b1da210b433f8e4d1d720d7404e82e50726090c0e381c91bde37c4794870f10a2014423389e110b5014645f88e506d613aa027c0bd00a2013c2d887991931013e0878d2b00a2013c2bb8acb175e33f4058807b017a19b409181bd001e1d2c6178601136204bc1958ceb13861a5c0d68c5b041a1c7c1e281d5058201d402a41bd809e02f4028866d0162043c6958577159600ec23883ff1cd5055630089ba8247014438b86e4821f126c0278921016201ec0288cd7007503864f28882816302f4028807b009e19b401a80390e9630bc3008f0e80f7013c0288e5900f634ac2948dd880f7014405e866d009e08bc058810f00f6332c3968cf50f1901ee028804f017a08bc33680b1021e1c5c03d830701c20ddc2dd81550379043e565802b04a21c72058c0510e2e01ec18380bd01c20ddc2dd85b9009e08bc087872f098e073405881550246045c00785330167354434e40b1809e043c39780e10f06251c028804f017a08bc087872f039a00940b280e1098e12ec3c3871700f60c1c1c2866d0936219c00480db024638340c7853b00fe02c405980910d2607544848241032625420e6cacb1d29059638a82350d2d043e2dd80bd00a2013c070837702ca055438b807b060e043c0dec1230f75043e05e8051009e08bc08741659a0a332c6b8800e81c316ec2dc8051009e038469585291bb200ea070c5bb0b7200ec02880bd009e08bc070810f959600ac3008e8881c316ec027810f02aa014405e871700f60c1c0b280e10247036c0914165809e01ec05e80510cda126c2688e6f00ee10044e7800e821f014405e849b0a1a1324265872f00f22b2c7448da680f716ec2dc810f009d015600c8c62809f0154027853f017a0e1403d404f82ca014438b804f093614dc06481bd0e9a1e4c1868de7117106f6027849b00aa14d453781651b6630ba0b2c0bd00aa0e041bb8051009e19b40b28d2b055a30bc1928c3700a202f424d874b137600ec302894c82cb013c05e805500a219b424d853512863d4c537405580aa013c05e80510cda126c0de85771a5607343a386e71876289c31a85fd042a003c0b284710e3d05960b2803a839b06f429f807b80f601420e2c95d0a7906f6163849b009e14dc05e80510cda073429a82df0e5a096c61a87470e661c5c02a8793065607f40de803b08e20fc4228802b07b2006c12a8ba2837b009c01286ed080a11c4228871f07b2071412b81bd05490b1e05e849b009e14dc0e682df0e5a015446e879284b714341eb84ca839b013c0e68051017a) (ReplayFast.packedGroup 6 0xcb40978ceb0f120c340278905110a18043a58119116222cc44b8909132226cc134848913220a544a0819301122164327839307460f1c1e48b230ce202fc2cb886f00c206540cb8b8b09650a76028805300fa09ee3a58c2f0c020c9c3c5803b07fe3c4c7438d3684b71f0c4f587af04b6022424c427991f21caa127c0d305a1014e073824f00a636e4758405380a622e2127c24f00a609e445a80e70e9601443c9830d116222e44428d29116607240c98909195909e602987a500a228fa13ac33b0965093e0288c368183083c0fc405380a2297402988b680f705dc76c4053818201ec028804f120a01f445688b1116a225c029824110de098c3a589e70bea2e1c7598ed50cc21d2c01d84331a9622ac233824f1772097637a8b64849f166c510811d0b9d014e02988ac84831d2c0e1c1a31b150306484805100fa01ec3a58c4d018200ec1278885048226440c981c284b71f2c3d380890885093e03d889683871d2c08584a1038509063a58b9083871d2c03e80510f26362c58040c180f6014452e804f0182234c45288f71122070c47840c180f603020e1c48904d22d8a0c6c8b500a722cc02988968183013c3a5807d00a21e4c19680c11ec21d2c3388c130e76296470a40c1915a063445a407b80a230dc028874b00fa013c0fe830d064e01ec6a580c1038508be32f866110e1070e15f801f0a22221446d8a6310b201fc5928c8f1bde01cc0a940c18e8619ac6c8407b80a2297445b805103fa01ec03e88b3061a380445a89090e961e2c350893b06be03042f684a3128609e407287670a7a0bb41ef81d70d1d03061cf874b018218143278193195a2212060cd69073501ee060805114ba013c456824f009e01f402881fd061a0c9c456803b045e054c28881c3003e0afc647807a845f03742bd89431ea614e203dc8b500f63c820e1c04f14ba1d2c0e182231c2a08ba111c60514b1070e193803b1e6a1d2c0728223001e1cec52c40c180a2297433d804f0a2207f4193830d0e9601f4456824f04821cec39f84a1094600ec04e800f033a193c1c984511412037455482e302a605d40bb81c301823c145088f20849f23dc44888f1048717b46374241809e01f40288a5d03fa22b433d8223045f14dc29f8e4911660dac4554223864e03941708e0b0e961e2c111800f0c0a06743278cd308a21d7c29a4223809e3c24796891683fb1d2c0288792839b072c4e088f08397198428c41bd837a23c432c88c4839317e468341c79136227c45084f7113106f63298dfa831b22ac4f788b2828b29bc498414392b6062401541418b36195a098c48900a904863c887930e6a1cdc48c407d809e24141118035007201443a58c2f1e720ca411f80e70912043c08588b31162225c442826900fa0e4c26c81210b36165c044828280fb1d2c03e410f8016180c32784a106aa339a085c5f91a9901f672a872a80a3014472c405384c62daa028c04f120a014c028807d0726163c59180e680fb18043a585bb0b7226c458e871880a7014402789050b1e014c3d287cd047e315c1c9807c80a7039c45b8051009e24142c78053047e25a462b4053809e24143e680511d1618043a58c25044616ec2dc858f14422c8c1c98b2b18ae0b5422b8e150476349c34b869d01de1d743b284010a661d0432a8b4100a622c408b81410b9e225c442886f011606dc59a40e7809e22b202acb55112d014602880550cce1d2c2fc8645009e0e4c482858f00fb2c8c456405791a2233c4fc88d480ab1d2c02885bb0b72013c02a866d15e63cec005805700fa039c0d5832904e9039e456874b14e2039c08588e517a21224479872b188e17ac697410b96d622d2073ca71115a228c5b588a080fb1d2c5798253034202f403e8151039e3b2416083c50652330c0a1871e80fb2aac0c78241043a1e1c38e40578016013c19280e504f2311c5748e1680ab013c3a580510b7616e46ff8e1500ae0154456807d0652311c2448e5d018723e4679407d809e22b453888b516d622ca02ac74b064a311c3a4805504e206ac72686031b11015645682bf14ca007c2888c8f02a6040c085810d164a015417440578cde31b202ac0571605014602a874b00a2013c2dd85b90b1e01f43348b450bf226640d581a1034e19143e682bf1c2a3cec3d28743028a1d041df83bb00a6015c0618dbe80fb01f46f688f711e202c662788a480fb163c48288ad116a043c45985ed142210d44f48cec80ab1d2c02883250f1a1e9402a832500fa1d2c2dc86690e8625ec79d8279120d0156192874b00a2013c48285b90b1e0154328897b1e76268c11d864907263ca43298b23119d015645b804f120a0c943a5878d0f4a01440588055116902f63388f5480ab013c2c780e7064a1d2c2dc805512f63cec4d1823b12d2192202acd490ce2013c2c780e7064a01f43a5878d06be12b405e80551d72334c004800b01ca18f46c48e1705e22d0c5fe87e51e0d0156192807d0ec201541e18afc821f122433881a109b20e4c32440e78e960e9446888cf0bda24ec21a8dcd142205ec5d4887306de063467b88148163013c2c78905064a1d2c3c687a5016201442dc810f12f63cec4d18c9703ae3c8c11d83df0bd619241c98b23119a234407385ca821f01443a583250f1a1e9402789051c920d7c05e858f016201f4338805b0b96116402a8eb919a6)) (q (ReplayFast.packedGroup 6 0x28d476e85c285d70bc434f82eb05d21a4c39f8a350a750fbe2008693190a261417741138d9a22e2072c8cb01ba1b3434f80e50bb20bc43ab88b881cb232c06e85f7190a1b443668e4101ca003c5c1811309461632072ce411c2a0ffc29e810901ca00ac1f7800e8fbf122427489828f770bc46f547b786f23d6a2dcc601107a16e23c8c5e50bd216d423f4787827a3c3a3c1c2ed1c2e07e23c0cd43150a1b8c63d476791ca239c35088e88ec317fc6c743e587ca35023afc601047a0b54663869c86eb214c1b58374816b02d414f43138626235a3aec9d30afe38cc22147199496311c6158d828e2f17b403288a28e2b098c43647118f1a04f43c54095812a003a215c42b05e519ce3398eda8e0f01fc51b46ef94f60ccc2f1803708fd1b962bf8d448d97180464646c9827a0b8a360c5f914851ad63718a828d670ee46d646a98b6a16dc01d46919dfa385c0b98c828cff115409d803a8123068c3378a931aba04e4692867f0c0a192404886911ace0074571818f03a11a460d1866f0c9234c401d8253033e3b241e28ef50e3d1a1e15e8d7c8cf71d1463e46638e862fda25dc03709750d963d583651259109634b869d084a100a18fc31f1859195e03c81150999195648e8d5c8c3f2ffc174433585da0b9c09a8334855f098415745f7894225ca2ecc1f51c5516fe24f849d001e1cc439d8485870a12121eac39d06ee0f522ddc57d1ad516e6300832918ad16c630084251a2619120ddc6450376193a2cdc75511c1165e1868f1e8b0b0f1c78f457381ae14ea2b3c6c90781155e3a781a30cde18ea269cb2d0f02244a265c4cb0e62134a299c39f163911763008b26817302e42ec42258a122f92041c2690e121c2c22e8225061e020c48943db8a1e00641ed453182ce06b2295c50b088514a60bd800118a20a1407e8b5e8a4f22ec246c04f115d09d63d5848d04e9146602785190d2e1a5468b80291a25146602786cf0da2344c68b869c8a2334ac72544ff8ef608cc3bf44fb89de173227bc677183913c601d85b50f1513ae1ad83630b0a0c0c3b744d78bf61b341798631085710ac43a44c79b661e3225fc42d099112ee01c833489731324266842d1205115e3a28456895b1ab43aa425987a212ba10cc21904b10d762f6835c893312442d18b4709b20d0c1f5448392461dca23ec54117410f6e23d867907b511de2bf8cc088df01e40a780be88af32a42bf821f0ee9110e3a2857f099910d636b8a02886714242bf8be48847124c60343f18c023c621b8c50b06a501ae03584b086a71d1c5ef433b891630cc3aa84af041603f420c89eb0046206c42283f106e209fc19d83530e550dc6001804306e10fc624584af06c20cee257841912720cec3d340ab8006010469c80ab07b310fc1f543d78b32164444a804f11110f4e0ed82cc879734c401d43c998160ea602783a8853b0a7445a43c795b6225a1e1c8c706d623ca1e0c4790e350ea62448a9a873722e42a588ac82a71fec64482e8825b043409681528723351c64282e883d309dc0f443898d661ad21bac06d09fe12ca1b9c5471ca50d9e396877286bb09844af435b8eda1dac1808a8286a7291c2f986c086771afc1328a410d810cb6716840486532e6434e430782760b8a17dc5f913390be61ce837907b10b963a1802b06c62a5a171c5bf009e170a031c2b904ce018a170cca102f619342f689e313f2373413e82ff0e561f0c24b856085b717e4334863085331dac21485e884f71ce439e8cb282df05bc568423f89222bba0fec79b18ed04862f68a2281cf1d1431b40518d962bb438e404f847e039c02780510242225c6298ade80a30ffc02885b112ae3854331853d19fa3862027c0510b62013c617832903f9013e0288799116e2214027805101ce1e5c13d85b1185e0c343c488b90c021d2c44b88ad121213a4244826913ce071c4c88299032602240858a47116509ee02885b1184a09ea165c18912b5039e11f88b50596039c0288799116e1a8c7284245848a1f2a16cccb114fe1c22169c6b71795039e073804f021f13a445640e7916a0b2c028879901ce14fc49340e780a216c461b890905a601443cc88b7021e0b2c0738037162e0d4c3028157091201442d8874b0f260c3461b8ab113b62e5c2ae88850532022c24486b904c2279c2f9825a853313744dc829885a70144087803b064e3a4a165c121047f01442d88a3e824301443cb88b8821f01442d88a3f009e01443cb8799006a00e42d8874b1e7230bc6a9823f021e042c456848902410a762f688b284f3228c5b188a0824338245388e5104f1038636d871e80fb19140ce867a80a717e4333864480a30a74029807d00a2048407082c70f161e941ff860115e23a1c5848b990c8d0b1e1ff87350e6e3a1c34e85f7001207da156c0d302b60b420e3c2f919260bea070c05100fa07f40278121053a014c03e80510e9630bc300878b061a1e243d288ad038e191c0c98a71121222e445882930aaa03820e3c6010cda19bc38883a30d2e315c097c16d03590486029812f024217ec3668ae08243013c029812f00a20a741ff81211b661d343c5830d1c9e180456f8e870d3a1d8c0eb8d171bb6282c0648393073e22dc16981c6825f04bc028807d03fb360c617412f853a014c03e8601025e1d0c3668e6d14d63a12097c05301ce01440fe807d053a) (ReplayFast.packedGroup 6 0x106c02788af0e56205445a881b0ea2044c29f85b50d5216dc4228e7b18561e341a780d91212211e3968bf4902b17d43578814908b17ac34f830d183637f434288b4907f013c5b7481596b61a1440a48378a36125c0ad8e109027013c17b87511026236435a875890371a6434a81d70e6a28ac166481596c20b42409c2f712da22c23f5c2091ae60f8a3c3cf2b0f0d1f9601680d289871d1c030828b02ee3b6431a85fb09850f8e30883e28eb71d1c1c28509099e132c39d853f0eb618e219fc33f17850b2e69585770595172e625803a8b270adc440445f88be164c2e547bd87a22ea41cc8a5306dd1e9e2f88c7e85d7117c37982ea8f3b1e7469f8b7e8d1f17b43e387c3100e1ebc19e8b530d1e1bd40ef479d8ed624d43b747918e86350a3c7c6090d2d1d8610d81110055061e0c3802a8e33127426684c900f2248c5984711961a0b9a042c08501022452368c039006a0b8c79c46c987262ada35ac8af0a8a22e2349c2fd183e1f8a293c7330e7e13221d9c67113a10d066018152814716442cc852680f7098c32f84a713ca2bd455886b90d3e1ac435b88b5116617ec3a380a301fe1544145807b115d028e45988b50bf6098c4f587c30fc21f6c3fb8341083a0ecc24980a30e550d064598263050e0a2c15b81770682060a20ec07100023b4a1d9c26305720ebc14287a702ee0d060ae8ed916e1028e1ca8341083a028c1d946918e861dbc35a876c8c7f19c44ce4629990a241a282c37f0c7113ee2828591146e028427d46258aa21f0a2fbcb790c8d170e55e87c08677152c19d458d8aa22b0a2b9c79907df29cc1f7455f84c22e0223bc66f03461922238c74f03563bc416a426b84d62902209c5ad196d0d9633684710e3504ce1b2813300110d967548133001500863cd84768027008420d841306ca2e4c009451184c22d9a278c50b099513b65d084af127225e209cc4530d91025e09c80968317059c0c544a382f60eb435f44a198561aa451f40778e9a01da24fc44705b10fae0d1874f01d20aa2068c3f7007902ae245851f0a3a02ac068802f07d506260c48a8289031d3438c406b8abe01aa226c55d1b8e183a1f7c6a90f150f4e2cf811f0b990bee33582fa86770cec61843c58e5e310a1dcc26700ce0a221d6c7250e5227da03bc79700ee30ac354878e874f1d2c52e866f0f9a131c38886a90f0e26644de86030c9211ec6b34365979a185c30a817b06c90d4e446865311210c3e13487af0f561f3c18783d28657142c266814b00e90ca61d383ad095d0c7e31e81a901b21d02189cbc91b110bae3298cc4858f00343b041fd8a0626a20f8c0df1e61070e2bf81fc834f128448b416f84e20c7a0a5c49d06a503a66c08bc881b31274074400f81b2003a06fc0df001d01ce039800e80eb01d4007405d80ba003a074c49f001d016602c800e807b00f4007400b801603a2076c00b01d9002600480e8812f002404b409d80120272089c39b115d040e03c8581070a132a072c08b1441036e64289ac8133324404c409b829e1e4203bcc2b065613c202fc04f0d9a017c04d86d10bf601dc3a3849b0386036c4db809b1d59036e3a784ed0f3a003a06bcb69137501de027805f0d9a1b1404d86d10d9e17ec03b8e3b18ea26744db407780be1b3404d869f1ba1017e36686c50da2026c46586cf0bf6017c03b80db07fe1a4c06b803b034e0034004804f0c7e1a7c08587370e721d3c0ba809d030a18a471d893d0c92122427483930746044c26e858f0a6e240c0818481010e039428785e3078a02fa072cde9108621a206bc0db07fe01dc02f800d0da218fc02788cb0d9e1b3436285fb01ae052c2d98d0d1a221cdc085816701ca25644e3864507720eec2f140e58cd211fc0b740db80be1b34362804f0da218fc04d88cb0bf6036c34e8b9901ca16bc29c82c70206193c226816f8f3e179a072c00d00763a9c08540db83e21a7203bc05f0da218fc46585fb093636dc03b8573016501de368863f093636dc3a388cb19fe309c02f800d0bf63434349803b034e01dc6078d0f0216192439c862902e901de2fd8a6b0c5e05bc0ba405f8da218fc04d88cb0bf603943a3849b184e33fc6db81c3001e036c03b853b12e22f4c6868d0f14d600ec16a8cd516361ce402f41c389361d1c200837f0a210396362804f0da218fc04d85fb01ca003c250831108023b942c7853b065238fc064831307260bac3a781c3164624f2189c83f14d61922175c09b0bf6100434e804f0d9a29c40eb8b151b79039602786d10c7e026c46585fb0946036c29b8db70b1e16cc01d80e50e5a18943228cf902250396368863f094636dc46580db0a6e16cc01d800b0d9a1b1404d86cf0d3e17ec0728c750cd20e8c16a804f0b1e036c71d893d090212243ab898905e20bac0a78adc85d72c6468140e581b618fc25185370b6600ec027858f01ca1ce43a781130c9206845a7893d06be122427489111441044e1c987eb11ae0c4c3bf40e58076013c3228f6307261fac49e409b81ca163c46580dd009e1b442fd81130c7e16cc2d7803b03e60bac2978401190a1a444d0831f1b520bc44cc83ef112a170c007805f00fe026c510858d11ad170e3de8df687df039408988cb01ba1b4431f82eb0b1e0fba2c6c50b0fa50bae4ab8ecc8227044c07288cb0d3e1d5c06e82f10bb2013c34f82eb027a))) (q (q (ReplayFast.packedGroup 6 0xc340574493892601843a384b689271d1c24944b78e7612dc31c87bb123d03ae2c38a850aea351c07581e88c671cbc39d84cc8c57000444b462592462eba308c4ef116117ae0e8821503a5164e15e8ad48abb1bdc4894547907618aa293c527147d04e63c681390d29149e3c387cc817f00e401a82e2811f053404780be82c317e40b086328a37336426844f7902e244a26bc58f0a722cf2139c19d1b15025e1398096899f1a8445944c39a8e247a25fc3231e92266a254c7631d3e248a249c4cb099e2a146aa80d88893180c11b441d8e9e03640d4815a87c71cdc11180d8876f0094070821512b50ebe52888ea869f16fc671431584e20c5401d43478202158218ac3211dad03ce0068035093634ac0fc80f309a22a841fa8d4719110bde67080db03e10b66159828485a31abc35689ea856f149429084970a8e1f0a156c7370e5a15f425f802a8147028c45842a19ece2dec43c42918e4235d412b4097854a025c15040d78ce2180406b428b8cbe27fa141c50b0f2e115c2bf8ca90e8a132432b884d0609093e2fc8c42848b1d0c224420986fe2f22101c74309ad07863a28d4e83af288404487df0efe13fc148828281bf37cc3af833281ab07d40f680df01aa0fdc01541c7806a00dc38883348307157459f41638e9615ca0adc73b0c8d003e007802a824b1cdc396850b1aca01e42dd40f597920ddc29340d386ee1322067c6010d8a1a5a03dc6010d8e014634b871d00a208d412b40698c02193a02fc3b50491013638582d9048901262fd805f0cd23072022c02b0afa264a016c7470dce1b6c74e400180f622ec02281af005a368c000404585ee1d646ad8b4300ca0124067402d85ee1d6457a869f008a01a413182c5035e00042ad80f51572154470882b9115e056c42c88b7115a22c4337850b038e080c459400195ea0bdc3ac841b008a082413187b50fd61fbc395804d062e058c01680010559013617b8759008a306c4d5815b0a3600b60228af504120bdc3ac841b0f8e201c3e187f70f6a1fbc131818313f2078402680d3005a04940eb420389861f4a0e3c20913f218440f0872b100e125424987b2819f2ae4131804505ee1d6457a841b0fd61cac10485c7050e12a40b185608093011457a820905ee1d6420d806904c6389402482b713560a1c55c8c73040612a40674163808a2bd410482f70eb2106c1a7862481ff003463484ca819f146c2b0404584c60bdc1458a6700d22bd43ac841b01fe058c3058045019e1ed463987ef0fba0ae43958685059a0b440928041038e034a101caf504c61cac02486851835033e17b8af50d5e033c5338b431212155c45a404584c60bdc145875901fe2bd453384a9008a093c1018bd705a2049428d80d30fda1f6c18a424f808a12a407f841b0f6a1f7418a416384c60bdc145875901fe299c0b184a9008a093c18ac2b900e1093e17b875915ea106c03d82630fae1f743f487b50dfe080c5eb88f505a20c5c28d80d282c70bdc53382b904c62bd4760867d05ee0a2c0678a6702c6370c2ab8b42838f30cc038416385ee1d6407f8af50836098c37f86bf0f6a1f1c3f787dd100e10740f0854b049d033e45b806985ee098c57a875915621ae420d81c7094e058c2a8806914ce0a2c3da87c70fba201c1d7406982c60bdc03d870315621ae43ac8af5083615443e3880709ee033c28d87f90f6a1f740bb81c7094e1ac4131872b07c606bc0348c050b2623d43308be3050e0d1c19f8061083a1d6c52b88c882c7071c25382f700f61d6457a841b0d72058c0d782b7180a2ae42e3856082c7058c57a86b105ee1d6435c8ab10629071e2f5807b0e062bd435886b905ee2ac43ac8163038e235c0348315862a03d470884f702b630a4402431595ea1ac417b875908361ae455882630f6a1f1c3f587ef0ff2201c395818309ee013418a41c782c62bd435882f70eb2106c35c8ab104c6368c0e387c70fd21f843fc84f7049e0a1c15b818300020c560ad8e96849f368c17b875915ea098c25480670e56034c09287e482c70bdc03d87510e061d6457a841b0d3e1ae45588263058a299c14582ab057203fc5a187b50f8e1fbc3ee8807083a12a4033872b0fca0c340b18d7b11c6389c1db8bc91525058e18a831702c6093a3f2cc1b13561f940b145eb85ee01ec381875915ea106c35c8ab104c630cc2a888d70f6a1f1c3e187dd100e01a41a78a6705160ebe15c841c869f0bdc3ac855115ea106c1318837069d01ee17b8751009e1d6403d811283af1a0c60d407b83ae22dc17b81d70eb2013c409807b1572098c57a841b12c6082425387c7100e1ed43ee828700c205dc55886b1083a13dc1d785070bd513de17b8263059e38441158682875f075c57a804f102601ec4b1820905ee1d6455c82630836129c2e385610a361cac0ae8b6105ee013c40981d700f62bd44b182090eb22ae4131841b0f6a1f743e38807050e129c558841d075e13dc3fc83e30cc21ac40308177067e29542f5c8b30eb622aa27bc1d715ea013c03d896304120bdc3ac8ab908361f1c3fc83e3068e2f8a03dc2f70eb22bd434f8751168622dc0898ab10d6222d445985fb09ee22ac279807a869f1fac39541d7907e0bdc3ac8af508361a7c4098799009e098c457872b0bd6205445a869703ae0d3c73b82cc869f098c17b88130f322bd434f883f0eb2) (ReplayFast.packedGroup 6 0x1d3405b8331855206ac3a68323186e146401d845500a606e205bc32304e2013c198807f186e163c28c832304e2013c01c81fb0476079466d851b0f063aa40998109016e342a28dc04f064600e40fd81e50616398c0278323007207ec11d8cdb03ca01fc61b858f022204542908c67016f02dc0a5851a8a4301fc55680bf0b1e17541d5851b9442235217bc2e705ee0bba28cc519027630da28cc32304e21d341548c37159a04dc5e7400f8d2e003c34a41b98f1a06e43c945078f9a06e461742b796c20adc2a185208a0b170c4f840c182d203020efc64703bd13762488120847f08fc42c44ab915a1504458448581122f32198ced702660094083833081b7182406d446b953a22c21f3c2710d950c5601b803506290f861f383e11251112e0bf886f08960f1c4ba88ba8897155c5a688b481a72a14069443f8e8a1e721f6c74507d910be50784ae881f1b142fd86971b3e1a5408d8d968087010c3b143d18e4a184a1b7c3d106dd101e2fe8504864b1e5419242d78f2a1b1c20382d70f1a351c18187350e5a253c59344078f2a281c16b8e8087e7099c3d7434f8f821dea01fc03f0f5505060a087550eae156c103825a866f01fc41940eb8b1203aa17bc10700110b9609b865685bf1bfc0bf89eb00c6291c6ce42cb8e86241a0b5c12902d50b263cc84a0852f2e14395826712de391425940ad8a0e02b214ac0270e8a142c03c84cb0e320e2a069c0d901a61e2a146cca903c214241568442846f1c742eb871e83f709c438881bb8b0e0bba06ac41317f2244c3bd877d045606ea007c1f303da035401d83f318c2003a0ddc68b0d1a17cc207843f0f7d06e635487a4834f1ec43fa418b81160a540b5c12b1441059e4c187cb089a27aa079c26117021cac3498da3052a113426e84ab1441036e13b8e34809319a42fc8747183a0e1434f89c70b7e059c24280f30d9a232c0c58e71069e0124186859b0e9618a428c81ba8093062c0b586690bf230740b380f311961b3c36685bf0d3e012406d418b8cd217e460e80f30d8a062a06dc1fb090a1d1c738834f0b360f1c64080da809319a42fc8c1d01e61b142df804902ce12143a3874b127e16c47b18d4b03160bdc164416b82ce16fc2fc87470e9e03a43a040f382ce12141c286690bf216fc6af850d0e8e271c0bb89bf183a03cc217834f00c2300c0b581a7190a2c4c0dc83eb05d20bc414641b98cd217e42df8d5f070a059c3a389bf183a03cc217834f090a069c738816b1262365431488bb0a1a300c26b8984834f03cc0c5416b82ce0e1424286690bf230743a389bf01e610bc1a7816b0b7e357c2868c0309c636544e381770d3e0e943a0874b0e9e062c738802b12620b9468d84d708d620e451c418b82ce19a43a38385138e0e7422581b90c9105ae0748f5681e7059c24283850cd217e42df8d5f0a1a138c6ca8747138e05dc4df8c1d0d3e0e9436b86e702d6062c39c874b0e9e08dc0798b3d03f60ba423581a7147107ee0848105069d069e0fd87b281e719a42fc8c1d0dae062c3a585bf1b2a357c3a781670dce0e14242850d09c61d1c4e38177137e1a7c1d282cb05be0d3c2c785c11ce2069c079846b15ea28e211bc6690bf2307436b818b0e961d3c39c86e705ea059c24283850b7e357c2868747137e271c34f830d0b360d3c738839d046e0a5c7998407027a0b7a14bc33718c21d820c5c6690bf230740b385bf1abe0e1436b850d0e8e271c3a0805304be03a41ce8c8502ee07240c98909110a0a5c6f48963117105ae0888b83069d059e33485f90b7e357c28684e31b2a1d1c1c289c702ee307434f83a503161b5c17a86e70d8a146c0b4816702d6270c37587618ec213445c1880a8ec3300c3b082ec8f77163c59e8d2b05bd1bae6028e2f1d3611aa28dc6690bf230620c5c6690bf216fc6af850d00361d1c1c289bf138e3074225818b06c62a142688e7102d630fc28d874f1295146e33485bf03160e143a389bf150a13445a08d95138e05dc3d187910f75112e2df8d95070a19a42fc8c1d05f208dc2258e64831719a42fc85bf1abe14343a38385137e271c60e818b169e20ec00687bd085e1bac28d47bd8cd217e40248649073e10922dfc747070a26fc33489c70e6e16fc0c58b4488d722a445388a310ae11ac44f47bb94e225123d9c75705e20b9c41c459b8a7e15dc2cd44858e8e17fc242478b81b2132426683811ce5073e00c81cf02a2067401d808f80ea023a175c2eb0f7a24ea37ac4470dea244a3b6c79514e20c9619289d28dfb1d2c0e445278e96149a34cc14b099a132403a8079070e17fc5d3456399d238da192cd3f0ac50b5e193832500761b1c3b689490dfa114c39782d70d311db636387350e5a1a5c16bc2d70ed91bf636381390f1500ce019880c88d70ae43ab89f115920bf437e86fb0de212b423541899a8e05f40c48bb08a930f842a4851c895b1564256478f83ea1e3a3c3ce2d198d1d8e01f829489cb1a5c67d8720818b053404980c486931394591893906921d7e2728b2316ae2e521bac37510e11d6e5f78a468db72fe44f54229932a1f2c11446af86de1862356c469004620ba097c23b025d1a16191838c8caf00d41938ed68c9f1b6476746479006244a2c3c10702650ace033806f12510a36159828c89531d1425442ad8eca044410f82ad02220fbc18244b78352)) (q (ReplayFast.packedGroup 6 0x1eaa1d5c6f5009907264cc81c8831f06a469241518e161054386409d89c6043c30884f5009211ec42c83db00320f741c081cf0afa00ac0a7823d00f2164c2f1813b0cfe0274129818f02a1073e1ed839f08f60f5412a886b039d0dc60a7844f0bc50c4628583b30621044e3928112849b16441d5405f80be0932156c2650a51012e394804a83c30ab40f04135826a0dc21a0c74d06810c463a28310801f1e3c00745158a2a1712004c5150011002e28a800a81db145407644a58a2a1292201c5150805102628a84088a4314542de451b8a7622ba28cc537115d140670c88ae89d72bfc45743fb87f622ba26fc577115d13062bd88ae81bb037445740e381c622ba25fc52f115d12762ba88ae87eb0fd4457449b8af222ba240c5b3115d11be2d788ae889f15c445744358ade22ba212c56d115d101e2b588ae87ff0ffc4574401880222ba1fcc3f9115d0f2e70a88ae8767126c45741138e4e044a1d5c5410ebd004e20b80128157152c05543a795f230f2158c2b10abd0ab61568ca886e31e641d343578e8a1a621a0c271097d0cc63a28718863f1d3c18f406b8a0201aa188c79b0eb90a662c1829885f31d0c5d340458a1201120a1c67502850aee2458548815b0aec05642f78e863462172c7470b750546338815081a71d14069415b8e6e056a16bc2710e210b263a28c5c8207143408142b98cd21eda155c74516fd0a7e3a1878084ef1d3c67c42418cd20be211ec50b08dd08ee2a08a1883f712741b841f98c022da20f7c74d199107963a18a3c833f1d1c20340eb84ee03aa09ec743086900863a28020826b1e542404127826622ea06fc74309d503161a686b280d30ae442c804f16862424155809300d222aa049c0190a1e03140cf4069855624245a1804f057221640f288bb034601a40498687027a04d46ae830d06421cfc5e480df116e155c33781270ca9037e1868ae512fe22d43c488ae80d30aac4848b43009e079445d81a30e9e01a445a80df012222dc622877d0ef622bc186858f15262bac14f873d0e7e2f2469183df1e7a3c3433588b281bf24241558091176901a615582b910b213cc1d281e503461d3c06f889704e2322c6ae8069007613541d0895718cd037e0d182c5000222e406f8a93053e2f2403f8c3d18b222bc1c9856f18920c420f2c1a319b6225c00080771171067e0d18019033d013e5a1890905560ae445888590346071445b80e91156140c05181e51176013c457824119b6124452888b3112e0e4c1318c5703cf2d8c45a41e583462b5c45a81e500fe137c1c98c5883cb068c4c2829e81d3006433880e8823f28bc0fe855b0ab21ae427f811f17d907164848b43055602420ddc535115d06e629c88ae833f19c4074819f079505c629e88ae824f25fc0e288ae81d3068c07483b30bd630e454940918cde068c3a784771b1626741ab873d0121012e28e8523024e012a0b6cbe10a3d054e3c386448273013c4578e7f12da204c44f413382a61b1c09c8a070f2a04e466086c702660b5c0278115060a085c10885631a4e181c4e68d2c82731b1c3ca81330e5e1cb409c894882a704cc051804f115e124402781530d6a22bc0b6869f144a0f7c28e416d953a22e20a9c8b102671e643e681630f320b246d9805c822717bc2f8825a80bb013c3008a3f027a1aa44cc823d18ae1a741aa842480af0c8c02b81130e9a06e202bce63009e0174191803903f630dc05f85d50ba608ec0f780b700ae1cbc3a687490266132c0a98c67069a0b520a9c0b700ae1d24731804f00ba0c8c01c81fb186e02fc2ea85d30e9a08ec09984cb19b600d439782711a1612fc1618ae7071619c4791413384e202bc1a0411380ba1d342b9851a80bb02dc3a6804f115e01742b981091171017661b80b704e20c8c3a682a90356068c704804f115e1aa46ee805b153a2eca02bc32304e21d3402e8e6700ba044c05b874d064630dc05f8e630baa174c2c7807f04e204cc70f82e902a60bc42668a2100ad04ce3a6827100ba044c3a0804f00720c8c0fd823b03de180c1894113816e1d340278039064607ec61b80bf0ae608ec66d81ef115e036455682bd02250176027805d00fe22bc61b858f0d52146202ec32304e21d3415481a300b90426760846a80bb09c4191874d0552013c02e816d05ee0bbc09b8c3680bb02dc02e86ed04e20c8c5638f0080bb1d341388323055202dc02788af00ba384c3a081710c7a180c0f88c3700761aa422781091c1237740f38a9d00b5042677b871e80bb09c4191804f10663b5c02e813303f20b9c083810882670c8c4198271009e0094084c1090015044e7048ddf193a130205bc32304e21d3405b833082130b9461b40b7864609c402780b703760b9a05bc521064609c43a6804f0b0e30dc05b8573017d02de138804f064614842c38e630476042417482f119b630dc2c781e500fe02dc3bb87a50ba6175408982bd02a62ab41d583c910ba136a089c04f0586319c0a581130eb104260278271064614842c38c37017e1484027813302123aa40648e63186e163c45787770baa052c1e481130a3d161e76b81f9004a04ca290c32304e2013c2c381ef0a41161e6d282f68a43146c3548c368a3730dc03f858f009e22bc28cc611147502de19182710e9a013c4578519186e02dc17b81ef02da1aa415488eb1cae1c1a05bc2710646) (ReplayFast.packedGroup 6 0x12a426141038a162424219838502060d8c249421d808e142c2bf856909ba052c023850b0afe1d1429582a50992351c2c383770ee608741098c8500ea071c19a80391549052e0a5867b078e011c45d897f06210a5660a8c950d35052e45d857f008e142c0a5829506620f1c24184b992fe0eca241c57f02fa29f436685fb03f6142c2958483175a01d2198c6cd02fa242425c8d47070e124a14ac8bb0296011c285857f0e8a0a541e38b150b1e25fc1d98c1703750a56285857f0e8a0a54198843f17ce248c6a385850b463a4406c80750a5516161fc85af190e01d20a5c0470a1615fc0a588bb09ba12e42b4c5bd09dd13762de83b289731d142648357070e189c261414b9176011c285857f0e8a16f41d984c9182a333c0dd40478afe1d14023850902961e6c1c8c47b0fa217a4086843a83bb351c64285870ffa247a0a5c8bb0722052c02385090afe07743a28397099a126606c85a31d210e5e601839702220c0466c80d2872f2f9c2ec802501a50e460a580470a1215fc3a283b30992110c1bb8c030a3614641ff858f090200ec1c88b150b090e462f9832f990a385a0a5c0470a1215fc0ea84b908660e140a580d9099633646018027072e16f42cb839083ab15fc3a283b30992110c60185c2808f15fc023879b0cf60f1c78f877f0b1e25fc068c74507660cba023c4dd03aa15fc02380d102f9011e26e81d5008e034645d80d103bb0f1c4bf40d19d5e351c49a897f116e077420582c50cfa124456985a3082608cc2ae8e91101e0296300849901a21a52023ceaf09ba07542bf87450ea22f9c15588bb12fe0f1c07785c7094e011c4bf830d116e2a8c06c84cd0bbe045c064849115a6168c209851f0aba02944138568808f03bc484806118061764738833912fe0c3445b82e904be0a1c144820709222b4c2d18c3d0e56104c2ae88b30be21eac4968047014913762e981d4897316f447a88fb09ba22520eac57f0766075425c817d0bf61b342f98585162a163c28c8697020e084418244b9876615fc3a284b90be6161458a858f0a32160e0dd8c030b0512e60ea83b30afe1d143b78be70972161458a858f0a3204140dd44b9876611b406e8c15084335fc28c41d58bfa075210cc3b30222041c2e184d083ab175c1d9801d058215fc3a2876f123e10841b186e30bfe300c06e84b909a20f1c2ea837f0c4e18bc0dd8405007208640ea8585116e2b9475545ff876614642e18d7e8baf175c2fec3970be70ecc2bf87451a8e10844a7884d181a146a2ebc57f0e8a1dbc48f85d7072f0f1c1cb45eb980614622ebc4210dd207fc34f82c5116622ec45b8885116a2ed42f6892502f62a244c0839703bf077c4aa4397916a3c7c57288b6847f25fc45d41dd997623241cb85a11569076e442823f11610766186815e819709a416682cf1d7a07740ec81db019a032c5b083e513d617cc3e586f30d1113be3a283b309de13322e9c5bd117517167888af08b87146c5c685188b831d1472386df123d16fe2de8e0289df1d141d98453899e114c26443fb87f613ba2dec5a3193516ee0a98a248b6717b45aa88a88b6304ac65a4421876616bc601851b0a3210846bf45af8766133426885d5084206ea2cdc69f0591164e432893b10c5161e37484838e8a00ac54284cd02221dca224c3770891041624e83b30e8a120c0be81050b073054268432f8ed61dbc10f81bb065e14622bec0dd0af62ca4280457b8802181c34a45718bf229120c2c5f90ae20b1c0dd8e3d0c6a18c40c2872d1e9e15aa2bcc185033a036a2aec6f90ab915de56c8abd0aba1dea252c601094915ce2b986948aeb1a5478c857387f200aa2b8c3b30e8e14d429b856a8adf1f7c544891284931be4124407381ba176408b83cb00e6100428d420588ce0a2c38786f91462156c2ac892b040a1d5a163c731058e0f2a2b6c153044620f41e5854b037513de1ff84ef88de06ea019c03300bd12961ff869488db037428d4369892213bc56984ff0826111422389668457129c1d286f10efa28540958dcf0bda1a8430a8f0d12aa32c43d6822b09ed089620383b304490b763a785f9035234ec0068bc91e223934252843503721dcc16e8d4702ea11b41b4453d886a14f22b5c5010a31095e23d87210e36085c33c82568ac71cc44b24239847208da05dc2d5007502d62f385e11ade02ec05a455f807211cc390871b042e19bc12b43a1807200dc3a785f90cce352c02982fb0e3e0e8412b8215076e18d43a389ca8a9b176c38e454b884a113c0154115822a199c5ce864f13691526174873f0a3111862f98548841b0834128833486330c643e5435586aa11822a4c5f505650d461a88a5a8a1b321401d8f2f1e46143229ec3cb037514ee33585f9173e068412986490e3e1cb406286308a73095407045378bfe29d20efc22b03bd14d63a385fd06fe18c2297c5f90cd63b8a294c3b31c99148e2fc8747053e1e8c333841d1c99143628082ee818300d406081c6899f06ec734851a88a72e345378c110a3110de302860300e90a962868992817f3b5c05f8518845f22dc26788b4812f08bc43e86651189016604b8059054907e62a6896e835b1d2c0fc850680bb1d2c3cb8b9b00ba1f320b6c12f035a1a5c34e800d0da6114c201408d886e12441cc88230fce05b404644f5907e1caa271c6310c7219dc41d44158112)))) (q (q (q (ReplayFast.packedGroup 6 0x29c48580b311da164424883e708ba1e3c06981bf182a01d426840b3814e25fc18680d301a202cc26840d1871a01d406840d38c0e0fdc34a40d18a261324059cc1508b9029e1fc857d0a35009645d80090e8a02cc290897f061a009426684d10a260d7c60a80a701a21dcc6a3837b084e09c4726874f0c0a07c463382a90356190c52440d18c463932053c009009e1d1445a88b30bda22ac32c861916161a7c3b982f101960a045b340258012013c3a28061014e01e42e082f1004a032a053c009016625fc18687450a26300c26481db04e20ba41818cd9014e3b5c01c8e2108e102ce00480210e8a011436f85c1016613342688513182a170c59881bb025a14046878a0b1b42269433780d0816700243a280450b820bc4059802500c2013c06540d1833a1922065c287016b098444240b38a26300c02cc5c30991011606e85c309a23a942644021801222ec3d18021093a2a142c485bd055608443008d268043008400487a30e8a039c155876b14fa087c4918111020e134460a838b192a135c006834d11761dfc1e38f4105aa07da010c0090f4622ec21f80210b7a1272010c0090f4610fc45d85bd00121e8c21f88bb0017333c0684009801201dc005802100b202d402240598622142c3cd857f038611ec2f4814f029a1b7c28a86e50072095a022c00b0042142c2bf805901b2158c02280fe8043002c0598021016b1b5c16440b38f3615fc3a285090721008602c83b301b2055c2438eaf10b222ec4c180210b4630f45d484ff0109016602c835f0043002c01088ab116622d432c859b161502be38a8b6680b3002c2bf874509a201162bf8745087629b4164402980d23abc24888590b4630f44c188ab1166300427f8c510109002e022800b00b222ec06c83b30e6e1cec004857f0051020e15e80e8805314240d480f50052132c50583bd1a49016602280d90afe0024005850901ea003439b873b0352016431f82c2808b0024005857f0e8a14242648377088603d445d80af00f201d40228625001615fc2848009010615a445d40af8e8a002405786cb0b7902be00487450d960752041c57f0e8a14242218433004a1d14264837707020e5c60181dc8017002400580830e760ecc06c88bb0b7a1b3434a84d51415020e00580090afe1d1405980830a1607ec295835709922f2403a80790c4e18b4310838703520b940ba81e304220d9c0578333029a1bba041c0b3010622ec00580090afe16f4366817d0bf61a5434b84d504222e6462c40838012002c05a85fb0e8a15fc059889d0106100470240b58166002c004857f0e8a17e4702837f1d8a134410c8c030bfe1dba059c7450012002c04bc5f91c99002e004800b0766036445d8043008f13cc4554029896e25fa005c00b0a1615fc3a2852b099201e41af8c150052133c2df892317ce29f41828211052900a63a2800b0a560024012c4371c99002e0048eaf008e00a400580090afe1d1404b802514fa02cc2688d1d001a325460a8f41121e20f45cc8d1703ee1d9401c803508fe145405a40b380c202ca012c00b0052025c2bf874505562f9c01380250166018426884cd1a3a177c006811701da00d40fb8f40816722ec014800b012e3abc00487450d961804702825f0672124455b85a3187a260c39588b3072613fc2f88a5f010a09ec42940978afe1d1404b809b14fa0c1449182110ed60a542688d7f0bd5026e088810709a2305428d40978afe1d141558083182a04142104083899e06ec2ea84cc8053002c00480290e7603640fa8083060624ca041c1f50b8a0b5a014c00b00121d141f3400b8016174c0ea400b8016174c1d9857f0e8a18dc2ea85830bfd002e75780090afe1d14138804700160d6c48f85dd0be6020c1af802909a1020e7578e030b462b4c61e8ab7092213fc5db8f17088e0e5435f80850b2500a648f83030e8a300c25e8cab19b23ba40148408808f0ecc06c88bb008725fc61e830d066d002e547800904e215fc3a2800b0be61d946a381eb085213446018cd9062a34242f38515005300e476b830d047d002e138800b005210b42688c0319b2187a005c2710056084c17682d7038e300c68e800b07f500262bf8745008e32a43ba879700121b7c08680430a1220c2021c0470012008433d88970afe04f43a28775195229b436e876d05e222cc1168043090e1cac2f6813510f5010e2688d1d0c461d2c1a84009808e1e5c3a2857f0eea115c654848d00121424069828d03c2132c319800d0e6e0e141c0884d098e00ac3748403021a17942db80b28013011c02e80470f2e1d142bf87750086142c00483630dc2026a004c28301b21cfc28587970e8a15fc3ba8457091a1ba431b8a8f08520a642f0814d0b6a1aa40048e0b12a5010e02387450afe1dd434f8ca905e21e5c24689090582040c3c88a71112e22dc143888503b23af41498043059e032c5ad8159019a020c18786510de6116c38440838526064c143804305b205dc00e808303a2025a041c8b71d7a0a4c1678b5b02b203343d5830f10b222ac37980828207011c65482f10f2e1d142bf877508ae24243748637085a22141308bf50e6e0fba023c57f008e142c0a581030f3611ec2f4814f0dbe37e2081c8bb0296011c28589090afe040c10e833114e20f1c25c857f0a56018403c87f117cd0cc6198849907650cc621f8745054a) (ReplayFast.packedGroup 6 0x9741f282b6804f17e43ca86d7004d01c645a800b064a22dc24680091162140c00387450146300451b80fb03fa01f45b385f5008601c404b407d84be0984165888500e301c406c40658bf61a5c512874b0b7613543358c57107604bc0cf8bc9063d00a62288d92804f0bd433388748017002445d8029112e019445880070016165417d8b14801700a445d8007004e127400380090f46227400540298012001c14f80290f45015613283f28053001c33386d70a6a091417a804900121d142918d47190a247c54280eb0a5e08541078547038e2a1c25d8f32804f199c36b85350e8a091417a85f9009212741d9891f05f2086c10c8107177a14646878b990c91008613184f4800f22cc01080290012013c003848d0e8a009c44b88b10146098c248807114a21afc39580d9072617bc49f85b904f60f7c43785250a3a06dc2a18b60804f008424684910e8a00a400380210e962c1c0998009091a1844458802700fa00f444b80a3116e2d543d38a51146e0ec42f78bcd0086207c54081fd0731009e3a2874b160e1804099848d01b229441c985b900aa315c4f68b2b025e05b46938c2f004e36cc201407d927e180424681731bca349c34e802708a2100a014c029116501c6302848d14a20e4c0384029800e00842468491112e313c45a40078052001c06c84870e76008400481f5091a349c4ab830307be176406488b10b221492014c00700120084192848701b222c4014873b091a29441c9807111661234308807d14a216441d284a705d622d203ec8f111ee0484448407183523152014c00701b200a40048021064a1cdc39d848d116229441c9805580fa315a014c8b3001200841928007121603640ab873f090e12342538029116e01542c88a3714a201fc03880fb03fa30047b08d77008501c617588c280ab239c02d8b6304c2222c15e81ee805300240108325000e03640ab82c5115612340de890b116e22c405188b5045e216451b837316b224ec32680810d1d001e004861100421234248802909b20e4c02a80070e8a1b4403888b3091a333403f849109b20e9435f8085016a079a042c48d04e2393419188330c063b5c01e80c9087a1492038c6d10e9612343a28070800f1844246849109b20e4c1d283250e8a1d2c368800700e301c41f3860118ae27b40b6400791ca1afc26c88e90ca6239c6d8876716c62ea424f8267000d01c649f8c2f190a11241fe8e0a80ab00240108325121612343a288b3115622c405188b70922333460081fd01f61afc03f874b008609c41f383230552068c7b04043823a076c442809f0112069c0a34029804212342c88054804322ec0148021074a002403883b317b2036439f87370c22010c602877f162a28ec186819b188101c6004802900420e94308807112fe2b4c4588233112e098c18b8a510922111c39587cf1042265a001c00306d101c600486110052028c0108071162a1d143658bc900eb100422440718012028c3bf877b162a0c3444b8bb5180a11dc51983ea805322ec014800917b20b1401083a500870ecc2438611130613fc3bf8413156e1f3c0018821073100a645d8029001200841d2861112fe2b4c45882c504661de42488ab70b62260c3e78821088a000e0018343168d00a60048021008600a40388271130a010c24e874500ea351c1818381054a13446018cd9017d01d624e85c101ba0ba2038c0090c22013c01083a5094e13fc3bd88b5116617b437d888504c22a24395842312261f3c24a87d910421eac1cc8c5102f62a3403880fd0509010e24e8745087e1e8c36380430ee5015600488b08087029c6a34029893a1d142c7851901ba17041808d4707021eea010c0090042015445d83b312160364021802880ab22ec01083b3058a00244858bd901b2121c4c1897f1d2213fc20987c510220c74130829d16cd00a658a80258b2a22c2010c8bb004200a43638075004a00244858745009e2b4c4bf83c7115622cc119877911622d6402a844b050a0a2417880fd123e14fc5428bbf07a607fc497405584be1b2a014c075004a002448584a7009e168c56988b509fe1bec45588b30cb217b432680290a7e021404f88b116b20f4c15687cf092e0152042c4ff10b20e9c2488c010d7e0212014c025001201d445a88b3115617b42d18b1500421d140148659099a1344289835f0c3205fc0578091857a0242014c02500ea00242d18b150e9e00843a28061005201e421b85c118861d04178825f17f901d603a80b3117501d624e8025004200243a286c7123e29f404d830504220a5426884c9099e144c20080750c1224ca059c009004a1274277851300421d1405984d106be30542e181bb026e163c1718b1508aa11dc4598c050e2e33b4150861881670024027849d09de1d1425e80790dbe02cc58a874f086e29dc1f640b3893a3a6c13183ec804b00840128a8507e2009454281ff093a14fc004890b016623ec47a88ed0bda16442488b6704ca099c4d3851d0b9a03c41f040b3804a1274542830103fe14fc0048ad312fe1de418680cb013e02cc13882e901922fca059c90b12fe2b4c3bc8233116a22ac45880b30df60f4c5ac85cd122603dc49640cb92fe0c3456987790922147c06482e904e2076a059c90b009e25fc56987791156032c45883d316b2173407c8b4a804b00840048745004a1b1c3b98d470606)) (q (ReplayFast.packedGroup 6 0x17b400688b1000e22b403e80430e061dfc3bd86fb09fe13e42448413178e2c8c3958b49122626bc137826d007e29a413a82290142173a044c8b300fa221400688b1000e22b455e80d280fb166403e4043808600343d180070c02022410186690cd61b3434b8695107638f43314089801a22ec73a88b7001a22ec37c86f7011201f400388ad1166194c27c8043014612245918465072631640c981a310de013c76a817f0362104c123892e8113221400688bb000e22b445980a309122a240eb40838ca226740e6407d801a22c2021c00d008501ee49d83e91e19010e45d8bb51ce9003600684e9012d0036006804300fa025c041867d0f361c0c3a880890aae01ec5a186510cda225c459886f11562eac0bf8b87056a2eec11883b900261b0a041c6c70f36026203ec00d01060034021807d000e0634456407d80fa025c45a88b30bda122c003810f013621bc32d817f16c60994133864d0c3207e4276409b878a31f204bc007115901f663e87310e5e09c43a7879b000e10d403e8c43012e1dc41808d470abe3b8423c83c1034a02ec148864119720c4c1fa8430812f31f4398807d086a1b7c3b480dd1c2e025c28c40998bf625ac179858b1505010e00680430cfa1c0c0038089078e22ec042ca711212246c4c588ad010a2212044c6010d8e1e6c6258f1915061dc46a384790ace19bc2724043801a010c041c6d70e861e6c33385f908561b0203fcd3d0a3101f621a807181c6120428c4043800e005e45688b51166090c442400d80d222ec0418071001a005c02185fb0d9a1d0c334874f05b60e0c1bc86951c5a100a021c071002e020c0068007086a1b340448743008617ec33482db05f20de434a810d17921b2c1e584bf0c960eec06285e2802f020c006800700fa22b445a88b7021e225c24487df08262b94247830d0f961ee4003810f002d01f60418071001a22d445b8c4500fe01f2044c47507060292041c8bb01120a9c1e380710106003458a858f12fe17ec36686970d2a1d0c21a804307f20ffc108802b0192138c08681071cf605a428c813f17621cdc04c83cd079e0dc2044c08300e217ec3668743001a19a416d8bb107060624604408380e2003445d8bb5116a22dc622891b15ca285421a80df061a163c04d807d8e86010c68f82da80e322ec03e800d000e01c445688b7021e225c24487df0efa246c2478413061a1f2c3dc8007115a043c034801790860e940d7808307d6005c044885880e322cc03e8071001a001c45688b7021e225c24484130aba032c4428069017d032e300863f108502fe1348345090a3ada058c151017d01f603880071166043c0738007115a22dc24482c50dee1be403e85a312fe104c06989ae815f106420d8a16814b0fe4218409788de00ea038c071001a171c003809711f623d41e485b2812f025c05288b6812f22cc1d280af116a08bc04b40af91ee37b405840a58ca622ca04bc6f10ef624ec3848439082211a44158f0d0b7a20942064071800e08bc16288bb116e22b445a88b309122d8c75d865304ca0604038408980da2d7203ec601012e120423786d5015e00ec18180dd03e6385c34e84011909003645d800d115601f4044800705ee225c335884281130034455807d01122b4c00388ad0112122c16280cb116e22ac27e86f908260292065c5fb0d9a001c065407d800e22b445b85c70ea222cc03e80e5112e0c5c074848f06d613f432f84891302285c56984d3149e1f2c41385650712118a074c317116e001c45687790aba00fe27e84891802287c5e087a7007d0396459807d01ca039c14782c5116e001c45686f70df205ac4d740e580fa0394073c77b0b1e2b4c04b40e5910a0c6c00388ad0ef2034e24481d680fb001c456836b116e13f432f867d091226044bf8bc1149e1df43bf84130df215742c787cb1006025c1c4807d112d029604485fb0d9a0c3433e86f70aba0e3436a880f150605f46a3840b01490346240803a81971a5c34a8e3d0cc6083c54181690efe163c4bf80c98bf61b342bd80af079613ac28c40bf8d5a1c3204bc6010daa025a059c5ad01c902be4918572812f10d404b83f90802351c015802701ba176204bc9570a7902262fd86cd0e86010c34a83f91a8d02160c58abf13ad003600688b480fb2eec3d486830e4e1fcc5e6400d801a22ea021c4350ee500360068043116e1bc43bd85bd1236163c44b874f108609cc48684d50a79010e0038043115622cc4f788ac808706f42e380070ea223fc46288d311e213f41b585ed008627d435588d30b7a37b47248a4f1c85003645d85bd116a001c45b843500fa1d0c06f8a150b1e2b94186809b0ee60bc445680850e9e025c1e5800d011102164c08489142a2b940958909110a0984158826b08460214143409b86c61d9406e8548811305840d482dd0215021648980670f5501fe3a18097079609c421a80df06c61d9406e82e9161a11bc78881b880fb0b140038f25116601f42f688b480fb08bc0de8617030205ec021807111861ea44684071942a2b943788cb10256077a021c12311a5009e1e5856a80171d2c1f740098cd615c41f184c4800f001c024800b1156001c3a280090d9a0192004c009000e002c01388b7009e123445a8071112e22c4281826316b6119c32f80a316ce28dc52880fb16b207f42fa8393023a010c486886f036e) (ReplayFast.packedGroup 6 0x124402e85b112fd001645d800b00da010c03784a710de1d542a8854f0dfe1f0c40c87c7101a1ffc4f5892d02fe2c7c00282270e4a291c5448977122601042d38be880db002c253804300da01be32d886e80db1af435d858d0f8620643e3880d0ffe21bc00282b10d7a163435d87c7101a092c3e188190ffe24b4353817f000a06c45168a89032a1d4c48984970b4e1102002c17f044e092c0d88199000a0ab42f88b2f0d5d01ae284847b080e0ecc3378019039e0f6c1ee838100560dc411e80790cfe3594319872d173d01760188bf915a5013e08086171b9a081c2b0403189e612444bf8ad3082616ac11989d6802711ec336871a801722b4459800b0086004c32988b6802701a4009401780620ed4058401389d2004a005c8ad038a22cc005801716ee010c00986591155004e37f80130e4e017200bc00b009e22b4003800b0e06005c4798dcb1b461d6414d875505fa19f42268c72802f002c48280070016005c24681330916042447c872b04c201b402b8892802f001c0058749008636ec37f8ec100d6368c37f826504ce25bc45d801700cd01b600382631bc2229c23e8ec104fe1d5a035c9e700bb1c942f885ef0306022200bc08114f1004e25186ff1b460db414b89ea8017001c005816300ee002c0b18133091a122c0358163002600044504013891a122c3cc816302661284538800100d9002e45684e900d2004c005801711ea22342268c6f01661f7c6b18693056224ba00bc00b002601a437f8da3002e0f2444a818304c231bc0c58112802f368c37f8066802b104c0b3400b800e004c00b86010e061d242ab8001001622841f38f19067601741e5400b800e004c00a80170002002c3a4855705421c0c19d80750d3e2b2c3ab814f089e0bc4039889919da2eea00ac0070026005c3a4801511661bfc6d188bb00cf122422687df082624b448982b111090056381833b00f9004e0038069002e002c04f8749120223cc71880851126098400a88c70786196430786bf0e5612cc2f7806f00ce004c15981810fc6082c30e4015800e1d2400b80691202021444986010016027c1d2866d0a1e11ec00a801907b60f741ce830915320e3a00ac00704c223cc699887f0d4a1cac1dc8a47179a1ee400a81b3032e15ba042c00711e619f438185571a6621fc3528081118e19744b08bbb00de31c4057820b0d8502063a7860100fa1b2458e4075894a15ec1d18bc9141601d203ec74f0c0219b458e863b073a06a45e4807587961b2a00bc4e900863b04381801711de23d4244844d0eae0bf417f833b0fbe24b44f580d50535005e021800b00ea01f4048801680fb3b041508f0b1e3a031a03ac00b00fa01d400b407d916a38744374075857a024a005c0070016058c03a807791aa000444d4075891a122c3cc8163026601ac250890914e201d4430886306ba215203ac48b178a09e2036cb63114501ae00380c280bb06440d480da801722b4003800b1212217403588f300ba23d2035c00b002e049c005890910ba010c6d186ff00d601b44428261055e0f444f3406b90aa11346378a8902250176430888d0912021c079400b8b8e22b402e88bb0aae010c00082c3001618043a7866d163a18ec13b839d035205545e4809505460c8444b405d915a22cc02186ff10b222d442084890bda0172021c0071171002e003885d16863bbc6d1804310f22184460806d108212242098bfb06c2002a021c00710ba3bbc1508da31686010c1ba86ff030605fc4f584131306089c3e5405d8e5601ac132826712dd010e3e4817f075900fe1aa846c804b21dc43d8a150de23c3449d86a1171e1654145878480230ecc03a400d8e7232141ce89ec8017004405680a9029202040d34007800e02140058743001a17e401f802503c900fe003800d0016182c2468097091622c402188b6804b04f436b8114800f00340af830d0f2e002c06f869105e201dc246805d112e29c40348777000e0f24456872b050a0a1c16682cf02ba019c10080cd110a22d45ad8461061e168415d400b8016001c4828097000e003401f800b07520a3c24688b10956009201fc00b001a001c246803f091622b201fc48d007e22b2021c54108be12bc2c88a51149a2ea403e8b50807f00fc02188b10956028c11d83490a39022615983d105110216003890480870934472403f816a1caa005c00d00ee003401f805d0016225c246848b116a313c459403f801a002c5388777000e0f24003800d00ba00fa005c797001500fe4688b63119d00960518a3b0b9a04742a084af096216445288ccd172a13ec5d48329011900360428043007e003400388bb0cfa1c0c0128905115a22c4245854107a61102042c085008600fc0448897001a155c60240898d8e15f4044849b07f2029c64383ca811305bc1388d470bb20ba417683cb064207b401d802b07fe13042364085810a00fc0938042810b001c021803f0cfa1c0c04483c70109022601f80430d8e180434a83f90af615f4625878f0aea32146a382e9131a1304013407d8aa6096201fc00d000e241403e8007115a122c021803f0dae1d0c00680070d820d7c25584ae80fb0034003890500fa025c01f8043001a013c39286d70e860914360817706be10bc3f1407d80fa025c01f80430e8604c42fc86671c9a063c1e5407d812e31bc442403f9176022414788b3116a))) (q (q (ReplayFast.packedGroup 6 0x22ec021801113be22b2008c0431176000c008874700c20ecc2fc8ea31c9a22d402f805b1109004645d8011008624140018045049e018c03588b4808b2b142ab88ad0aaa139c03340118086000c17a85f90e8e050c26f83b3009218ac0088044808314b402082d1194627aa035c3d30a0a0f5c1a7406386fa14140e04061819e20ec5d2405f958a12b402f40118022103a02fc52d13d5016e55e87c10ef61df42ce8318800f001c1d74057800e015a02ac007016d01460038506809f001c1cd403d800e2872019c00702f10086003879e8023001c3d0400f800e0c2a005c77b0a2e1d52001c8b30006123400584a7001e194c02186b11462016400086b9153e16343ab853f05c20bc445889eb0ca61ddc44b802110de00cc00888848067068c66d82bd06810096003874b0ce2035c19381ac804305fc58f8b930e4e291c1af8a5f00c601842788858801f009445b8003004204cc0b1800e804b008400188b7091a04cc0844021800e000c47e813311f2001c47e8133091a008445380570a22224a001c003117500461308005800a3da438540058f8e212455f892b154e1c02001c0050e06002c0018043004a06bc01e80510c0200cc47280111b9e18444f887051516020c3aa86b906a6156449685768023239400086b9158a22845c780111182119c65f806b0eaa27f42ac892a8067002c00280030086009401e81af0ca61ac451880331162081445540338d621d5c17f86b90ca606bc25383a50c2200cc65287c70f8624b44f5880d1032017c54a870f0e1605ec2e4855d0efe04a44fd84da80671ac40278dab0e4a20d4387898108261be40194051894e3b2c51880510ab2156c35c8b8f004620a403d88b4807b22cc003800300aa18042e38025035e010c00287030016129c32986b114621ae43ab804f05fe0d1c6d5840b082e20d4387861d0df21bdc02f8177109e202420083ff0f96291c08c803d154a39fa02ac00b094e001402185c71166014632982e1116900960218003000a1c0c00581cb10861ae4028802500b621e447288a1158a2e3c00888c108ce2dd403587550ab20152035c69f0d6e01aa008c8e5002232146e784ff0efe3a44186850105d20bc43ac87570ab21a7c035c92f0232003202dc051000a010c0e586b90006002c25386b1146202043ab834705fe1f0c496881900b60214281820505160b7c2ae859f023d016e00584a7074a01d2012c00700a2001402181cb0d721c0c00584a71c12016c14d8ac50ab21f0c40c802511de08ac2e84025971e2b1435c802502fe089c54a8055925e119c281859f1b5d0146021800b0006001425388b30b8e072c358809080070014028804300aa23942a28595145e2b4c37c86f70b52000a02aca310a8a22c2001c9750b2a12440018a5080a3010c002800b00a2001402a804300b21ae42c688c10922168c27984ff010d016635b8ca280a3000465d85c7094e01442d184f3180212442d184f315a625fc35f85b109fe30f42ae8415135d01562e380050016129c1d280431166014632986b90b1a32ec3588a310a9e1f1c49687c3101a20b440c8469152a20d4387817f0491003e7608e50800b22ec4598005116d003625285ca800b001c02880050016129c337804300b21e84006800f0c0201ac34f861100aa22aa035c0770e35003e00584a71d82184402a806a801b0ecc25383a50002225c0358601001a003c34f8acb0eae137c23680dd05e22f52007c0110c020ecc1b28575001e1e3c26f85191ce20c1c72d406b8c221bfc760829b0eae0bfc45888b500da32942f68b0b0c3601f44f540598cde002c1d9840700de01c402c806b0c020224565846d07fe054c26a803b1e663be2035c5c70016129c03988aa80b3002c1d9840700e219bc035850908f601fc237803b0342094c05e871f0e46016416080b903a63bd41df82211afd01be337800b1cfe01bc7618557078e29c44c78601080e0ecc0dd856d182a211a037c06b0a1211ec03783c7131e01fe20383b300fe178a037c509080e0ecc2ab8c430e5e114c31940598aae19bc284847b07aa0ecc203874f1886088c397850100b1014645988b7000e002c00284a700de1e8402180510c2201d402ac7551162156402a40518d3e3b0430086970d2a0144336811b1c521392037c5c70016129c021808d00de02463aa86ff0eae21bc5ee8346811b002c203869f1d82022431540138c021a5c336847b00261c7c0b28cfa811312942bd8c4b0f1e034401340878826260c49740859e362a52040cca517ba21da02ac6590eae1d5408086ff068e27ac3e185991802015404086170eb60a22040c9f1130e08cc0bd89fb0282104c40040758c221d5c3aa81010dfe01d432d887700da32944f5881d00fa186c39285ef088901f60bd860d04fa27ec39540758c221d5c3aa81010dfe01b430e8b930c2a05ec13e88770e4a17bc652898713e2104c12d8233100101b60808417068e1f0c2cc881917520dba002c8b31176001c0218005116e19bc03687a108d61a7c38d845900e901de08d869480eb184466f88b080e722d432c82e080db01cc32c88ab0cde1bfc2c680750eaa02742a7806d09222b4c4bf85b10db501d6353806c80e7171c00584a705c201b4018c031115501b6337809d0922168c5698983082613fc4eb405d8922168c3408440800b0014459404189e6) (ReplayFast.packedGroup 6 0x19a005c0690006001c45b802f000b001c45b8069000617e40008897000a002c442800d009e006c3aa89db11761a7c45a874b144a2db4028878f0052382a006c00b110a001c45b8005115a004c246801f1175002e00b8069000e2aec45b86b9000a22b416987b50fde008c41480010016013c24589db1742183c0158bda801701a40038001112e09c445b8005115a004c35c80171576123445d810f13be122420988b1002a15741da877d1ada1c2c18688b50d3e0034071805c800b01a40038001112e22dc35c80171576000c024801100b21f0c01189eb125a2084425800b110a006c45d804709222d9c00c800510de003c45a86a30755003e0018747009219f4032869f009a127c55f87008017001c45b80690d72005c55d801100b224b400180490002225c005800f0e4a22ec0238ad308261572008c0690006001c0008897116e1ae400b8abb091a009c1d980211176221456c8a89003a22c42038071130200b44898bb5125a003400886b711961d5c06e846d05e210041974017800e22dc034800304c2221400b802f8cc20bec437401784c22214131889704ce09943948727000e22dc03486b9001622b41698da30f861ed43d787ef002e013c619804b04fe0cf425a4017800e01a43938263112e0984442800b115a368c45b86b905a6008c414826704ca1f0c3d780130e52123445d810f13be260420980150aba0ed400b8d6d06c20e541a5400b8006003c3a380271176002c24c83e68017001c45b8bb5116a1a8c005400f80ae1d1c007868501b100b6003877b15a6163c1d98407044a06ec28c841f1c721782015c33f0055006e1308abb0d72006a015c3d90155006e56c8a89003500260098c9d15b22a2438281b5122500163a3848d09221d2c3bb81af0cd600241f1869f0c52001419c826b04b5009e2fc87470a51007e56c856e803b1ae45628b8f12263084496401b997601644974019892200bc2d2808b14761384279899680271ae41698da31259004603884f70075003e3a68cd100ad001e0348007001e1e6400185f90cce149a003c00f02661234001874b0dfa014c0c98393000e1844246813900aa22141308293061a1e4c2c78ab4801f004400780430e0622b4274833a8023000c33385f9001e0044381874705ea012400c8013003a006c07786e712b600ac019801f0a6a083c01a8c850669007e02482f50e8e199c2fc86e712b600ac29a8c3b042a0edc6428a8708e63ccc2a3401d8006012417a87470bf2003c381814301de006e45d80431156010401840138032000c024800f0022007400f82bf0036009c0a68012804f0bd433385f9004d006e1e3801a804f1d1c2858c8f029e1b9c4ad802b187608541db80d90a9a011200ec019078e000c17a87470cce17e4007801107c6050c2c0805b00373c7c2d1801a8033000c33385f9133a199c00c40138a1600d402487470cce007c009853102b61f5401681250a6a30ec04740138a161d1c33385f912b6004c09d823c80371dfc78f40198e8e17e43a7841d12961d041048b4e80271d1c33385f9173a1c4c3a3858112b5003e00186670bf200440318019001e12040718013003a01c40b8853f080e113c2a584d51c7a00f43ac86e7144e18d4178872d0e6601fa009c0e3090200dc001847b0092009c29f8425089e152c01e87590dce0bc40f483cb02e200e400d80130482101201cc6671d19009e07184810cce17e403881b90e621cdc1e583590ce60cb436285790025003e00c8667004e00740078407089e152c03786e7007201f401d401d8cce1cdc1e583b315e601d2007c027003a199c2fc803f007601e413b87470582017c030806b001e0374236821902a61ce470b406b8a3206ec06e814480bf0684776403f8cce17e4239846f00e614643a382f501ba0edc01540278cce17e423d803f004e152c1db80e10e5a1ccc12882551dee14cc0e4403f8e6e14cc03d402788f6199c2fc802700360904035872d0ce601841db802b01ba11b40368518804f0124013803b0a7602f436286e70db200fa013cd3108de0fec0ce80268033199c2fc805f003200d424080e300ee01d40388171089e135471e89310dce18d43968733006601fe4d880c080eb0b1c03a4077829a038c240866708f6143c15c83710bc63214373854b0ff60c8403b871e8033017c333801900de00e401d807b00f2113c2a586e700fb094438e85db0e3d01ee39b8f2f079501e62fc8667007609dc0378073001e0374236815309aa1ce43248f33025e0bba007c6670bf21b9c11b82391e4e094411a8739001e0b9a01cc6670bf200e4239846f00ea01cc227854b0dce0edc07083a10e6601de10b820c80eb17e439887370796056c0d485f680e717e428c81bb01ba054c71e8d7880df199c163806f0076068429d86490dce1354227846c80df199c239846f00de14e42a5406f8cce061428c80dd0dcd006602f86670bf211ec28782b9003201ac39687370ce60edc030854b00560dc4236806d88de1012035c5f90a6601aa00cc50f08f6199c2fc899d07b600641cf83dd0076068429d82530c5e02e2035c6670bf2072428640638c56010a02fc74705ea0ecc203850b005a13345ce804500f2061a02ec7fb166e152c1e5807080b71d1c01680450cea14da022c7470655004645888bb0086004438185450c220f4c02e8a9c8023)) (q (ReplayFast.packedGroup 1 0x197c43788ab009222b40058885001a013c0008897001222ec4ed802511690036005800700d2000c45b80050cbe22ac02488ad1b46123445d810f0d72) (ReplayFast.packedGroup 0 0x2180690006001c45b80050cc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311890 : (runProg 6 (evenMask 217) (s2311890,get4 s2311890 0) p2311890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u115 := (R (R (R Z4096 u32 32) u51 51) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311890 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1895,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u43 Z478 43),Z4047,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u26 Z1277 26),(R Z2061 u72 72),Z2703⟩,⟨⟨(R u6 Z653 6),Z4167,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,(R u60 Z2239 60),(R Z2832 u51 51)⟩,⟨(R u26 Z863 26),Z1730,Z2368,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1938 70),Z2570⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,Z1370,(R u121 Z2107 121),Z2754⟩,⟨(R u7 Z695 7),Z1572,(R (R Z2300 u61 61) u173 173),(R Z2909 u119 119)⟩,⟨(R u115 Z931 115),(R u115 Z1784 115),(R u43 Z2393 43),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3813,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1158 u119 119),(R u7 Z1974 7),(R u115 Z2630 115)⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),Z2160,Z2776⟩,⟨Z739,(R u1 Z1650 1),Z2330,(R (R u121 Z2945 121) u125 125)⟩,⟨Z990,Z1830,(R Z2431 u107 107),Z3373⟩⟩,⟨⟨⟨Z421,Z4025,Z421,Z421⟩,(R u57 (R u26 Z1220 26) 57),Z2022,(R u60 Z2665 60)⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1466,(R (R (R u43 Z2196 43) u59 59) u171 171),Z2796⟩,⟨(R u1 Z808 1),Z1695,Z2351,Z3197⟩,⟨(R Z1027 u5 5),Z1860,Z2482,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R Z1904 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u43 Z490 43),Z4068,(R u43 Z490 43),(R u43 Z490 43)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u57 (R u43 Z2067 43) 57),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u70 Z668 70),(R (R Z1530 u90 90) u96 96),Z2260,(R (R Z2880 u64 64) u184 184)⟩,⟨Z884,(R Z1741 u66 66),Z2374,Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2580⟩,⟨⟨(R Z551 u140 140),Z4089,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1374,Z2124,Z2759⟩,⟨(R u7 Z703 7),Z1578,Z2304,(R u57 Z2928 57)⟩,⟨(R u115 Z939 115),Z1801,Z2398,Z3318⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3824,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1184 u8 8) u32 32),(R Z1979 u167 167),(R (R u115 Z2643 115) u119 119)⟩,⟨⟨Z580,Z4112,Z580,Z580⟩,Z1431,Z2164,Z2782⟩,⟨(R (R Z763 u8 8) u32 32),(R u1 Z1659 1),Z2334,(R (R Z2998 u90 90) u124 124)⟩,⟨Z996,Z1835,Z2437,Z3380⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4031,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 Z1229 57),(R Z2033 u8 8),(R u115 Z2676 115)⟩,⟨⟨(R Z628 u69 69),Z4143,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),(R u60 (R u43 Z2226 43) 60),Z2802⟩,⟨(R u65 Z824 65),Z1704,Z2355,Z3202⟩,⟨Z1035,(R Z1874 u5 5),Z2487,Z3441⟩⟩⟩,⟨⟨⟨⟨Z161,Z3610,Z161,Z161⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2548⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,Z1334,(R u57 (R u43 Z2076 43) 57),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u70 Z676 70),Z1546,(R (R Z2270 u107 107) u124 124),Z2896⟩,⟨(R (R Z897 u66 66) u90 90),(R Z1745 u66 66),(R u43 Z2383 43),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3742,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),Z1952,Z2588⟩,⟨⟨Z558,(R (R Z4094 u32 32) u96 96),Z558,Z558⟩,(R u60 (R u26 Z1379 26) 60),(R (R Z2140 u58 58) u170 170),Z2764⟩,⟨(R u71 Z721 71),(R Z1583 u96 96),Z2315,(R u121 Z2933 121)⟩,⟨(R Z973 u148 148),(R Z1820 u164 164),Z2411,Z3323⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,(R u71 Z1997 71),Z2647⟩,⟨⟨(R Z601 u5 5),Z4118,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u61 61) u157 157),Z2168,Z2786⟩,⟨(R (R Z786 u72 72) u96 96),(R u65 Z1675 65),Z2339,Z3158⟩,⟨Z1001,Z1840,Z2463,Z3386⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4036,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1255 121),Z2043,(R u115 Z2683 115)⟩,⟨⟨(R u6 Z635 6),Z4149,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,(R u43 Z2230 43),Z2808⟩,⟨(R u65 Z834 65),(R Z1716 u2 2),Z2359,(R Z3208 u125 125)⟩,⟨Z1043,Z1880,(R u57 Z2497 57),Z3469⟩⟩⟩,⟨⟨⟨⟨Z187,Z3635,Z187,Z187⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4078,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2083 57),(R (R Z2750 u119 119) u125 125)⟩,⟨Z686,Z1552,Z2280,Z2903⟩,⟨(R (R Z924 u3 3) u51 51),(R (R Z1769 u3 3) u51 51),(R u43 Z2388 43),Z3298⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2592⟩,⟨⟨Z564,(R (R Z4100 u32 32) u96 96),Z564,Z564⟩,(R u60 (R u26 Z1391 26) 60),Z2154,Z2768⟩,⟨(R u71 Z729 71),Z1640,(R Z2326 u125 125),(R u121 Z2938 121)⟩,⟨Z980,Z1826,Z2422,Z3351⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4019 u32 32) u96 96),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1213 u72 72) u96 96),Z2011,(R u60 Z2661 60)⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1457,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2791⟩,⟨(R u1 Z795 1),(R u65 Z1684 65),Z2343,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1013,Z1848,Z2471,Z3413⟩⟩,⟨⟨⟨Z460,Z4041,Z460,Z460⟩,(R u121 Z1261 121),Z2051,Z2692⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,(R u60 Z2235 60),Z2815⟩,⟨(R u26 Z847 26),Z1722,Z2363,Z3231⟩,⟨(R Z1053 u69 69),Z1886,(R u121 (R u115 Z2516 115) 121),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1067 6),(R Z1900 u69 69),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z480,Z4063,Z480,Z480⟩,(R u26 Z1286 26),(R Z2062 u72 72),Z2704⟩,⟨(R u70 Z661 70),Z1517,(R u60 Z2240 60),Z2859⟩,⟨(R Z868 u2 2),Z1731,Z2369,Z3243⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3651,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,(R u70 Z1940 70),Z2573⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1371,(R u121 Z2109 121),Z2755⟩,⟨(R u7 Z697 7),Z1573,(R (R Z2301 u61 61) u173 173),(R Z2910 u119 119)⟩,⟨(R u115 Z933 115),(R (R Z1794 u67 67) u107 107),(R u43 Z2394 43),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3816,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u7 Z1976 7),(R u115 Z2636 115)⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),Z2161,Z2777⟩,⟨Z746,(R u1 Z1653 1),Z2331,(R u121 Z2977 121)⟩,⟨Z992,Z1831,(R Z2433 u107 107),Z3375⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4027,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u57 (R u26 Z1223 26) 57),Z2023,Z2666⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1468,Z2223,Z2797⟩,⟨(R u1 Z811 1),Z1698,Z2352,Z3198⟩,⟨Z1031,Z1863,Z2483,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),Z1905,Z2541⟩,⟨⟨(R u43 Z493 43),Z4069,(R u43 Z493 43),(R u43 Z493 43)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u57 Z2070 57),(R (R Z2722 u61 61) u181 181)⟩,⟨(R u70 Z670 70),(R (R Z1533 u90 90) u96 96),Z2262,(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z892 u66 66) u90 90),(R Z1742 u66 66),Z2377,(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3689,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2581⟩,⟨⟨(R Z552 u140 140),(R (R Z4090 u32 32) u96 96),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1375,Z2126,Z2760⟩,⟨(R u7 Z706 7),Z1579,Z2306,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u115 Z942 115),Z1803,(R u43 Z2399 43),Z3319⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3825,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1988 71),(R u115 Z2644 115)⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1433,Z2165,Z2783⟩,⟨Z769,(R Z1661 u161 161),Z2335,(R u121 (R u115 Z3036 115) 121)⟩,⟨Z998,Z1836,(R (R Z2456 u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨Z434,Z4033,Z434,Z434⟩,(R u57 Z1231 57),(R Z2034 u8 8),(R u115 Z2677 115)⟩,⟨⟨(R Z631 u69 69),Z4145,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),(R u43 Z2227 43),Z2803⟩,⟨(R u65 Z826 65),Z1707,Z2356,(R Z3205 u125 125)⟩,⟨Z1037,(R Z1875 u5 5),Z2488,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3613,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z2551⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,(R (R Z1344 u59 59) u155 155),(R u57 (R u43 Z2078 43) 57),Z2736⟩,⟨(R u70 Z677 70),Z1547,(R (R Z2274 u107 107) u124 124),Z2899⟩,⟨Z898,Z1746,Z2384,(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3743,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1130 7),Z1958,Z2589⟩,⟨⟨Z559,(R (R Z4095 u32 32) u96 96),Z559,Z559⟩,(R u60 Z1385 60),(R (R Z2141 u58 58) u170 170),Z2765⟩,⟨(R u71 Z723 71),(R Z1584 u96 96),Z2317,(R u121 Z2934 121)⟩,⟨(R Z975 u148 148),(R Z1823 u164 164),Z2412,Z3325⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4015,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1196,(R u71 Z1999 71),(R u60 Z2658 60)⟩,⟨⟨(R Z602 u5 5),Z4119,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1454 u61 61) u157 157),Z2169,Z2787⟩,⟨(R (R Z789 u72 72) u96 96),(R u65 Z1676 65),Z2340,Z3178⟩,⟨Z1002,Z1841,Z2464,Z3388⟩⟩,⟨⟨⟨Z448,Z4037,Z448,Z448⟩,(R u121 Z1257 121),Z2045,Z2685⟩,⟨⟨(R u6 Z638 6),Z4151,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1486 26),(R u60 (R u43 Z2231 43) 60),Z2809⟩,⟨(R u65 Z835 65),(R Z1717 u2 2),Z2360,(R Z3209 u125 125)⟩,⟨Z1045,Z1881,(R u57 Z2505 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3641,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u6 Z1925 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4079,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1353,(R u121 Z2096 121),(R Z2751 u125 125)⟩,⟨(R u7 Z688 7),Z1553,Z2283,(R Z2906 u119 119)⟩,⟨Z926,Z1773,(R u43 Z2389 43),Z3304⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3767,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2593⟩,⟨⟨Z572,(R (R Z4101 u32 32) u96 96),Z572,Z572⟩,(R u60 Z1395 60),Z2157,Z2770⟩,⟨(R u71 Z730 71),(R u1 Z1644 1),(R Z2327 u125 125),(R u121 Z2942 121)⟩,⟨Z981,Z1827,Z2424,Z3352⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4020,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1214 u72 72) u96 96),Z2014,(R u60 Z2662 60)⟩,⟨⟨Z613,Z4133,Z613,Z613⟩,Z1460,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2792⟩,⟨(R u1 Z798 1),(R u65 Z1685 65),Z2345,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z1019,Z1850,Z2475,Z3415⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4043,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R Z1263 u90 90),Z2054,(R Z2699 u124 124)⟩,⟨⟨(R u6 Z648 6),Z4161,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1491,Z2236,Z2820⟩,⟨(R u26 Z854 26),Z1724,Z2365,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z1055 u69 69),Z1889,(R u121 Z2519 121),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R Z1901 u69 69),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u43 Z481 43),(R (R Z4064 u32 32) u96 96),(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z2063 u72 72),Z2707⟩,⟨(R u70 Z664 70),(R (R Z1528 u90 90) u96 96),(R u60 Z2242 60),Z2860⟩,⟨Z875,Z1733,Z2371,Z3244⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2578⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,Z1372,(R Z2112 u107 107),Z2756⟩,⟨(R u7 Z700 7),Z1575,(R (R Z2302 u61 61) u173 173),(R u57 Z2926 57)⟩,⟨Z935,Z1799,(R u43 Z2395 43),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1170,(R u7 Z1977 7),(R (R u115 Z2641 115) u119 119)⟩,⟨⟨Z578,Z4109,Z578,Z578⟩,Z1428,Z2162,Z2780⟩,⟨Z752,(R u1 Z1655 1),Z2332,(R u121 Z2978 121)⟩,⟨Z994,Z1832,(R Z2434 u107 107),Z3376⟩⟩,⟨⟨⟨Z425,Z4028,Z425,Z425⟩,(R u57 (R u26 Z1225 26) 57),Z2025,(R u60 Z2667 60)⟩,⟨⟨Z625,Z4140,Z625,Z625⟩,Z1471,(R u43 Z2224 43),Z2800⟩,⟨(R Z814 u145 145),Z1699,Z2353,Z3199⟩,⟨Z1032,Z1866,Z2484,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u6 Z1912 6),Z2545⟩,⟨⟨(R Z495 u3 3),Z4070,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u57 Z2072 57),(R (R Z2724 u61 61) u181 181)⟩,⟨(R u70 Z673 70),Z1534,Z2264,(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z895 u66 66) u90 90),(R Z1743 u66 66),Z2381,(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3690,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2583⟩,⟨⟨(R Z553 u140 140),(R (R Z4091 u32 32) u96 96),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1377 26),Z2135,Z2761⟩,⟨(R u71 Z714 71),(R Z1581 u96 96),Z2311,(R u121 Z2930 121)⟩,⟨(R Z945 u67 67),Z1804,(R u43 Z2401 43),Z3320⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3854,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z1991 71),(R (R u115 Z2645 115) u119 119)⟩,⟨⟨Z596,Z4115,Z596,Z596⟩,(R (R Z1450 u61 61) u157 157),Z2166,Z2784⟩,⟨Z772,(R u65 Z1670 65),Z2336,(R u121 Z3038 121)⟩,⟨Z999,Z1837,(R (R Z2458 u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4034,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u57 Z1234 57),Z2039,(R u115 Z2679 115)⟩,⟨⟨(R Z632 u69 69),Z4146,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1479 u125 125),(R u43 Z2228 43),Z2804⟩,⟨(R u65 Z830 65),Z1710,Z2357,(R Z3206 u125 125)⟩,⟨Z1039,(R Z1876 u5 5),(R u57 Z2493 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3632,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),(R u6 Z1921 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,(R (R Z1345 u59 59) u155 155),(R u57 (R u43 Z2080 43) 57),(R (R Z2747 u119 119) u125 125)⟩,⟨(R u70 Z679 70),Z1549,Z2276,Z2900⟩,⟨Z900,(R u43 Z1748 43),Z2385,Z3292⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u7 Z1962 7),Z2590⟩,⟨⟨Z560,(R (R Z4097 u32 32) u96 96),Z560,Z560⟩,(R u26 Z1389 26),(R (R Z2142 u58 58) u170 170),Z2766⟩,⟨(R u71 Z726 71),(R Z1585 u96 96),(R Z2323 u125 125),(R u121 Z2936 121)⟩,⟨(R Z976 u148 148),(R Z1824 u164 164),Z2416,Z3327⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4017,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u71 Z2002 71),Z2659⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1455,(R u43 Z2185 43),Z2788⟩,⟨(R (R Z790 u72 72) u96 96),(R u65 Z1679 65),Z2341,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1003,Z1846,Z2467,Z3390⟩⟩,⟨⟨⟨Z451,Z4039,Z451,Z451⟩,(R u121 Z1258 121),Z2048,Z2686⟩,⟨⟨(R u6 Z642 6),Z4152,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1487 26),(R u60 (R u43 Z2233 43) 60),Z2810⟩,⟨Z840,Z1720,Z2361,Z3210⟩,⟨Z1048,Z1883,(R u57 Z2506 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3642,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R Z1926 u166 166),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4081,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1359,(R u121 Z2098 121),(R (R Z2752 u119 119) u125 125)⟩,⟨(R u7 Z691 7),(R Z1555 u32 32),(R (R Z2297 u61 61) u173 173),(R Z2907 u119 119)⟩,⟨(R u115 Z928 115),(R u115 Z1775 115),Z2390,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z368,Z3769,Z368,Z368⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R u115 Z2624 115)⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,Z1409,Z2158,Z2771⟩,⟨(R u71 Z732 71),(R u1 Z1647 1),(R Z2328 u125 125),(R u121 Z2943 121)⟩,⟨Z983,Z1828,(R Z2429 u107 107),Z3353⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4021,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1215 u72 72) u96 96),Z2017,Z2663⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1462,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2793⟩,⟨(R u1 Z802 1),Z1687,Z2346,Z3195⟩,⟨Z1022,Z1851,Z2478,Z3417⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4044,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u26 Z1274 26),(R Z2059 u72 72),Z2700⟩,⟨⟨(R u6 Z650 6),Z4163,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1499 26),(R u60 Z2237 60),Z2821⟩,⟨(R u26 Z856 26),Z1725,Z2366,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z1056 u69 69),Z1890,(R u121 Z2522 121),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3524,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1074 6),(R Z1902 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u43 Z484 43),Z4066,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2064,Z2712⟩,⟨(R u70 Z667 70),(R (R Z1529 u90 90) u96 96),(R u60 Z2243 60),Z2862⟩,⟨Z878,Z1736,Z2372,Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2579⟩,⟨⟨(R Z550 u140 140),Z4088,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1373,Z2117,Z2758⟩,⟨(R u7 Z701 7),Z1576,Z2303,(R u57 Z2927 57)⟩,⟨(R u115 Z937 115),Z1800,Z2396,Z3317⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1176,(R u7 Z1978 7),(R (R u115 Z2642 115) u119 119)⟩,⟨⟨Z579,Z4111,Z579,Z579⟩,Z1430,Z2163,Z2781⟩,⟨(R (R Z760 u8 8) u32 32),(R u1 Z1656 1),Z2333,(R u121 Z2980 121)⟩,⟨Z995,Z1833,Z2435,Z3378⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4030,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u57 (R u26 Z1226 26) 57),Z2028,(R u115 Z2674 115)⟩,⟨⟨(R Z627 u69 69),Z4142,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),(R u43 Z2225 43),Z2801⟩,⟨(R u65 Z821 65),Z1701,Z2354,Z3200⟩,⟨Z1034,Z1869,Z2485,Z3430⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3606,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),(R u6 Z1914 6),Z2547⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,Z1322,(R u57 Z2074 57),(R (R Z2725 u61 61) u181 181)⟩,⟨(R u70 Z674 70),Z1545,Z2267,(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R Z896 u66 66) u90 90),(R Z1744 u66 66),Z2382,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),Z2586⟩,⟨⟨Z556,(R (R Z4093 u32 32) u96 96),Z556,Z556⟩,(R u26 Z1378 26),(R (R Z2138 u58 58) u170 170),Z2762⟩,⟨(R u71 Z720 71),(R Z1582 u96 96),Z2313,(R u121 Z2932 121)⟩,⟨Z951,Z1806,Z2410,Z3321⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,(R u71 Z1993 71),(R (R u115 Z2646 115) u119 119)⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,(R (R Z1451 u61 61) u157 157),Z2167,Z2785⟩,⟨Z778,(R u65 Z1673 65),Z2337,(R u121 (R u115 Z3040 115) 121)⟩,⟨Z1000,Z1839,(R (R Z2460 u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u26 Z440 26),(R (R Z4035 u32 32) u96 96),(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 Z1235 57),Z2042,(R u115 Z2680 115)⟩,⟨⟨Z633,Z4148,Z633,Z633⟩,(R Z1480 u125 125),(R u60 (R u43 Z2229 43) 60),Z2805⟩,⟨(R u65 Z832 65),(R Z1715 u2 2),Z2358,(R Z3207 u125 125)⟩,⟨Z1041,Z1879,(R u57 Z2496 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3633,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4077 u32 32) u96 96),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2081 57),(R (R Z2748 u119 119) u125 125)⟩,⟨Z682,Z1550,Z2278,Z2902⟩,⟨Z903,(R u43 Z1751 43),(R u43 Z2387 43),Z3293⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2591⟩,⟨⟨Z563,(R (R Z4098 u32 32) u96 96),Z563,Z563⟩,(R u60 (R u26 Z1390 26) 60),Z2150,Z2767⟩,⟨(R u71 Z727 71),Z1586,(R Z2325 u125 125),(R u121 Z2937 121)⟩,⟨(R Z977 u148 148),(R Z1825 u164 164),Z2418,Z3328⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4018,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1210 u72 72) u96 96),(R Z2005 u119 119),Z2660⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1456,(R u43 Z2188 43),Z2790⟩,⟨Z792,(R u65 Z1682 65),Z2342,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1004,Z1847,Z2469,Z3412⟩⟩,⟨⟨⟨Z454,Z4040,Z454,Z454⟩,(R u121 Z1260 121),Z2049,Z2689⟩,⟨⟨(R u6 Z644 6),Z4158,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1488 26),Z2234,Z2814⟩,⟨Z845,Z1721,Z2362,Z3211⟩,⟨(R Z1051 u69 69),Z1884,(R Z2511 u51 51),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3644,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2568⟩,⟨⟨Z527,Z4082,Z527,Z527⟩,Z1369,(R u121 Z2100 121),Z2753⟩,⟨(R u7 Z694 7),Z1571,(R (R Z2299 u61 61) u173 173),(R Z2908 u119 119)⟩,⟨Z929,(R u115 Z1778 115),Z2392,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3773,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R u115 Z2629 115)⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),Z2159,Z2775⟩,⟨Z735,(R u1 Z1649 1),Z2329,(R u121 Z2944 121)⟩,⟨Z987,Z1829,(R Z2430 u107 107),Z3372⟩⟩,⟨⟨⟨Z417,Z4024,Z417,Z417⟩,Z1216,Z2019,(R u60 Z2664 60)⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1465,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2794⟩,⟨(R u1 Z806 1),Z1693,Z2348,Z3196⟩,⟨(R Z1025 u5 5),Z1852,Z2480,Z3420⟩⟩,⟨⟨⟨Z474,Z4046,Z474,Z474⟩,(R u26 Z1275 26),(R Z2060 u72 72),Z2701⟩,⟨⟨(R u6 Z651 6),Z4164,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1500 26),Z2238,(R Z2829 u51 51)⟩,⟨(R u26 Z860 26),Z1727,Z2367,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1057,Z1892,(R u121 Z2523 121),Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311890 ok2311890)

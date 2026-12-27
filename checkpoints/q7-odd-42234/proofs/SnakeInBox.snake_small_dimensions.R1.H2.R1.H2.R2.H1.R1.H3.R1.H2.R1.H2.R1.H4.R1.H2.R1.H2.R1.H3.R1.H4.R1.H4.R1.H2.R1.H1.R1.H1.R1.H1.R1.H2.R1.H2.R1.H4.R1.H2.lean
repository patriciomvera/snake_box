import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9445818464107209818288) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 3473789) (lf 3020234789) (lf 3020234789)) (lf 33539064504349) (lf 14899789974)) (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 15033491552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 69825364451359)) (node (node (lf 6715326495144419672198) (lf 3244315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (lf 127007083520195) (lf 13208337187768711561254)) (node (node (lf 14832607389) (lf 3490121) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 139654620758136) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 8389500973))) (node (node (node (lf 1089541) (lf 8121024568) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 10200743941) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 104576584825608357357961290)) (node (node (lf 401425) (lf 141303956250817) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12080783412) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238779568160) (lf 140202699612319)) (node (node (lf 828746454143238280) (lf 3457321) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 7047274537)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (lf 66524816023577) (lf 14966972619) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 14020088513050138345532) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 68725987057755)) (node (node (lf 84672462880915) (lf 3293443) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3473717) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 123158187999296) (lf 31339638579237) (lf 31339638579237)) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 87046201075363972919820304) (lf 3424613) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136902151184565) (lf 123709085573325) (lf 17114718415))) (node (node (node (lf 9887797121271134814212) (lf 1720444884832075838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 10201653272) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216672799) (lf 139103053766861)) (node (node (lf 810733705035423876) (lf 3293453) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 131951596797976) (lf 7449468967) (lf 7449468967)) (lf 5167947843) (lf 7315677221)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930791) (lf 136354072559706) (lf 34638441930791) (lf 34638441930791)) (lf 7315529805) (lf 16040960203)) (node (node (lf 3422855203) (lf 3457393) (lf 3422855203) (lf 3422855203)) (lf 94905178115550791936065562) (lf 6107586579) (lf 132507192107241)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 991305)) (node (node (lf 1433745) (lf 141304358969569) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 16107233392) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 123710025195727)) (node (node (lf 2214797333) (lf 3211553) (lf 2214797333) (lf 2214797333)) (node (lf 62126769446953) (lf 119858847760436) (lf 62126769446953) (lf 62126769446953)) (lf 13893165251) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (lf 66524816023607) (lf 7449747535) (lf 16175177901))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 12080021509) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 104576584816600607743361050)) (node (node (lf 1450129) (lf 9482770506747171700928) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 12483436602) (lf 4094009387) (lf 4094009387)) (lf 106115691421873) (lf 1843297)) (node (node (lf 32437673631771) (lf 3244331) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 139650191573046) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035209) (lf 66527500755017)) (node (node (lf 14966579351) (lf 3277151) (lf 14966579351) (lf 14966579351)) (lf 106115288719541) (lf 16040845519) (lf 16175194343))) (node (node (node (lf 79791760533807327459983364) (lf 17249050845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 16107044869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 6241869853)) (node (node (lf 3556941843) (lf 3449251) (lf 3556941843) (lf 3556941843)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 5033730115) (lf 1153045214564941984)) (node (node (lf 102815008776339) (lf 3408183) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (lf 13758980291) (lf 136904835915977)) (node (node (lf 123708011454623) (lf 3359079) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 123709085556937) (lf 9372026984762097385646))) (node (node (node (lf 1286277) (lf 14093884496544365527102) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 12080701492) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 1135030266232520908)) (node (node (lf 30238650327059) (lf 3244303) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 630853) (lf 1603340847951921188)) (node (node (lf 6241361941) (lf 3375425) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 131956428636256) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100344827939109294114947140) (lf 15973843146)) (node (node (lf 6644097059) (lf 3424627) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 6241804357) (lf 141303419363561)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3506559) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 6510157849)) (node (node (lf 1695879) (lf 141304358772929) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 16912539772) (lf 11745468587) (lf 11745468587)) (lf 9371806279240076607646) (lf 17114603743)) (node (node (lf 101715631349911) (lf 3227941) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645356941328) (lf 136351522422836) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3244369) (lf 6375596059) (lf 6375596059)) (lf 35737953542185) (lf 6375989319) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 8389615675) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472885) (lf 122610245001371)) (node (node (lf 1812111379) (lf 9482761497348356702400) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 13422960712) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 6510338081)) (node (node (lf 50031738724379) (lf 3211569) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 7584161865)) (node (node (lf 53328528793629) (lf 3408225) (lf 53328528793629) (lf 53328528793629)) (lf 106115288719529) (lf 62128917192783) (lf 140203907735783))) (node (node (node (lf 7379382255801213173892) (lf 16980353213) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 6510321693)) (node (node (lf 3557007381) (lf 3383707) (lf 3557007381) (lf 3557007381)) (node (lf 3288719403) (lf 98966247473176) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 843875)) (node (node (lf 837756402579759250) (lf 3178809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 126457259802696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14698537163) (lf 136905372803241)) (node (node (lf 123708011454617) (lf 3539303) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433495704) (lf 8265082710607389065360) (lf 62129722695729))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 12483354682) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372703) (lf 1135030266232406172)) (node (node (lf 10268893331) (lf 3391763) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 112163408068740) (lf 1892455)) (node (node (lf 10537361557) (lf 3522881) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168998) (lf 131956831289446) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 15973564586)) (node (node (lf 11476967587) (lf 3252619) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 761877) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 2072757) (lf 1335443) (lf 1335443)) (node (lf 810742502202318980) (lf 139269) (lf 810742502202318980) (lf 810742502202318980)) (lf 95509714830349899919622172) (lf 1794139)) (node (node (lf 927837191354318982) (lf 141304224686305) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 35738356162593) (lf 14967070927)) (node (node (lf 101715631349897) (lf 3309863) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 105565330604086) (lf 132503030849705) (lf 132503030849705)) (lf 4899528713) (lf 1908841)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (lf 66524279119913) (lf 14027448519) (lf 62129856897103))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 13422362629) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697964) (lf 120960977551514)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 15033573472) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3277107) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 138550948364346) (lf 3959840803) (lf 3959840803)) (lf 50032947060803) (lf 7047028777)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297257) (lf 101553310987325458780586000) (lf 140203907735727))) (node (node (node (lf 630801) (lf 69827243663455) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 139271) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705591) (lf 8389369885)) (node (node (lf 99516339626131) (lf 3178765) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 109961363914776) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 6913024035)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 12148056213) (lf 139651399532616) (lf 12148056213) (lf 12148056213)) (lf 5436448843) (lf 1117024664621465768)) (node (node (lf 8265006124671624741008) (lf 3342703) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 34638576115739) (lf 745555) (lf 111225344864161882050265136))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 13422878792) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309487) (lf 53332690034719)) (node (node (lf 100615985488019) (lf 3277079) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 12684894365) (lf 3211591) (lf 12684894365) (lf 12684894365)) (node (lf 104465886920854) (lf 136355548954736) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 7584194605)) (node (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 1818822) (lf 141303419314385))))) (node (node (node (node (node (lf 286727) (lf 9445818464106941382832) (lf 286727) (lf 286727)) (node (lf 3557105701) (lf 3506557) (lf 3557105701) (lf 3557105701)) (lf 68723570860085) (lf 794697)) (node (node (lf 647215) (lf 141304359002337) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 12913153249393756454942)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 102266661453876) (lf 35737416605737) (lf 35737416605737)) (lf 13893181639) (lf 13208364209916567142438)) (node (node (lf 8117414157133615939732) (lf 3162443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 5436465227) (lf 13429788193594314162220))) (node (node (node (lf 73733) (lf 17249018089) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 10201636888) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 104575551798932480008470554)) (node (node (lf 663569) (lf 141303956119745) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 12214255633) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 17114587343)) (node (node (lf 828750302635278472) (lf 3522857) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607913) (lf 131953610063926) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 66528037642343)) (node (node (lf 12819095707) (lf 3440987) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 16040714443) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 14020088513050138345532) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 15033475168) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 53332555816989)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 9445602263833815416992) (lf 123709890896033)) (node (node (lf 102814874558611) (lf 3506485) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 126456722931776) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 123705863954589) (lf 3457381) (lf 123705863954589) (lf 123705863954589)) (lf 101716973658265) (lf 123709085573321) (lf 17114718383))) (node (node (node (lf 1286289) (lf 1720444884831944766) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 139103053766813)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 565315) (lf 7315726405)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 6241755205) (lf 16040960171)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 94905178124557991190806554) (lf 761939) (lf 141303419363565)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 598041)) (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 16643981319) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751548574) (lf 140202833862875)) (node (node (lf 3825410069) (lf 3277089) (lf 3825410069) (lf 3825410069)) (node (lf 91880723694654925561987088) (lf 123157382692916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3440973) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 5302214727) (lf 16980484301))) (node (node (node (lf 1122437) (lf 140754200363192) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 122610379350219)) (node (node (lf 1712273) (lf 9482770506747171569856) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 12885426193) (lf 7315234859) (lf 7315234859)) (lf 106115691421857) (lf 53332690051153)) (node (node (lf 50029859676187) (lf 3260715) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (lf 1044949476249747652) (lf 66527500754985)) (node (node (lf 14966841503) (lf 3318163) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 8781650092566125297862) (lf 17114734831))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 16107217008) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956091) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 5570601027) (lf 9445746397716005126304)) (node (node (lf 120407194820755) (lf 3424567) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14698520779) (lf 136904835915945)) (node (node (lf 106113677893785) (lf 3408231) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 132505178579145) (lf 1974385))) (node (node (node (lf 1417349) (lf 141304358887647) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 12214255623) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405471) (lf 1008927827197264028)) (node (node (lf 10256524826167014998022) (lf 3260687) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 1603338648525766692)) (node (node (lf 6241624093) (lf 3408193) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835849238) (lf 136354475212896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 15973843114)) (node (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 105015911211163) (lf 6241804309) (lf 132507192074449)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 3539327) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570810925) (lf 8120967193)) (node (node (lf 1433759) (lf 141304224751857) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 17046683655) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 15101321375)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 127558852591782)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 35737953542169) (lf 7449731143) (lf 1135039063399170220))) (node (node (node (lf 73735) (lf 8523833435) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472877) (lf 122060556427466)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 14630469649) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 6510321697)) (node (node (lf 50029859659795) (lf 3244337) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (lf 1044949476249747592) (lf 7584161833)) (node (node (lf 35736342749209) (lf 3440993) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 62127843418185) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 139104127525053) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061863) (lf 16912523388) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956079) (lf 68725987057741)) (node (node (lf 83417800140907063963435012) (lf 3178761) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 100065759117336) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 811075)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 131954818023496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14698504387) (lf 132506789159081)) (node (node (lf 7084274890716363292816) (lf 3342701) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405299277976) (lf 8855378520966094717072) (lf 62129722499121))) (node (node (node (lf 1679533) (lf 140754603065566) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 12885426183) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117047) (lf 1826911)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 112163609419908) (lf 61029942616163)) (node (node (lf 12684861595) (lf 3547567) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168982) (lf 136354877866086) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 1941613)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 103366643761306) (lf 565269) (lf 132507057856689)))) (node (node (node (node (lf 1597587) (lf 16913465524) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 51133398278171)) (node (node (lf 1187857) (lf 141304224686273) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 11274616849) (lf 11745452195) (lf 11745452195)) (lf 35738221944865) (lf 17114587355)) (node (node (lf 6789122479188201341064) (lf 3375401) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 109963377180726) (lf 132504104607919) (lf 132504104607919)) (lf 5436416069) (lf 7584161895)) (node (node (lf 10805829783) (lf 3490133) (lf 10805829783) (lf 10805829783)) (lf 66524279119897) (lf 14966989007) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 1711436586065690716) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697948) (lf 122060489179290)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545776) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3375413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 139650460008506) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 66528037642313)) (node (node (lf 53330676293657) (lf 3539297) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297241) (lf 101553901283135817486237712) (lf 17114718439))) (node (node (node (lf 368645) (lf 69827243532351) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 1187847) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705583) (lf 123709890977997)) (node (node (lf 99516339658901) (lf 3195149) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 7315726435)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 1080992019110232232)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665770) (lf 680003) (lf 13577312605488510795824))) (node (node (node (lf 647185) (lf 1153061708313116862) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 14630469639) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309471) (lf 69825498701903)) (node (node (lf 10671546515) (lf 3375385) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 2751766563) (lf 3391869) (lf 2751766563) (lf 2751766563)) (lf 35738222026781) (lf 1818774) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 286739) (lf 9445818463007429755056) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 3539325) (lf 3557138469) (lf 3557138469)) (lf 68723570860077) (lf 991329)) (node (node (lf 9961593105864873607174) (lf 141304359002305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 12913288357932668928030)) (node (node (lf 1677910037) (lf 3490077) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672361) (lf 105565196386356) (lf 62125695672361) (lf 62125695672361)) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 1302559) (lf 3195211) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 5436465223) (lf 16980517101))) (node (node (node (lf 172037) (lf 17249018041) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 11274616837) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 104576584825608357357961242)) (node (node (lf 1187977) (lf 141303419248833) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 12215001142) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 17114587295)) (node (node (lf 828750302635262088) (lf 3162411) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7084346957107568115856) (lf 136351656640566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 62129454243913)) (node (node (lf 14966579355) (lf 3490139) (lf 14966579355) (lf 14966579355)) (lf 94300641436780481776877592) (lf 14966972615) (lf 13503521126143398363182))) (node (node (node (lf 40134926082057) (lf 1711436585126035516) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 15435874309) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 6241869901)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 1597507) (lf 1153045214564942032)) (node (node (lf 120407060603027) (lf 3522869) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 131954281152576) (lf 29140480991253) (lf 29140480991253)) (lf 13893214411) (lf 132506789404873)) (node (node (lf 106113677910169) (lf 3506533) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280873) (lf 132505178595529) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 14093884496544365527102) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 11275395112) (lf 101716168335525) (lf 101716168335525)) (lf 96114251527134608856825886) (lf 139103322218701)) (node (node (lf 30238247673875) (lf 3162383) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 5167980613) (lf 7315431461)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835947558) (lf 139652607492186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 15906463915)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 680005) (lf 132507192107217)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3441023) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 991257)) (node (node (lf 1302663) (lf 141304358904033) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 16644104312) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588751483038) (lf 123710025195679)) (node (node (lf 84626873552489231146975240) (lf 3178789) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494582086001678942224) (lf 126455917625396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15503777987) (lf 130857454854342)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (lf 66524279136297) (lf 6375989323) (lf 16980484269))) (node (node (node (lf 1220741) (lf 8523849851) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138605) (lf 122610379350171)) (node (node (lf 1204243) (lf 9482770506746634698944) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 12886089792) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 53332690051105)) (node (node (lf 32437539397651) (lf 3309867) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 57731273269289)) (node (node (lf 8191210140627843104918) (lf 3342687) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974297) (lf 1712209) (lf 16175194319))) (node (node (node (lf 110512261243017) (lf 16980484317) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 16643981317) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211759) (lf 68725718605853)) (node (node (lf 1946361877) (lf 3514795) (lf 1946361877) (lf 1946361877)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746499) (lf 1153045214564843680)) (node (node (lf 120409073901723) (lf 3473719) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 119860189937736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 123705863938201) (lf 3424615) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184537) (lf 132506252353741) (lf 62129856946225))) (node (node (node (lf 1679493) (lf 141304358887615) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 12214919222) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117051) (lf 1135030266232520860)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 918844288368394372) (lf 1603340847549022244)) (node (node (lf 85837127663781805736280084) (lf 3440961) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579116744491030) (lf 138553498501216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13758980293) (lf 130857723052202)) (node (node (lf 6644129827) (lf 3506547) (lf 6644129827) (lf 6644129827)) (lf 104466222637226) (lf 5570600981) (lf 132507192074417)))) (node (node (node (node (lf 1335431) (lf 2072825) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 1089543) (lf 810740302977712260) (lf 810740302977712260)) (lf 68723570810909) (lf 8120770585)) (node (node (lf 1695903) (lf 141304224751841) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 17046757502) (lf 11611234467) (lf 11611234467)) (lf 35738356260913) (lf 140202833862863)) (node (node (lf 88520954912905) (lf 3211559) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 139650057355316) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (lf 66524816023605) (lf 7449862223) (lf 1957999))) (node (node (node (lf 188423) (lf 8523833403) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 12885426181) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472861) (lf 122060556427418)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 14630920282) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 53332555735073)) (node (node (lf 50031738740763) (lf 3309873) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 131953878499386) (lf 3691405347) (lf 3691405347)) (lf 1044949476249731208) (lf 8121032777)) (node (node (lf 53330676293663) (lf 3473761) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184567) (lf 62128917192781) (lf 132507192058031))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 17046683653) (lf 57727649128487) (lf 57727649128487)) (lf 69823350956063) (lf 68725987057693)) (node (node (lf 86321931657363) (lf 3211529) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 811043)) (node (node (lf 981886983952629915) (lf 3277113) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 136352864600136) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 8264866511433774596240) (lf 3285391) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1531963) (lf 8855446076609906966672) (lf 13577312605488510992464))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 12886007872) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 53332690034767)) (node (node (lf 10671562903) (lf 3211543) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 61029942616103)) (node (node (lf 14832345243) (lf 3391811) (lf 14832345243) (lf 14832345243)) (node (lf 101167352037526) (lf 138553901154406) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 8389533805)) (node (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (lf 104466155389082) (lf 1531274456344330260) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 1089553) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 52232909905947)) (node (node (lf 139273) (lf 141304224555201) (lf 139273) (lf 139273)) (node (lf 12550791339) (lf 11275477032) (lf 12550791339) (lf 12550791339)) (lf 96716463925156082222497824) (lf 14967070879)) (node (node (lf 720660063086346376) (lf 3408169) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751766697) (lf 119858981978166) (lf 106114751766697) (lf 106114751766697)) (lf 99135754491495030974873608) (lf 8121032807)) (node (node (lf 12819112095) (lf 3227993) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 16040730831) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 1711436586065690684) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 14630469637) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401632412) (lf 1810525)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545760) (lf 141302345490641)) (node (node (lf 87421711769747) (lf 3391797) (lf 87421711769747) (lf 87421711769747)) (node (lf 92484965266054652776169490) (lf 109964048269376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1486230763086635074) (lf 66528037642281)) (node (node (lf 87045020344130017658339344) (lf 3375461) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288703145) (lf 101553901350691461298487312) (lf 16040911055))) (node (node (node (lf 368669) (lf 69826438225983) (lf 368669) (lf 368669)) (node (lf 89464347790445215167578120) (lf 1187975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705567) (lf 139103322218715)) (node (node (lf 702645114753925252) (lf 3244301) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 7047241765)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 1117020816129196200)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 94905178124558541550665754) (lf 679955) (lf 13577312605488242360368))) (node (node (node (lf 253959) (lf 140203706269886) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 69825498701855)) (node (node (lf 12282159251) (lf 3162395) (lf 12282159251) (lf 12282159251)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 12027628456416746422278) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558581) (lf 139654083887216) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 68727060930605)) (node (node (lf 3557072931) (lf 3416479) (lf 3557072931) (lf 3557072931)) (lf 68723839311931) (lf 1622166) (lf 9445818464107210014896))))) (node (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3359103) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860061) (lf 794649)) (node (node (lf 1302673) (lf 141304358969585) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 16107044871) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 15101321435)) (node (node (lf 2214797335) (lf 3522845) (lf 2214797335) (lf 2214797335)) (node (lf 62126769446957) (lf 109963242962996) (lf 62126769446957) (lf 62126769446957)) (lf 15503794375) (lf 131407277777063)) (node (node (lf 2214846491) (lf 3244363) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 6376005711) (lf 16175177933))) (node (node (node (lf 303109) (lf 16712016057) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 11275378728) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021045) (lf 104576584825608357357895706)) (node (node (lf 1319057) (lf 9482770506747171700960) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 12482723857) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 138550679928886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 12819095703) (lf 3211615) (lf 12819095703) (lf 12819095703)) (lf 94300641436780481776779288) (lf 16040714439) (lf 13503584176538181550126))) (node (node (node (lf 79790579942186610048679940) (lf 17249050861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 15436128358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244527) (lf 8389369947)) (node (node (lf 1946329107) (lf 3416479) (lf 1946329107) (lf 1946329107)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 4765294659) (lf 1013431976714698912)) (node (node (lf 120409073885339) (lf 3359031) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 136352327729216) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 123705863954585) (lf 3539301) (lf 123705863954585) (lf 123705863954585)) (lf 136901614280857) (lf 132506252353743) (lf 140203773452463))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 12080021511) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405495) (lf 139103322218653)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 598085) (lf 1603340847951921220)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947542) (lf 126458870415456) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 16040681643)) (node (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 679957) (lf 132507192107185)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311917) (lf 8120967241)) (node (node (lf 1433735) (lf 141304358904001) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 16912449543) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 15101321423)) (node (node (lf 88520954929301) (lf 3195173) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15503843527) (lf 130857454854310)) (node (node (lf 4228112411) (lf 3211601) (lf 4228112411) (lf 4228112411)) (lf 66524279136281) (lf 7449731147) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 8389615707) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138589) (lf 121510733373595)) (node (node (lf 1543675923) (lf 9482770504547611443392) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 13422362641) (lf 4094042157) (lf 4094042157)) (lf 106115557171377) (lf 6510338129)) (node (node (lf 50029725442067) (lf 3178801) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 8121098345)) (node (node (lf 1318945) (lf 3375457) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 62127843434569) (lf 16175194287))) (node (node (node (lf 6198790635083801870468) (lf 16980484285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 8389402717)) (node (node (lf 3556974613) (lf 3547567) (lf 3556974613) (lf 3556974613)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 1153045214430625952)) (node (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 123158724870216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198019) (lf 136905372803273)) (node (node (lf 123708011454621) (lf 3457383) (lf 123708011454621) (lf 123708011454621)) (lf 136901614182553) (lf 132506252353737) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 141304358756543) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372719) (lf 1135028616763637916)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 105564391079976) (lf 12819226795) (lf 12819226795)) (lf 109964384813188) (lf 1603340847951675428)) (node (node (lf 10805813403) (lf 3473729) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 15839346858)) (node (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (lf 104466222637210) (lf 761925) (lf 141303419347177)))) (node (node (node (node (lf 1597575) (lf 2039989) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 1106053) (lf 810742502000967812) (lf 810742502000967812)) (lf 95507501207548606221221916) (lf 1549304248956157976)) (node (node (lf 1695919) (lf 141304224751809) (lf 1695919) (lf 1695919)) (node (lf 12550774955) (lf 10200743953) (lf 12550774955) (lf 12550774955)) (lf 35738356260897) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3227943) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 102266795671606) (lf 106114751783081) (lf 106114751783081)) (lf 5436416071) (lf 130857387475110)) (node (node (lf 6375858207) (lf 3391829) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 14027448523) (lf 69826572574823))) (node (node (node (lf 319495) (lf 8255135803) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 12885991488) (lf 127004935774371) (lf 127004935774371)) (lf 7084401006900703232156) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 15033171985) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 12986944728738600452128)) (node (node (lf 50031738707987) (lf 3227955) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 136351925076026) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 8121032745)) (node (node (lf 35736342732825) (lf 3490145) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 62128917192777) (lf 140203907735759))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 57727649128485) (lf 17046741118) (lf 57727649128485) (lf 57727649128485)) (lf 34638576148511) (lf 8389369933)) (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 6913024067)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 12685058213) (lf 138551887888456) (lf 12685058213) (lf 12685058213)) (lf 1679437) (lf 1117024664621465800)) (node (node (lf 8265006124671624773776) (lf 3309935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064487963) (lf 8855446076609906933904) (lf 13577312605488510992432))) (node (node (node (lf 253969) (lf 140754602934462) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 13422362631) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 69825498701915)) (node (node (lf 12282175639) (lf 3227927) (lf 12282175639) (lf 12282175639)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 10805813397) (lf 3162439) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 7584194637)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 14966907031) (lf 132507057660081)))) (node (node (node (node (lf 873787397950718084) (lf 8121032761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 1187973) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 67626341195803)) (node (node (lf 270353) (lf 141303956250849) (lf 270353) (lf 270353)) (node (lf 12550758563) (lf 12080021521) (lf 12550758563) (lf 12550758563)) (lf 11806208975238779568176) (lf 140202699612367)) (node (node (lf 828750302635278484) (lf 3424553) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030833321) (lf 123157516910646) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 7047274569)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (lf 66524816023593) (lf 13893198023) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 1711436586065559612) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 14630821978) (lf 100617059360931) (lf 100617059360931)) (lf 9298010295745849426076) (lf 6510321755)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595480224) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3424565) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 1486237360290627659) (lf 62129453998121)) (node (node (lf 87046200935750735069642768) (lf 3391845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703129) (lf 114912858317001) (lf 16040911023))) (node (node (node (lf 630829) (lf 1720444884832075870) (lf 630829) (lf 630829)) (node (lf 89464347826474012186542088) (lf 10200743943) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216672815) (lf 123709890977949)) (node (node (lf 810733704834072708) (lf 3260685) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 126454038577176) (lf 4228243495) (lf 4228243495)) (lf 4899512387) (lf 7315677253)) (node (node (lf 6241361947) (lf 3178813) (lf 6241361947) (lf 6241361947)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 94905178124558541550600218) (lf 6107586627) (lf 13577312604388730732592))) (node (node (node (lf 647175) (lf 141304359002361) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 15033171975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 12282224791) (lf 3195163) (lf 12282224791) (lf 12282224791)) (node (lf 62125695688745) (lf 139649252048936) (lf 62125695688745) (lf 62125695688745)) (lf 13490512067) (lf 108202919607636519910162470)) (node (node (lf 14832345237) (lf 3424585) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 138555109113976) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 8389501005)) (node (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 14899789974) (lf 8892402629997261095088))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32162c1853c99070bcc04c4be397c6281a640c4f50df531fe49e896a92bf162442f441992be106249ec9fd127931f634385fa937f27f44df4c7b8f2201d248dcbbd123531e6348887698ef141c2ff4c7587ee0fba639c947141225a2638c8610dea2082637c92f11fb27d447e4c6d8356123a635c8630b2a2182473c0850276239c47fc9f711fd31a63ba871b1805319e49d88d1140e218a632c3230981318e34a8c5c98c3171c4004c5f8d2a220c62ec7c110e5316e1fe883e98b3250412f89219196248262bc813127628244f24c558d32314e2a8863a98a310841f74c4f92762344503885e989b14343004c4b93fa27ea624c23d06e9311e34985fa988b2ef449d4c4388da2eca620c8c7139530fe33985fa987b0ea41b94c3b8b9e1b3261cc323098530de3d58872986b0ee41ba4c338aa618ea4a2c8cf128930c64688a0710c130be219807493370eac1ba48cd919a266a616c8c7137e1baa4cbc9fd132d30ae5eb8940985328245034c278d361802612c8bf0275308e320883e984313e437d4c1f8da21baa48bc9f1122d30763d4870e98370f6c4abc8d112ad30660138025069d26064668980982f141c389497b93e225ea60ac08511ce22e4493828c9827224434886cc925710c426148bf920622fc495828c9823240c607c9d51255303619684030695302e195837f044a0d3c3808c099276301e50489c8980b139c3754c038da21ba25fec5a717f9300614f877097ff1ea43b84bfd85ee02625fdc88710e52fe62b8863897ef1edc440887297db2b740678b0a979f0d9437e89cf929a109e4f189ce87cf2fb45b68bcf16de0f9c2138767053a0a7c14b8ab91502290c5fa80990b3e153c2d08601003e21f443980f108da151405d80bf07ca0764424818300e92fd624086a510f92f3e5f68b6d084e0f9c14e829f052e2ae45408a4310662f3c5ad85530aa2152c00f809900ea053c3318bf297db109c1f3829d053e0a5c55c8a81148620b44178b6f16b6154c2a8854b003e026403a8bed029e12040c083ee97e70fbc0d5863497db109c1f3829d053e2ae45408a43105a20bc5b78b5b0aa62fb400f8bf1829e18d25f0c46b07dd2f5e46589c2979b080c57a4ba5844a0d92213c3e7053a0a5c55c8a8114862f5c2138b6f105a20cc5b68b5b029a051c04c8bb900ea1da433085a90c65109e5eb83e7053a0a5c55c8a811486109c5b6882f16b605340a38bed179a01d43198b978afa1da2213c3e717ae0fac2138be110e9109e5d283e7084e1d8c5cb8854974b0f9c5eb83eb15722a045f88bcd034a2e925f8cab9148605d45dc876897df21244394bd795022ae42138bd70c762d6c4198b6f105e2db41f78481179a21cc5f0c8470ed12f5e21383e7053a0a5c5eb8b5b106620bc5b78b6d17c21da43c28b6917de11f42368b1f1682206440a8b0b16d60df45ca4bef884e0fba5f0c87107dd2f5e55c8a81148618e45f68b6f105a2db45eb866300e9109e1f3829d15722a041f48be116de109c5b6882f16b618ec5f6c6a10d3e0262213cbe116de0f9c1f28421084e2d045858be916d220545b5872f17d70e544104be991022f9e3d5887497cb22dc0054be391a226525dfc00b040a2efa5f0c3e707d20a5c55c8a43105a20cc5b68b5b085601d45ebc6610c712f46330807487cf0f9c1f98a8115722f445b78bd7179a1dc43b583e714862f545b6882f16b6154404c8bdf88fe0fd25ebcbd116de0f9c24083f497ab10ac5dc4bd187ce2ae4521882d16da2f441f98bcf905a2db42158bce97a31dbc5dc842b07e50f9e55c8a8114862f440b983e7029a2f1c5e68b6f105a2f3c5b68bb90edd2f1e3b58771059615c403a43e797a205cc55c8a4316b60f9c4178bc697a32ae45218bd5029e050c5ad83ed105e2f445b68bb90ed52f5655c8a8114862f5c0a6814707da2f443b58771177215445b68099105a2f525ebcbd716d62d6c419882f16de2db41f68bd108fa11b43b58b1f16821e141c48bdb972a2da25ebca4315022ae41f681a317a21dac3b8857117ae007c5ed81470aa201d404c82c917bb0bcc0fa4bdb96b620bc5ecc81516d92f5e55c8a810aa6153c5ad809910662f5623f8b6e97a3068c55c8a8114860bdc04c87c10b462dbc3b7882d10662db45ad814717710f9e5ad882f16da20cc5b7876f1572290c1f38173084210a42138b4100ea2c2c2a28bd1034a1dac3d587bb16d22d9c5e98b6b10fe21da5e9c39517312f465ad883316de2ae454080990f861daa5e7cab9148620b44198b6d16b610a42a58074979b1f0c3e080989797239c5e4c06111b722e446d4bc797722db25e2c8b5019222ce459800a9787154c3b74bc180162efe03088b313ea23625deca09128d2eee04285b911ca27d44c64bb98f1a1e2c03a4bb78aa22ed634f86329767106c1f74bb188b221825d7c775175b103441e4bab8a0e17e25cbc819161620545b58885172e0e545a04ba989ce2d3a5d3c54d09b52e964248876974708a41158ba18016021445b89f711cd2e7e4738084919323244ff4b9d89ae1da25cbc88311022da45cc8b9716cd2e6e07b85fc97331c8c4104b9790421c6439d8b4f0a0e17e4435870c972b1cbc4104b93961a1c8c5874b91872a2c625c7cb19171b0e7c5754b8b97122c641ca8b0097130e0c1c48b04970f2e145b9871b16f12e1638e872f16e1) (q (ReplayFast.packedGroup 6 0x27e44f98a091296281c638836a9bab316c1998dd393fe35841b34dd192e6253a69fc4270df530de4638ac11a7e373c4638ac10862223461b4dcf80c6019c3384dcd953203dc5524d1f8da21dd468f48c78862231c6e5c5fb01ee355a69ccd390ed137263ca876a918f10c44638abd1b7b17e428386091561231e5528dc51b622b246de84310c7a17e44638acd104210c405580a700c6019c1c48671155a224436648c7918e2a926e3c3c90971231e3cb882d09ea02a40528a1f14ba20841bd838d071e0e0c54e8a99154218240788ab109fe007c105827d04361c0c4e58775118d371621885fa9b87202c4304dc1810e297408080bf07dd36c66d8865d1b7f181455c4dbd8e7635b45584db1886202ac05380a500c6019c335866f0d9a22646d8889d15822b14556872f0c1a208454c837b071235340928d55154936ee27a85f89b7322043d888729a9f1c643a88d4e9b6f1c6c64e8d5d10c536d63d487fe9b6708dc3874d518886112c6a84d6d8156029438c87231ada14ca4f1ca0f0fba27864f189e09b6322543664d4f9a9e1bf26d7c8990d9936b654e83c3154136ae225886091d323a40424da98f5621e26d3c7bb10e536964408c369b471e544004da1910a33da4dbc9b9136d367e14f83f49b3b1dd43734d9b8c761d9c1fa4d998f5622c26cbc3b5098136564188403107d316e4188c5a9b2702ac0548d9293f71dcc3d58800918f231c4fd883a9b271eac4014d918e3220826c7cc0713f1363641f82031b1728144a2834a9b13281c6c3ca0913b536163e487689b07332c41f4d819076332c42f4d7f989626c26bec0a7014a35ee07b83bb024535e6195834a9aef13d469c4d7581c617f269fc8811a7d33161018c02928f33144a34d7389ba14b2218c06700c610c4348869b0cd5354e10186ea8863354c2188ab9102a18145624d7184a21f5a6b7c7730dcd35b62838abc9ad702ac05285070e9214ca6b4c0cf069d350e11286fc8863354c2188d429883089440986fd1882279a6b3c451198635961b28d63941a35864f9894a9abb28346acc9f31399214e101834b18563012218cacd08622a844298aad1ab22a941c1860d153218245588d5d1041357e3c288049abb02ac05287190a66141c2fb8abd19ea1cac54e4d599aae029c052892b81ee0ecc09148d18f2a1da2429c687156a20cc2ec8d530ce618f41ca8d5d11a2267c50386250c42217c43181270a6e1e54221844b15520fbc429876888631a1c55a86b91aa618f456688330bb23564552892b0ce602a40538d5d11a2281c6618863155a110c21884be9abb35746ab492b8152029c1bd838912562ab26aec9950156029c05288210e32182455885330a6a17dc26e811d018617d26acc0a7014a35643068a991ab703dc0914d59875a355e3068a989aab018c50f80f701fa03726a9c06700c619c4343866e9aa30fbc5544d4f844a2a726a6c0a7014a0dec1d081231531352e1fb883e9a932054564840d04060d4a6a3c4f50a59351640b8aa09a8720545624d418f7621d269fc0ab01521eac3c288009a7b0c243eb4d3b8f2a1ffa69cc7950df525c61218716919f233c4b84d3786660d9a464c8c9138134d62db87de9a6702a405283b9050d34c61d484c29a5f13943734d2d888a0d9a5f2c5db0bba2f0245bc9f7116d22e645c84e317c92f2e5e580849a570cac1b34d29836a113c2524d2787f21282692c395065a0fe41a54d238e9a1c32690c23d06f1236646c80609a3f139c37348b588860fb2459c8b511653476206883e9a37033c1a649d7810a1e9447689ab13ad21962258864930727d44c1443b89ae15b42784439887601bc21c4d198da21ea45b94d17905a20fc4fc88d1140e2ec268ac34f06a20dec1fb84c2985f10d46174d138f6a3446120870e9a1f0ec41b84d0d8a0e2d52685c1cf0cce1b22684c87310ee11dc5fe4cd78a1e335a683c01d0a1a1c3438987b5048d34162bc84f09a071ed44014d01814e02ac3668ab899ff1ce45ac4cfd99fa2d4439c8af699fb1c7c3908af099f719dc5b04cf98336069c25f4bd18cc62f4243dc4750f7221ea67bc47310ed33d61e48cf383a2048a678c5050e1933be34786c499db1ea43864ceb8e8a1c3a674c21b04bd30e60e88c3899cf0c8c25d4ce59066330a671c80505d61fea670c2330505337e28185fc99bb08d41ba4cdb8d1e336628185fe99af1ecc3864cd584361c5a669c21b0e1d334610d8374999f0dec4154ccd9076332e61489f89387205452887190052009c4e14cc98f562fea663c5cf0f521fea4e1c9c30dde1dd45244cc5941226f2661c45110c52f8e5f1885e9983301c4de49c38e321d0c60f8a449197270c43088cb141d118e042846312cb23ac4ea8964997f1dcc65ec2890ed5257e2c3895e99770ef46324cb98a0e14ca477c3bd1871231604288c511dd32de20183dc996b13542884cb3904a0dca658c775107532be0a783f4995b1cac4104923919e248a655c7a110bd247e4f9891e9953327c41f4ca7940e23444de86ea994b141c2fe4c1f8052009c60f4ca38f1e201263dc78f18f532862398c3c993f232449f4c9d8f2e326e36886fa99331b443804c978eea1bba64ac6d10f2e1c6c37e4c9388ce0dca648c23d0e1d323e23e83ee991b26fc48e4c8b8d461f144394c898a0e1c324cdc23d1335321e42f8c29135d) (ReplayFast.packedGroup 6 0x2a5400f49d594f2007a4dcca69003d26ae530801e934b2a1400f49a194ca007a4cfca71003d267653e801e92cf297400f408f811e007a046c08d003d0106020801e807f00fc00f403b8076007a048c091003d00f601e801e80c3259c030400b92ce002a042c9ab010923064d588c091bf275446f48c393aa230a45ec9d5117923ae4f888ea917727c445d498b93e22672488c9f1122123de4f888f691af27c446b498593ee2612493c9f7124d243e4fb890e924b27d4492490593e624124bac9fd13cd134e4fe84d2817327f405c497393fa26824acc9fd12b123c650488f092bb28244cf416d92e605b249cc97312b9238e4dc88e2926f26e44d2481393de204a483c9ed102524164f4881291e3279440948ed93d6204a2b4c98b0ad1134e4ba84d2867b24e419e48eb926e0cf20b6c90702d9238e482816c817323c405c408591da021246fc8eb01090186471806091bb237403048c391be0182005c8c300152306460800a917b22f400548bb9176002a4a7c71b129d11963cb846490a71ce44294cc18da23302683c0171a0d2e8e01b8ba29a3f1c9468f4d0980823422432c83510c93a0e1e78e049d030f3c7114e7f87663782662c721198921ee447887a9a17227468540eb806a03aa187c0a1061d0c36050830c8623028418841bd813e06f20e0c09f038106fe04f81be976320d45d8430b81420c2a103c027040d08be01b822e845b00dc1164231806e08c227ec03909f916e605185b88093008c02440478046011a2dec0a30b7916ee05185ba8097008c02540d3804a034a73ec82d175939ee41688609c530aec7144e77815239da6efc0ab1bbd32d60208cb49a0b00c468245d78156175a288c0410a2113be01884ee80a700ec02945d1815617422eac0ab0ba9174e05585d281bb00b406e40df805a037a193c0a9064d0c96054832483a7029c0e941d9814e0762027c03b009d014601d805083ab029c0ea4bfd80822ff2080c03d0201092e01f824a848f00fc12340e1805a0382194c0a906510866017821883af029c0eb424d807e0932124c03f049113c601884f089db00c427644f3806213ca10bc02f042d084e0178212842b00bc10a4211805e0842706c0a71c1938ae0168e2a887700c421d4e79901e0cd410386e89cef0ae41944e7583760e4c2504e73830219c4738c073088139be2a8876e9cdb16fc2964e6b8a1e1c5a6c4cd8910c139a60e784c29ccf15443b44e658396130a731c5a90b36200a730c7fd0b3a201228ac5150fa9397e2a886329cbb15443de87689cb715442d54e59809a049272bc7650c7139561a5893f93e624fa729c2630e1d39460b784bc9c9f06941f74e4d8f0e1e2403a4e4b852e0fb2472c8e50109392634588769c8f1a5c43b4e458caa105441f4e4385c60b841b24e4188c238fe33e88629c7b05a41a648e180c226ac4704e3b8ffa15dc4014dfb9bf61f5271cc1cf097d38de416883c9c6b1a1c2fc4e338a0e348a45bc8b7001538c61bd88209c5f1c0c07184f50bfd236e03088db126138b614e83ec9c5702f40b880de9c5307c410b4e2783e60fb2712cd890fad388e02681229c4320bc320883a9c3f31141b44e1d86d207dc10d827e9c371eec43e496584521b6437e44658f321e6c042896508c9386614f83ec9c2f106c40d4e158aee14b2709c6730bf138461c188209c1f1a6c43e4e0d833205bc0ea4e0b82de0fba704c7751079361e3ba8dfc9393361c4e44e07914638163aa882a9c07153c26d4e01914a173c4014dff8b5a14ca6fec7d71bf720f46fccc4b13b937de1fa83ed02e62f1a6fac7df0ee61daa4bbc9f512ed37ce11e8370939b27cc4e686fc9a7b1ccc69e4df1866611641ee4def976221846f6c44b1631122e12183788913122c04984889bd72bd45b48b6f16620c24225849e9bd3199433380749bcf09e413b8534886f01c403984369bcb06ac2464de38e3a20826f0c47101e60dca6efc5770ba137761c28333088a0d924f3c9e710252f3e1128bce9b6308946d886fa990700fc6414ddb8f7211fc43a4dd986321ee44014dd7865a0cac58b4dd5890a373e35288769b8b080c6e28cc49b972a3404c4c8d991a097a472c9f511c93716615834a99831bec66086e69b830c1c3ef4dbd865a0d2a6d8c9cf06c9354e43f88729a9327fc4214d3f905a20ea699c3090fbd340638d86e698e302ac05386cc933327cc4cc4a0790fe369a4e0c9f31381231e4638ac5102a281a61bcd3f141d281e21888c7158a17ec0718a07154a2b2405580a700c6019c31e86710d9a22244518acd155a20b42288d4515530cac68e837d1ba5281e56488c7158a10c431e8dcf0d5234046be888911462a645668aad105a208c40b8aa1081a033c1c98d1d13fe27cc49f83531a9207dc6998a9c92ff1b443908d52929f20b43ba8c9d1b1e20ea4a5c9f312fd231e6d888c70862372a463c8c7086202ac053806300ce1b3433848c7886236f45528c37159a231c560806300ce252c2288671114a2ab24a5c94b01c637124a5cabd154a30dc5668ac9105a231c56084310112021c31e8a07155a123c1c485fb12962a941c48dd5155220b405580a9107620fc68e877307ee2a846e08c7106d6253c4b98a131042218438c8d3a98e32af405480a7014a086c1128a9d078609f41ac8124940f231c560806300ce2294338494b93fe))) (q (ReplayFast.packedGroup 6 0x39d27accb4b088a2ca27abc8f1137a1ba21ffc81507fe3c3a7a9c0f719490ffe1ff837b102a0dfc1cc8391072e2c945628b4715c6180c77780f716aa11bc23885fb0bfa1a6427f80150026279a79fc2430a1e3cd21ffc8151e7e3c3c30283fe9e3f0274050826087ff0ffc22184591e3e2c921ffc203065a1864301860716aa2b8c7ab886310c219cc33e867b0bf617e407b84f50a0e2c945b98f4b0e421b4420083ff18162b0c5458a4d0bf23d4c283894916e626fc39089d29eaf2834505893f1ac20d3c2f389750da22dcc28385fd01c603dc1b38b249eab049c31a4cbd997a0f6a7a9cac3151603240678ae31d923d327a7c2d705c2096a7a4c8bd1176240c474813b05ba0f8a79fc8151e7e112c1fc88151e1e3d247a78dbd127a25ac7a8c6b109413d3e40a82031e1d3d2e1968a8b15863d2c49d8bbd12ae0d9c76480b307b93d2e1968f3d069a03245458ac31d923d2c4a44ec986ce390c76480ea9e9b3bec5924f4b92b20f7447383da9e93186479c886308963cfa79ccf391e7f18145a34f39941a24fc7768f3d065a284c4678a0b12b2112c1fc8f3f093e0f741ed8dbd069a0bf479c4d7d954a35f454c4f4789ce1bba7a2c797168516d62da86b69ceb033c73a8f4398fe0d327a0c2950ed53cfe1fc81b509413cf619684011e7703441a64f398192077c6124ebd9426233c5058959141a24fc196844b07f20f741ed834d093e02c409d82d11d793cde0cf84be9e6b005c009803e9e6723fc493828d07c202c409d4f318eee16d43ea49d384061b4466287a313a53c4610186ee91cf0b744734bd997b23b465858b13102a3b425eccf1117b23cbe5b58f0515e93cb6283874519d92f667888bd89e5724e45094f2996ce1e5c5b44f119e222e0c793c8151e3718145c04f119e22181478d4eed865a3bb2790c34f1e3b20342f686ea9e373b2c78e8b6316fe19dc78d88631d0a110c2258607164e2d2457283b51ddd3c6e33b863f0bb22944547832d141a282c508890512e626dc78d4f1d9d963c7479086771e453c963cb8bb0988b31145364f23902a2d82790cecb10c6112c22183d5102a3a6c5a38f1f8c0e3bc45714f1d865a28345058a1112e626dc40a8a4d15162d842ec863f0cee241478dc6071e33189431081311e2f04dc09a8c8589a2319c36a88b7001624244c481bd0d6e15646424f158bb617744594f138dd617b41a74f1195fa2054787c60515f53c3607b811e9e17033c5674f098bc222ea783c39f10413c161cc8f038e6e20824e9c6eb173e15945e447838f0601844e94f019d6e208277fcabb15062f2a77ec5a51cfe1a9a77dc0f70bf53be62ef89749def2bec7718b789deb0c2424f4ef387322082778c3b31ddf03dc1b94eed87fe3bae0ff834a9dd317842ef813517413b9e4678a129dcb3a1422c837f044a358c7584ee386120e4424f4ee188b20d9a76fc9751dbb282c42f4edb8b32174276cc45d08b62f2a76bc3331d853b5645d892905193b4e09b8bc0956b2ad400b8013002a2672768c605162129761848a5c9d9f0cb44ba4ecd82b204e2765c835106e2d92764c8f711d13b1e40a8afc9d8b3a14761c97514153b060de88c312153afe40a8b62930f14f445d89869d771b4c75d4c678896319c5364ebd91fe2e7a75dc6d517413ae675c839f072a2ba275ccaef07322c1275bceb7071a0e645804eb795d20e0c5754a6d87f229b275ac83510662cba759c8351bd93ac619983649d5f2dac3208b609d5b1a8c35280169d57166c2d285329d5311141fe849e9d4f0a7c6fb45b18b6a16c45e54ea59d4a2bac1d18ad29d4b0e3c1c68ace9d472dbc3208b649d431cdc57f4e9f85e20bd40fa4e9d84821c5a74dcb25166e3a145c04e99853e39343b54e979c9a1da274ac0970b421dc453082a09d271d143864e918b4a168426d4e8f808200f42fe4e8d95aa3a145694e87820217f26f6cded1d0d3a2e2258459163137b64318e851bd93a260d281509d0f2cac6618b169d0b11644314e798fd21fbc3b44e77906220b459d4e299c5239dc307861515b939de5a7861315b138a65b58ae30c222d52658c0a500a532763ba8cb0947f31cc51f8c9d1075371607e837299632a4464ec83d08062c2c3208b0898e720bc4188b2e98a30c9c1628a9585721daa548c83119612a3620188310eea29d464f883c951301c40a84a85808200fc38b4a818ed229843c9421183e2084253ec73d104129e656883bb160129d61018c0c94e31c6c57b4a3f947e2cbc417883a94db0cb41c88203069529a62228385093d29962a984da94c31da415f877084230aec1084a5d866611141c2822506ca31cc24f4a3f966219045974a178402300a504c32b1cf127f63908dc493ef1c6c64e401f9496007a4f7ca3713dd27b651789ec93d7294c4f549e9948627a24f3ca4f13cd279652b89e493ab28ec4ea49b9945626e24d5ca231355269652389a49343289c4d0499f9466267a4ceca3f133927d62338c508133287c04c4967943e259a01dc02b007527ce0178e2893e30b9473b40538056014a027c02b009d01460158050809302740244047813a011a025c09d009501260198048808f00cc023404b8066012a04cca170131005e00b8098802b005404c40138026026200fca89003d27be53a801e93db29b400f49eb9522007a4f4ca81003d279e546801e93cb) (q (ReplayFast.packedGroup 6 0x18144728951074d270e7cd807f07aa0ffc73b837f072e270c7d58b5b163e2b747d488630c8e32127d5c3d51cee3e8c58e8adb1f523e863278fa0990b332c6ca49c39f360e5c1bf807f065a0f541ff8e7708ba116c4e18a7f14822adc5ad8b1f15ba3ea432385d91b2a27fc4fc890512ba30a4310862510be163c09b8eba93873e6c1cb839107320dfc1bd807f07fe110c1ea8e771f4e193c6ca89ff13f2280c4ae89b71f5619dc4e0845d065a176448286210c4a04c409b86031056270c3688c8515061d2453b4fab963a3bbc56d4fa98ce63bea7d3c45b08ba0cb45b08eaf15162b0c2ec86771b2a27fc4fc8a03120a257461489b70c42189442f858f09a204c446288df1312242c29e81bd0ab21ada7cdc07f065a0ffc20183d51cee3e9c57a8a9b144a298c57986410cee3e8c6ca845d08b627fc4fc893f12ba30a46de834d10be176406489050c42078c7cd4fa780fe0ffc7d38b5b0c8e3dd27d3cf7707fd3e9629b87709f47190433b8fa19b2a3e7e665886299f7193c6ca89f91852181467d88629f3b14f44c4806114b2002a7cdc58f09a22e827ccc6d10e421baa7cbc2db05193e5600a89a09f273bbc34e869908de372a7c7c01513cd306e1968c1a9f17077c153828c9f03232441e4f7390be32ac3ca8b730e8a1ff4387876b05ce0c8412182a09e67152c2e84dc981ee048264bc45b08ba0cb4201867b1e662e7a0f4c1e904610a2e1968eed069a230c0588903027501fe1ff807f16de2b3457f8f7706fe0e641c8839716522e045a58f4915cd01fe1ff83d51cee325c03f8ab915ea3cbc1458f811b92218c7b98a0c9b930cb420181911f1e0f72145cf2f15ea2ae455b8a410c320cb42018f8b059e37241bf8391072e2c7c5a08add1f2621845058c4b12b2365441e83dd07b6195c32c877305120a2c4618bc312061dac09d876f015a168c4f48e7f00293e4e1678ab914860cb420187950f3e1e8c16e8b6916ce0f6c3a1870d0e1e24e41218a05107a39fc3b98f350b321fea6e4cab714820cb42018f911b9221827c8c32d08060b741ed8f8f9ee6256a7c5cf2f15ea2ae455b8a4114fe18647c58f8186fe0e441cb8b1f1f022d020ffc32d13fe27e449f890512ae0f741ed81ed051a01740ff813b1f1b03241a84f8b865a100c6838c6b1b932834505893f1896256479e8eed1b2a0f7432b8f6f11fa2362683c32d0806237c47289031a0e365441e86570cb2236460dceed0556306c49d4d07865a27fc4fc893f12ae3dbc1ee48b9873222e245fc2891b9122e65b58af51572290c41087190e561d0439e860d16ce2d3c5b48add194a335c7a98c8901ea03c468387b5002a00f203fc619065a100c3278d9513fe27e449f895718520f741ed886110c60b74339867d0cf63e0c301860700fe2a6c5318af111be240c2fc8f6f0a0e0dec57b882b0f2e1d3c57c407f85ba27fc49f89c113f218641968403117e0dec1bf839100fe2a5c52f8a21173e080c41583510e32032445c407f80fe3bec58c48bf85ba24fc45f4f8984063e1e06883509f0b3d2453948bf9b7a3bb47b781f9117d3e0e33d867d0ce63c3c7bec64f1b2a27fc49f8619080618143038a8b15862b8c5cf88ff1ede0dfc7a64f6f865a3cf41a680c90275325e1ea83ff1cee11642258f6f192e2ae457a8b1f16823df41cb8f819e922b727bfc42711d93df65a083b515ea0cb4201882b151a2da43a78743169e2d9c7bdc6d110a53de63a7882a992f112c22c8c97153a2bac57786071e922b3a64bc64f1b2a27e44ff893f08960cb42018f7706f6325c10183510bce180c478882b167a1b443a48b42992f3ddc1cb837b0c9e36544ff893f1382116c22c845d065a100c301807f15b2080c41583510e321d3c2f98c9715c101fe6be89ff127e27044fc832d0806080c41583510e32270c06880c90bce17cc7bc88f10dde01ec03f86d50da61e043bf8bc09ef327fc4e089f91e9220ac5358aa30e3222e45cf4f778c9e3dd66ca89ff1ee724fc53a4f6f9ede3c3c57a4f6f88b23dbc58f8b6b0732208430686090e562b745a78f5316cd3dc614683e09edf11642218f6d06f60e641cb8b251dde2b8a7b6c64f1b2a27fc49f844b08b2110c1968403069a033c3028b251da32b8c7788b4687ff0ffc7684f6b961e1e5c58648b99e3a22e27b4c74519113d9e283871691732f6447886eb067222e25ecc6d50da622da1ffc3ff17b22db2789c3f9089620d4196893b12ae30a41ee83db10c2218c0c882dd0b2a26b646289ad0d052f6657a88151e0a2daa1ffcbd907fe2e0c7898f658c0e2b927b1c5db0bba22da7b0c1f305413c4e57e8f1307322dfc1bf8b2707222d245648f489e2720d457e832d1e262d242258a6d1ebf24ec49e8c2910c619cc2fd8c3f01ee2c9a789cafd04063d7c7898dbc9ebf18145bf832d127a0f3441a8ac91e4e3d2461f8b269e2718145bf83cd106a2b241968f131e4e3d244158b27187e25d430186d116ae1d245ba4c3f9292282c1b3886301c630fa7a4c3cd1eba20aa789c61915fa18145bf8401079a2b245288ac7151e0cb440685db0bba20ac38c8f271eba2c9c7a489bd12763c4a7a4c835177a255c614836510c62184720821d0cf63d227aece7f01ee17ec2fe837306ea1a64384846f002a0922793c44308b23bbc59343ff97b20ffc41a8f2687ff0ffc7934f5b87f2) (ReplayFast.packedGroup 6 0x1df418286af0fb5325e1968d9513f2255c41a840308ba034433d8a3f11fe19dc064813b07c227fc64b81ed0bce24127c4cb231df62b82768cc9f069906f67c18f27065a100c4ff893f138206f4543877504061ccc1a885f31e2106f67938a03136e3b444fc8c29065a100c4ff893f0c9e3e240de4f9384060d420dec83510be0cb4201893f1dc6112c22e820306a203242f3890517b2242451f81bd0b121ada768c64f1da13e0e201832d072e3c9c7bec9ff1ebf24fc68d4f278c9e365261bc7a109f230dc6554f19989630fa772c3050efa1f5a771c025004e0d42768c0a3013e1ada2d8c0a30b613af61c98ed091730ffc76383ff106a0cb403f8815151e2b1c45c8b4908960fe41c88ed115ca319c33b867d0cf63d7c7d48f3d164e3af45d88c3f12b2239a633c83518cd22e64508b7b117228346ac8ee30ce63d2c4508b7b0bf213d428389f716e93b8e5068ee315ca3d2c1e68d61106a3c9c78c8b751dca2c9c6db84f517353c661968f53194a3c645934ee3941a24fc77148b991422dec45c86730c0e2b947d48b270bf22ec43cb8b750a0e3d2a7b6c74919113ce64a0842713ed22e64508b7b106a218c742885f08862c9c45c87950f2e2dd479c8f4b8c062d5a79ccac914a61d24386870f0a021414121824513d63cbe79a80f906e53c66071837f06cd3c5e4bc84fc9dc7033c1cb832d1f813b863b4884b0c653a8e22583f91dc53436225886299f716642ea4cd19f7e18ca45cc3b5112e2c9a1ffc83500fe334441c88ab092622e457d8b6b19f60e5c1bf8b2507fe2d847d38fa287ff2dac3278d9513f230a44ab8403106a0cb41ff886310c20f741ed8c6b0ce619f416e8f7c87ff0ffc5b54cfb96d6100c41a832d1eda33ec3278d9513f2255c61483dd07b6218468688629173181445c8af49a1b0b747c14cd19e5e343403f860515f62dfc770837b06fe0e441cb8b25168e226c7518f1715c62d1c5bc8b730f2e28346ac8cd09e2f2a2c5268afb142226dc5058973106a0cb478b8b610bb218fc78c89749e2f2b8c5a38ac51f263f12770cd0d0c0a2a2c5268afb142226dc5058973141a24fc41a832d1e7a3b847a58b610bb218fc30389750c423c5c3124ee19a1a283403f860515f62dfc6b0832d1e7219cc7e18ae30c0632745aa8b251dc211647da83649f8b03dc1d98ac5149e3bbc3008e7f06ea11bc79f4f3995f620d430c8f3911362de45068d59065a3f145b98ee50f2e2c947e18ae319a30ecc5bc8afb16e61c9c07b86d119a21bf27e2cafb141a35841968fc315c6180c7708b549f87283449f80cf1f83080c1a74ee1994a3d4c77046438c863f02770c0e31dc22c927e0c1310c493efe0d286389f7b06f4485c8df12153eee12287169f7314dc3b44fb7847e0dc27dac22516e53ece3ea87dd05620c2a71ec32d1c7934366868f2e9eb7116477d8b1e91cf0cb41a683dd07b603240c888e69a1b01fc6868f4b0c0e20d4431844b10be3a143028b7f164a2b8c5a3889b16f21e5c5b986031ea62d527a5c6771e6718145b04e3d880238f2787c56717913aee2568eee9a1b20d403f83d51d7634343028e9a9a1b3c3c303867b0cfa19cc30c88350c0a2dfc592845906fe2ec47a583f9168e226c5bc879716e6180c68685f89d77181c75d4ed1865a3d6a75dcea3106a218c22583ff88860ffa751c673193b18141d243ff8c0a3b421d2c5fb01ee2b8a03fc3d507fe39dc03f83a516293216202883d05560f6a51fc45d08b62e7a4a8c781142d160e1998ee087b3112c7d543d788de3d221d2ca9f14522c2c1ea864f074a2c2433b85d90c0a2c441ec8a0d141628446258973136e28fc41f8c5b0c4a188415b855d080e04d41eb8061118624144c4890b09a214f42c186b70c0e06f21eccb090bb22c2c33b864f153e299c5148e8510c6217c580844308ba116c2258b0507b225447d643d993fe27e44ae86250c4204dc1ec858f1d7624124a8c3b5153e299c51483d5147e20fc64e82b70efe0fdc2038b0f097a12ec5e4831b038a2e7c2c08f48874b2c2c30389c316223ccc1bd8b0b074a282c625864f1d450e967998ae91616270c1d28b0108b20ccc588837b0c9e218443186730bf620ac071895113fe35841b68225161a1d244a9c603160d254641f883b080a101c4a843a595a22c443278a9f14520d746428fb11416312c41f883b18b6101420383a50efe2f244a94fb19f52218a7d7c56b0ba13cce58589c31622321479989f9189630a443186731f363eb63038ad09f570ff40dd84a09f373bec5808333187d3cce58589c31622181c7994f499542004c00b801513712546585867b0cfa1dcc54f8a67145225445cf877f179125463ca87a30f3e2c34587874312a13cce3278c5b160a2b441e68ea38c062c1c4158a910e9e2c3a642c60708962c1422c8b0115423d2456849c38c0a2c2a4a8c7690ff6335c6448f3280ff0f541ff8e7708060cb403f895115fe3a8c6ca89f912ae32141ed82891d4636544fc895d16ca2dbc1ea8e771eee17644e1837b06fe0e641c8839716522e045a58ae708de3ea431085370c0620ac5ac80f71ea61d3c3b885fd0b4e1f22642caff0886270e5b78f7706f60dfc1cb8b291dde2b9a4a8c07f07aa0ffc73b8f9b13862bd454d8a6315e619047d18d9508ba116422d844b13f22574614867710be176430386210b1e)))) (q (q (ReplayFast.packedGroup 6 0x3e6c45c8b7f025a2d842ec85f909ea141c5b98d158da23dfc4fb4915985e2ee442a42318aaa2a02096cd0b0cba0c1431a81c902a202fc63e40839e5e3e6c6fa8513106a0cb403f83d5025a22e457181d10462283450789c1123e24fc4f0830516c217640418904860b197434386c884632b14527886310be3a6c2218795076612f42608435178e0b94628408395c607445618a8b158a293c5268835065a1aa439982030da61b4436a81e91f860dec1bf8f87060a2f2446c88d5122a263c4598049019234541a882fb07ee097425e82310886020c2dc89e2860b0a8c18287791bd21f7c2d686ce9f0f0cb42008f869f870cb47768f3d069e2f165e288d883d313a43bb8f10825b20d41968397025a3f0c431412d9f920e5c41a832d025a3f0c42f412d88b2116c22e8ac3151629341cb8835065a1e543cb879d16e628fc4748927122e033c3998203069e250449d8bd71242255c0f485070e2e086c12d87cd1e221ba427486d517b23b64146812d08020f827e4c39714f93e867d08fd314fa2a2c5618b4708963f227e9cfcf16f22d4c7e6c74110413e867e78fcd1f423f4641a844b1f823b9e77388629f9b2de45a28b530e823c1a7e5c5510a96174a797c07f1e5e3bde7cd8fcb1f9e3f3449e896b1ded3f3e1cc8391168d3bde53e8ef69f9b3e6c53e8a6d168d3f2e22588b9168d3f2677b83f91f8f25b44b58969127e25646148eed1b7a07e61ee81f907b53f061fc8ef49f4329f45a34f9b9e0a2de27adc1e505193bde5a383f91ded3cbe44e8df596fe2dec45cc39914f901fe03f88b9162a2ba458588351f423d6c6fa88a1160a112c79786730c9e316c5028c4b119e3e445688efb1f360e145804f2f91422c14225883516163cbc4314f91873a0f62797ca0b1896193c62d4df59eb63e8441c88b9162a20d454f8a6714522c2c574807f115a2c3c79786730cfa19ec7c88b070e7e16dc7e089e311ca3f1c4ff8a0113f2312c6b089e1185221843ca8797161a18445688fb11f362c042fc85fb0666143428780e301ea03c41b68f491372094c14d8df493c71e7c17f89e29f8319cc22c8b011df63f027e3cfbf1f8a2364329877b10753f1632a8407107d3e4641a85f90bf613d4283850309fe2c343cb8f910886116458083b501fe03f47a48fb713713cbe03f8fa1107222b445c8f5b162a2c3c58586031e5d3f063088ad09f7f10147dac77d10793cbe41a8b071e5e3ed44314d71992a1dd46b88c029e5f20d4221845916020ed4797885f1f6b282c625864f15213cbe5508a2b0f2a1e5c58687490e1e1c3412182450a021414797803e9f4f0c3c158840510791e964ec87a49f4322e458988151eb5278e4f188609f2321847b7ca0d1ab227da1ebc47107ad3d6e45c89c316213c6e1128eb09dcb1b6410f86fc83d30c143bc820104b607a437448b980fe0f5419681bd14aa2a4c5658aff117239dc2018d0717023c6c1c88397169622845be82030e661dd441e89ff1402270448f893f13c2331478886e906a22ddc36986d509ce13a46f580d101922d6446a88bb0e92012446e8ee5060a1e54669825c9aff35fc35b4f1b95fe3ddc5b74f138bb21882683c60516dd22e60de8b83102a22e2485c8d711b922e60de83ff9e362dba145c0af01d507fe3688b76837b0cb403f883507fe06f453f8a41156e2bd445c8b6d080607fc4508b4108960e44145886318d621847c88d071e2627fc4fc8a05127e255c4678f3d07ba12840c881bf921606fa789cab714fe36543238f1314d90a2e1c88403065a28345058a13127e312c4ac88cf1e7a36541ee84a10c8e195c0c3828a83ff06f403f83ff11722db42018af5156e290453f8835065a2da47ad8f8d10c631ac430879f192e27fc4fc893f12ae0f740c88b9f03fe17647b74d0788060cb41cb86af127625144ab8a0507ba36540c886471a0d3e362018e099416312c70441ed83da0a327c1c93f06993d6e03f83ff037a22e44568b6916da2bd422c8b1f076a3e0c7c68add0ce63d6a7c6c39715193e0e0de83ff08b22c7c221807f11722db42018af5156e290453f832d182a1abc7778adc9edf24146f5c2031f1a2f6264bc403106a382260ac403106a24ec4a28c29140a217c6ca883d0f3a195c32c877d1db122e657a8ab714fe20d419683d5112e224c5a0844b07f20e446f5896d12d625a449f895918523bb46de83dd07b6218c0fccc6b10c207e40c882dd182906f61ff8835065a01fc45c8403037a2a6c531864f1b2a27fc4fc893f12ae30a47c18fa307ba0f6c4318c6b10c2064416e8673173e23fc7b78c9715f222845778ebd06fa2b3c77d8aea9f0720d422c844b15d62bbc4508af91f0619cc77d8607159d3e0e42f8c978c061e543cb8af11eda2bda3edcc4b129106f645c83ff00fe06f441a8fa308060cb47c18fa10ce619f433d864f1b2a27fc4fc8c4b1ac230a44308c9703fe1f6c1bf8c3e992f00d401b8a5f06da325a0ffc32d13f2255c1ed82dd07ba27fc49f8ee3010a237c5cf892d120607fc2ee8f63027607e47c34fa1906a3e827c9cc4b1e4d3e2664f8d94837b100c1968443089606f4745864f1b2a27fc49f86af15ae0eec77746af872e346a0dec459114206f43398f830c9e1f6c3578a5f192f3bec53547db952e3bec55146af88b219cc7c4832d080636544ff893f1402278442e8f93192e) (q (ReplayFast.packedGroup 6 0x1f2c41a832d07aa18343578a4d15162b0c5928b471276251413088a5185228142e78d95107a18f432b86590ee61e043628ed90ce63dca60dcb47114a306a627cf0515c509861cb8403106a0cb44a0893b128a24844ab8a051b2a20f42b38f03149a2b0c5aa804504061ce43c0825f04c23e9c4978931124a2f240af8f5b07c1306e5928f9b15c528962e38cee90a7112c22c84d1065a01fc5128815164e2d2460d83f7113e0ed441587430e9e2dd46588b570da2214c1cb8ef715c9306e40a889f08b22c9c2258b490886306c1da882b0e9e3cba512c44b08b2110c2688835065a01fc7828a4f158a2dfc5a38899144a0fdc61786650b9a1e3c36286cf0ce612c40e8880115c61e5462786ae944b22645928ac5149e3e6c5718397019e289432e884d1bd2080c5b08321069e176425f893b0d8623c468c880080a707441d984c1058610fc0c0817d0d9e04942e78052992f17343674a25913210c442a8c7b039e2892638c5d90c49306e5938b4915ca22947cd4c1586422002512c4bf0fee1b3a48ac1d1097904b6343812c91b71e1442a44d180fe24540fc8af909a2298c5128a9b080620d41968f8d10c63f546358c9713fe27e449f895707b60f740c888df010a2e7c481892d1f160d447c380c9027617645ec89048e0f17c41a644d1880620d41ea844308b2112c5758aef09a2228c1da8af9144e2a7441c882b06e2086c3ba883d13fe356464a8af7048a1c1c68a44d195f61344339845915d63bec3068ace89a32bec2258aef08b22bac57c883509a20e6c5678c9713f230a446d885f0f2e31c246dccb11ded13462258aef08b22bac5318a251536100c1968c15069a030c0678acf03a23b1a0fcc91500fe3f040fc8403106a0cb410187330eea20f44ff89c1127e1bbc2f9835083f3134446d8abf14922a1c33981f907220e5c5a28ae11e0217e20fcc403106a0cb40fc8403106a0cb46ca883d0cae196460d8bc914ea24ec4ab8c2907b60f744308c6b03220b745cf41f993fe27e449f89571852303477681f889a3100c41a8fc71c123f1c64b8a0113c2134405180a10e661dd43ef44d19f8e325c41a89f91852217c3ce832d080627fc49f8a8d072e116466788391bd6191c2ec84d114e629ac52f820303a20d440618ec689a327e441a832d11e2257431084d10a6e30a442f879508b611745cf89850a7a155c5404deb951a0e5c22c8ccf1bd6296c5398a7b14d6297c4518f849bd7325c41a89f91852217c3ce832d080627fc49f8ee31382116c22e8b9f04061ccc3ba8deb0dd13f1e2018835065a236c4318a0d141624fc6258d95040617c41a848db957e292441a844308b2116c2258b23168a0ed4451882b0e320dc410d88db072e2b840e884c1097a0b9c161832691b7080c2018a75128225144908a0504b6365441e82b11f4e196432b88da9f871dd43ea48bf87b622fc4304fc19f822452704ce0910c53f0641c881a9f43312c3238d949ee327e44ae86209e1b24e45024ec787663c3248ac083122a3b1a7aec301093d294e1c98d1a922b020c41a832d00fe294c7ae8815151e2b1c5bd8b4908960fe41c889149ebb19cc196881516f6080c2fc84f51e022b941cb80cf069e250421389f716ea141c797c60b16ad3c0645181d1079a1b24366882b0aea148c2cc85d289db147c26a84ec9d373b0c4304a538106294c40a8b7b199e2d226fac6c90d9e166c2e94ccf87223f42529c08300fe20544f18733040629445638a8f114620d41968a53141a282c4e0893f03d237d436986d5199e3f0c658839706fe2b9477b8b269beb080c56489750dd617642f68b63069e0dec1cb837f10562b947ae8b26999f080c5288ac7151e1b4436986d516ea3f0c3a48cce94a72b2452988a3106a0f544318e8510be110c59387950f2e0ed45ba8371048a345662884c10976073c21f82bd178d278e40a8b7a8107020c57d8af913c63ae45ca49e3810601fc4f18afb15f22bc439d8cb11e023bdc30a8ace93c7020c57e807f113a2be457d8835065a0f544f18673025a2bcc2ec85f909ea141c68a8af693c72be441a832d00fe1cbc780889d13c6217c5058b9507362b3c0e8830515e617644ba86d118e33d4c57b49e3944e2a743ca879715ee141c38b8245048617e4200c6930d1e3cd2041c08308023f3c41a832d1f4124567e38fc08803020c7978fc91bea32c403f8c7111723a6c3af8b5509ce0cb441a873f15862a2c5628a4f149a19cc48a8b610d0217647ef867f13c6250449d8bd712ae30a447881e91e223f5443086d50ef22e7c76c8927080204c47b849e384062b0c5458a4d106a0cb41a78fdd019e2e7c51f8ae313c607442d686cc9fbf080c5618a8b149a20d43ca85950f2e1e7c5b9870f04362e7c7ee894117ae248478887cd04b53f76101832d1dda3cf41a78bc9019207a45ec8fcb97ae23b248ac65d1f9618cc365854b039e24527e5cfcb0c653f6e01980371fb3080c12f4fd7814602843ee4fd5906a116c7e9c79f10c13c7e1018f1e9f3707441d984bc98e301fc65888b91d362d54101873f15862a2c5268c71141a270449f81e91f36301274dc39706fe2b8c77b8b2498e32d54658883500fe0f5474d8ef70c162b8a218cc71014e02ac21886ce9f932de45a983991f993e6e36986d51f853bde0e8892a81073bdc7978835065a01fc1ea80830ce6) (ReplayFast.packedGroup 6 0x3c008881513d61034517832b06fa033c1a6893f13fe0044007800d0c16275467d8a4b0e9e339a67dc775108901b6008800f001a01b4527903500da293c6e78a57002200340078fa313aa00c40158cfb1356181c5218ff30a62339c2838fee9fe70044007800d0e9e1d247f74fa38c06182c5218fa3144533ee1e68011001e00347d18f79003e33ec0b58ff29ef322847bc452f9da220f2036c06d005a0044007800d005e14bc515841b06b60dec1de8f03134114be5178011001e003429789a10e6e38420cac46106ce06544315031816204e27dac4131f69405623080e706cd40165cc89a499cf00c4015900e8a5f28bc018802b0022003c006802f19ce0c8c8028a430c1227543a985cf0502380429782f50e160932802cce70022003c006860f0c26275451187532009339e1c18011001e00345ca801e946719dc41988630c4a110c09383ee8107226c673406d9b9e0044007800d146601b481e89e72082288c3028a430106289c1e4903081070034007801113d6410451189e71032181452181d1113a093c0418031005a00ac008800f001a182480a811c81070044007800d1372020c52b501593aa173c80a852ca00b0f2480250418022003c006903f8c1a279a81ec00d001e00440369035902a27aa7d1c3cd206101b65198dcf145e01b47d18a2b206a40ee40b8a4ea06b28bc81a837b071e40c45115035904200b4015860d0e6e288c51381d1079204927d1ca57106a11641998a1d142a00842018fa3206a0d3449d893f18522ef44ab89ff1cf63a1463583671c860f746428d95107a0654472856702be236281ac403106a11641998a1d142a17c46ca8d1713fe27e46b08c2912ae0d9c63583dd015e04140c68ec8a06300b40158cce9f4700b4015837b0702333c511406d9b9e295c5198a2f0022003c0068a43206226e40068011001e116452188351f46267420188391e4e20d422c833300d201b44fc8c2912ae3a141ee8673024e19c431a50318022003c00688171c8d373e6e79035206211b423a8477207602626a4c9051a9140ee0078e94a063003400780111b9e40c443a503986f62e5281bcd4b07dd40d66e7800f001a004443990319122222c81a4e478c0a279a6e7d03108ee391c008800f001a373c81ac9e72067181452149619186258420b4d9b829a366a723c8911c8d373e23b888b1b9d40c63e18fe6a05f0e3453e502d88420fb2815c41b07d938fe41a845d1c7d34264428d08a05312940b1849ea04f220c4395025862e0be2811c2fb0b5a1f7a810c1d10d91407e11c846f06ed407622f8e4310c1406e14e876aa0330bbc3b8501788a20d926d5c8351b5540562fb86cca02720b468e501183a21302802c02b005e4012807c5cf0a6940360d581a507e1402e34a8bf6a01300b401581c7034e046a803c697013140161918286a0071ee43db8098a00301a4016802b1fd53ffe36986d511653ff6035802b005e0a0c14382e706513fee79789a09ff300b40158dc89fdf3fbc00f4ff78d0e18d46f58c7c9feb1b4c36a8bc094d30c245344ff38e92291a7f8c70d0e261efc1234fef82d626927f6c2030e660c24776896d093d3fae09281210336075a7f4c7850ed133ee018802b00da14c467d85349fcf1f0404c4fe588da222c43b4fe38eea007a7f0c0d11fbf13a42718bc09fbb23c44fc4fd78b4218e27e8c7c310e93f2e0cf81d69f931e0420788449f8f1d3c29a4fc186ce3e9e6e888129f37173c2994f8d8b9e1b3a7c2c949105e25d27b9c3ef057a0fd2232c32b0e361b4466289fd044a26f42068c07177a1bf41b48365032611927adc3fd14b93cbe206839104063bb26e9c4510656374c73e4f01937e2772776c9c1127e1ba46b8c80f069534560cf81d2998311f41f64bbf89ce17644edcfcb0dcd2726418894f87ce2cc2355cab9002a004c4f445ef8c6a18ec0c0856f00e9157e36a832f1209145e0fe8bbe8a2b104c3c0883c89cb1b54197897482d720b43ba86d10e361e5c28a885f09ca1bec660894f139635640148563137e312c4ef8c03107a3f5c3ea816b056601844af86ab1326139c2dc44e5905a1c6c368877509ca277c4ee89c118961b9c2f7883a89cb20b43cb851510be1644272803910c227240cb871b0da21dd47eb87d511ca23144c6897d0a2e1b9c5eb8a011076157c35585b88a2f1644263c4c709f914563cb871b0da220b43ba8a0d1416283c4e08d591896278460186e7183e32546b8883b107a3f5c3eb82b303ba158c169816b179223844988913061639f410344e58f2e1c6c368882d0eea139442f8a0d141e27044f085150dcd13963cb871b09ca3f5c4ef89c11a3d13963cb871b0eea139428b87d489cb00e43cb871b0da220b43ba89df13ba276c4e08c4b1852300c3738c1f107620f443082b309ca05ac4e48bc91a2927263cb871b0eea0b7c16a8c9513921f5a771c6a30f8a21f2704c89118f137ae0d081009a2b1644677c197173d313e1b382df06d1214e11e83b90505031606283310699116e2068393127e27041a9834b01960314407832f0dd21bac3bf878109be2f02130c015002e00f2029c4d100fe0f54429883908b610e44528459088610c47828b2504c2014c627426190a61344130807e999f07440924c1b8cfe32aa22dc8530896116422184d100fe09847828c1a84c3100c225845b08b2))) (q (q (ReplayFast.packedGroup 6 0x37da525c00d1c99291e0068c7a948700346174a3b801a2f4203ac00d00e928de0068bc6945700345dc4a27801a2f52511c18102ea0fc2232c37f08c9285e0b98150912f1e5438b458785760a8228bc58719dd07ee206884480db13a42718516805f300c50b802e8063088c7a786fc805f07ec5e0402d83fa0cbc1a7402b87620dda010c7850ff5004607f8372801f1d44415400d80420044007800d005e28ac01583af075a279c30689aa805700bc5158021005a00ac008800f001a205c4f3860d006100be0178897149e0dec008800f001a41444d58a4700da0e5c1c989d51486289c70389ee912f0dec010802d00560e6c018cdc9144500be008800f001a00bc51d89e6805f0084008800f001a01b45218031144e00bc1dc89a5148e27548078755003e3ff444b882a80db00843038a2307764142018c011001e0034018881513d628dc4158a4713aa1d3c7f9801f14ae2a34036899e948f00843058ff9144528de008800f001a228c444889f146e295c00f8733148d00c60108011001e00341dd83b5135628dc30580cf13aa00c452589a49f133e2460650738f7e406a838c88110e941be3d48768a0db1f94365506b8e663cba834c747192100c63a480310056141c2985067881208141a950658d3a17ea831c5110c0140fe345903e86070c0c100825a9497080c39086d1006200ac008800f001a20544f5840d06a625045eb8cc5180a1dd44ea8a4b0b9e3f1a830c5d911e1417e0db80cd02d941761fc832d13f9416e07f8378819710540658352a0b305ac00f505788e638227fdc4df0da61baa2dec95f0b79291e4168011001e00340b58775175e291c4ff802f1ff501b6010847d10ea0dc443b82f500d9415622a8bcaa0a7220443b48978022003c0068897111627ac0b58a56a0a33fe401048538aa21eb43b4402f804200ac017874b10a5413e319904d8b521da20c5c7c10d3e21f20c4c1890316218a825c7bb0e2d41261b78600a013092417a9008a08f21f43f48876a07b0ecc81dc0f7192540ce07b8c7ca00f11f443e500185e609227f3c309081a37f27e5c49f1f8320f4775cc4b12d53b26418883c9c8f09241bc4ce7911e11cc43a42df85be339a6e7c1e703ba0d2a673c2d3093d28be19b85dd12e902be0578bc080430084673406d8d2a401a010c021145601b451b8a2f071240ea673c021145640ec008800f001a28ee41086050c121cbc39b8a4313aa292c8078a26943f191c417883e933b16dc3ee471588123baa04cc409069601ae156849e80d308ec38a402180da373c5118099004203d4034802d005604747e585fa804302645218011001e0034723806d146e28bc0358a5708a2026403481d71b9e288c195837d005a00ac008800f001a205408e89eb01c600841b345f18e8e1c3a035cdcf144601b404c806b001a0044007869b133a290c517832b146e0df431f85f1149e205480089eb079e10344178d8d134128764178d1c942b0cac1be8445106e3f023e8c5f70a5917c604c903280d717c403547078b221bea2f8c09914860044007800d102a391a035c06d013201a40eb833f00d60044007800d13d611043e8806d0132290c6e78a23005a00ac008800f001a400408e80e31c8e01b451b840d1b9e288c517832b06fa0044007800d079e26841b38d61199225b477a801e813301ac034833f00da02642208a1514ae1a446e78a230e0e17c43e8c06d146e28bc008800f001a110c222899f07da3f9c43e4707805a00ac0e380f5023917c60068011001e285452b869100da28dc04c89eb081a373c5118a2f06560df450f8707105e267463e85f901c603d41b389491ac2312c49e896d069a127c2f888450fa221cc5fe8c788fa30044007800d111222344f3801f0fa22082383ca2f065601b451b837d001a003c008809913d610346e78a23143a038c1b38aa9129224f43834a1d881a00b40158011001e003408e8c7d035e2674250864712d6312c68e4a1580da28dc006800f002202644f5840d1b9e288c517832b06fa287450a802d00561144416802106ce038c08e81af094225b44b4893f18520d344308c6b032a02bc7644021905a103450e8a15004225246b08c4b127a25b45068e7d20260d2c82084a110c6218463582b50ace059416b818b1795026604c8a57001a00440078a3b0d0e2674419867300da28dc51784511b9e288c195837d005a00ac6618a0d14263584467836706ca038c08e81af094a40f44109046947701b451b8a2f001a0044007837d0bf228ec4d2881513ce20843048b990e3227546738a4a9477141c51d8609208f2054527500985da1daa802c917045d400e14e87709fdf0bdc24740999b9e288c0068011001e1a44441887310ee0bdc40a89e70132400c08880f51fde1b32801ca1f005a00ac08e85ff038e2ff204cca2f05ee373c511800d0022003c0368a3706fa402404c90030f8a401400f4bdf853a2f7a822c40d08a20cac1be8a0d142624fc6b088cf06960d94821c2512083103424f4f3b88163cea81fc88d10e540f617d821b005600bc38c82550502289a693c37d088a349a7f3c2f11fcd403e018802b0ea6403a81ac86318d626b26e7c00d001e00446e7903e9fef0a741fa4fef8b3a02626e7cdcf0c0e290a7d1c1af0d91373e0818011001e00346e7863d102a27ac3238ff71339373e0368a37001a) (ReplayFast.packedGroup 6 0x2a86273864f2115296e49d8bbd1d61276636a81dd0dd11e9e4ec87a6943711cc68749cd8f6233aa031c06312372b142188dbe81570da448d825e81533574433406380c62af40538d6b1561029e21886031571018e6d680ab00c62ab42188ab90112021c045816b0c9e2b0445080a706f60f041da83cb079a3d245528a9d15320cac1018e270e4235a460488c6814f20b405480a70982130c22183f712cf360c43040ab80c62ab42188ab9015602a43ca879715822284401874f0c062ac235ac64f1a7d0296157830c80c7018c05287190d6a2b1439b871d0e5e2a7455e8ac10f523242052c6b50149231e36886fc8d6b018c1ae84311572181c6be42818c9e3472052cdcd1589026e1cf8f0280cf1de446c4065870a11443688721044a1bf44e884271ba2283c6e1901680c7018c40a8aa505022a741c28f031589018e5528281153a0e1422884311572124c42b80ab01520224043808b159220b403280630eea2b044b387ff10021c6445588c70e8620a43a78abd15621b4411280670f421e8c04d8a0d19ca330c55a86730c6642d42fc409b88a2296c05380a50136286c6b08d59202e0dac3808335066e038c27b812311762a6407388e880cf1d0c6a78abc80c7021c044808b08622ae45528ac921762ad4032882d05022a741c2845100ce2b0439988c7139a1e54468876b0aa6018c35a8cc30ce618d235ac3091416283c5098c4b13c2233c69f8d330d6a12924e6cd891a79019e2188aa515920a0454e89cd1542019441684510926215c05580a912ce200440b88aa80cb2b244168aa505022a741c2845100ca019c3c98967197242645624cb9954a0a0454e87731a8a27361c28203065610346c58e7c92cf1e543d48861157a28343688721112708944e64281954a02ac05490a5158232e43ca8967158a1d4440187ff11261dcc56482811a8942ee3208ce5199634fa140c451050227fc73e50b7850e0a140f7821692cf32e43ca90a515822a941c4909880c7021c031896700320a7c0a84967811201944b3814f0541339633b8ce4a16b1364288509990421c7439a8abd1ed22ac265ccaa50156029484c8ac50712208438c871d0e6a2af465c8ab0a1332a9422890b52132218285ad0a515821d445528451141a3514140cd61127e02a4052837d0656372410d8281050a07dc1e78d691531429655290a5158a0e245ca50a5a1462a641e788172171428e2188607157142664168dad902a2b226b9c40d1adb0cac1a64d5782a60fba6a6c01902a110c66a68aad21462b2485a8acd1aae02ac0538089010e022c21888a3114a2b1456088c70c121b1c8528ab1156a35b432385d91c6235cc4cc89ff213135ce05580a7014a049409180c30bee35cc2fa4d558822354632c883e9a9b42d456690bb158a428c5648493105a355c05580a7014a0224043806500c6022c46390a50d8e2ad433986470bb235546a68cc310c62a9407b83ad023a11047158d509a9b428c5648d57216a2b3441690bb158a029c05588c70d8e021c044808b214a2ad432385d91aaa35345058c4b216e208468e8abd0e5636b26aac6730156029c05281250246030c6aa85f7154a18246618ab1141a14b44cc84dd0be942ee0538d5721462b2485a8acd118e02ac3638673102e20b4044808701163d2485c83bb079e2a9454e9045a08a330a85cc0a7014a018c09281230176037a85bc0ab014a3534304882115621c6465c45ef860217ba85ac0ab014e231c34886c6a167188441d8537215542c63d48802a15f1e7c22f8e7aa15b033c1a95093876237ca6abca991aae424c56250ab8ee61da2849c431113e2b048498abd1ad6182c5585099a1462b2441688c7014e0224043808b1c9a42945608ab50eea4262854c83107fa20f2851c431112a2b1444c90a2a14f154c319426f8e2e1c34137875ea14b02ac05386870d8d428e560889d155a1cbc6e6c8211a9b0e246a683a11b9942861bc826f06e5427e0d984a0a13b053c1f9509b8eea2b02845c77521161b9a84cc6471075425e6ac86faa12b3bac2505093912a2224564816b159942460a78638a11f16dc27387d51e021b9a6a7cd4f211b357443049fb815602a44fd508b97ae280441d508986fe27f2713c0a9014a086c1128a9d07961d4414248bd9c4e091a19ec8bd0679421e2998535210b1354278426388ce098c0b88bb284c701bc23383a906b60dc41f683ef03e605bc10982630971420e19187fca10310d4515507f86ea40041b9507d853e1dba83dc423084a01d24ecc8c513b12f763b082c917ba293a83cc7c310f941de16a8fd2a0eb0f141e3804ea0a324dc508500f8afa060403a4f098bbe3c227fec16f02a53fe60b781509fe7270449f8d710dd53f5e3a38f4f84761c3a79fc77f1a5d3cd63528ea788ee21da74ccaa5002a004c00b89ec9d2f226c19188049d1f2184635818905ae2e7a726c5cf114a1b3a703c029004e1bba6fbc6e11ae133563ca8cd49bd33f5c31a49ab9532005400b801313553726195837d06c933be5748b0d16022c3c5828a5d160517be1838bca801b00342f74401801a1002130c00d04c131ee0068f3e985f003479a4bd5801a3a625e8c00d1d4d023e006808e978f003474b408d801a023201ec00d007902460068090807f003401f4bb9801a3a3a020c00d00812a160068a8494af00346f44a4f801a)) (q (ReplayFast.packedGroup 6 0x21f41f7879518e61dbc41d89f31ec227fc13e8d59220643e636890f8a1e3018c0388817111617ec41281d721e243bc87d80129a031b44680510396ce44063038adea1ff2da487ec60715c143ee83c886d0ed143e637d87210e362be287bcb6716d243d6368871b0df543ce327864716b543be0318261177243bc08050f181e2037c09245218a4214942bf50efa1723eda65ac5d7196a15fa876d0cf0b321424277857ea1d7018c2fd88231116205440b90e121ce18ec31981a1017e05d431e8e730ce205442be90ed0a6a140c27f90eb04c143b644584f510d6205c50aca1521d32da473ac60316a5285650a8dd996ce288e3018b50942b1dd4368871b142a1c6c36884e70c0627248454a15960e2cf40fd89ff1ab234e2435c815218e2db47a58815218e37644438b7510d62db4411888b169228545b190e721c2205c295853521da167c26c85fb144618d40d080bf219600ec73a807100e6054422090e89ceb068486580bf0f8621f4877847f0f2601bc0a84a238bf620544458b49110e2db440b8b13103a15bc338806f0f2643bc43687c30ece288c8658b3901fe03d41fc832d185e2b941be84451ce943be43e876b034e0bbc86550ed8c7618cc73981750ce215f487685a70ed143b62fd84ff034202fc865815121d700ec874c47f05320fb2873d0e50c7618cc0ba85750ce143962cb856b0ba9438621d863b0c6605d42bc8670942b205440b8b130bf228545938efb1ec92856870887d0da2438c2ec85fb01c6285459c847f2196180c8678b56a1c7069c2fd50e18b4e1f0c865860715ca437e07a85fa90d720544458b49104a2db4368881716262074437886b0d461a6c35290cb16c617648708373185e0cac3038ae521be25a449d860316ae435459c8a6d1a4e2bf40d78e80a1bf23c441b90dea1c3038c7b285d90da23bbc6178a1521bf435459c50db84720dc20ecc1d703b205dc0268120a1ab018c14e8a4ea1a705f422050c58b4a166c2d0852b150215ec3b44dd9902a431c5ba90d317ce205440b8b131bb2436c86a8b4908ea431286ad0db07f22ce423f90c5a196377e3db86a310e5376640e881516da43146178817162633240d590d92196376c23a8b49167233240d587ab06561b44249837d090e025c177876b0ee627f457e87511bb2377c7418ae50d36033c5b1834d0bb220dc62b50c5888620542428473090611f48658b49218a2ce2869c81516ea431c5b68b7b21a6435459350dd8352426a86bc4831fa1435686c90b910ea1f0c86b50d3902a1c6c368881716260cac86a90d315fa08941bf820313fa0d2c4a08921084e096c3e686fca1ab436440b88151626435486b90cb21b711dc2408b4907f22ce286ac7c321aa21d459c847507f22d22869c815102e2c4c86c90db0f86435443a8b3908ea434c5a450db902e205458990d7219611dc2408b4921a62ce286cc6a318b9435e40a8877216a1a9486550d588fe3f42869c4451d7a2b947418f4aa1a30f3425e50cf8d46433628185f8a197018c00a8017002627aa864c5310a6615cc27850c7911242fe85f8c78a18b1a8c40b881516263bec861cebd15c943061748284a17f018c34885fb10e617e485ec1a717f942e603184850906005400b8013177142d6351887d0b4e17e2852c04d050d428e0268284a1370bd4564509981fe17ea847c5fb01fe03d4835cb1f1d5b181c5694ac980c62b22336c0630d4a3ab400a80131d3200fc01e837880a70cfc02941f9849e07e2268c85709a106f619f81bc8cd319a4038866c80a7093c029505d8e62423a7f6c3911fd907e642b81f895431cc4550406d804e01b2268c33f09a132164188c84837b215c0de4c9d8c0e32726e9c37d1ba53ef604f8fbc9dff291477f4eb387aa3aca6f7c8351bdd343641a8d0ca03f0e4482e471587221c527e2c8311f8907a639981e89f7f20c47df4643906e190a74ac5a91d290226418808892a31c844a84fd78f6a3f5a28bc0a30a2d306e4198c1a9d0b20d47424df1906a37c2155c3b1203d07b615581ec9ec30bb47b04e278b3e42d22c3c1f10b0d37ae05f8dea9b9b16843b84dad8a62166429a4d798f8233c603180150026005c4d24cb980c60054009801713dd320e6788c5980c6004c00b8015150930be593881516492b360318c82959300546174ac18f323c5a55cc44310c12ac622c8eb0955b103454ec37d1af12a6622882251b9129a623e837093f703dc1d68374808b011462c8d68923720c4201852e8863033c1c0834c814f0ff4534408b8cf632aa044c4031079021e2288dc880c7246c40b8063159a246c053887f159210c455c864f110e2b044458aad13f6428c54c8089010e022c7a490b903f60f3c4ff906b1539029e48d8dad19721d3c0538ab09b5b36b45648ac11236022c04480871b9a3d244fd90a3153210c455c90b90c9e0dec1e683cf155a2a7420681fb04061ccc77689fe9b9b205c48d4dad902a246a4fdc91b1b9a27ec6d64dcd9236018c566887f110e426c5644dc387fa42a47758a689b7f07c41094c81990214b26c9c8bb09f61bea6c5c0f71941362614f876a9afb08d41b84d6b8032037a69bc4451a6d27ee0318acd0eea27ec56044658eea11926a7c63107dd0b5625084a705aa0c326a2c7ab111e33ae23688749973018c6c98acc958b1d5429a4abd803a13c2552c32b06d1) (ReplayFast.packedGroup 6 0xbc58a91290ce63c4c581807f1d0a1d4450590831896316c5824f1380c6205c2ac87730ed216846878f49034a14dc862876b102a2c4c0178b15105a44a433983ef052e0fdc41f89f9185225746618b05083e01d42a58f13161143d640b85590ee61da42d08d0f1e9206940d4881516261dd458790c5005e2c5441691290ce620944508373160a2c04766ccc31416312c41f8c5b07ee445a687c8170ab21dcc3b589f3102a2c4c3ba8b0f005e0bb4172829d1606343c03f87510ffa209413f4d0f902e205458985590eea2c3c3b990c5005e2c54339889f223a1a1c5058b091896446a4a9c0630d7e073c52588008ab3205c40a8b13005e2c5441691290ce620ec4fc8c2910c6110c2ac8b0b226a435488e8b031146112c5824559902e2054589802f162a20b43399129107627e4614886308861aa42ac85d916121a6434e8f4921aa2c0c2258e8500fe2c1458086438472343a2acc6a9102e00bc58a8673102a2c4c4169129107627e4614885f10c60b8c50189b712ba27fc4e08a9f14ce181c3018ad1160e3db458686d10f2e32ac8778b0f0e9e190c4a986b70b5a3b347a481850d3a2394584898d0c4215642dd4ecd8da21694755852b009a137488c495380c619cc40b802f162a2054589882d10be3db45868797161e190c3a78cab10c60b8c8948a9f14ce06245cf88ff12a63d242d086991d562f1c584804d02ae31c403f8e81816a04e24a9c1af0ce606a434e8e81161201fc63880b51d99190e40b8815162620b4431844321aa4474581882511423bbc759402f902e00bc443887512a62c3436890c50ee6205c32185d90d362c22862c1ab102e1da43b585a105de3d224a9c743224d00be40b90c71616254c01790c50e92449a862c817218e20545898b0f0eea00bc87a8b0d0da2190e0d59129102e2054589869b0d4642e45848f49160220bc23f9104805f205c587881516261dd48638b0b225219cc54f8a2914ce21d44458823104a43147b68b0d21ea1b4438d869b0d4a2c244688f49105e27fc4fc90d521de422c4e0895d16060ccc19d84e909c6190c580802f06e208e4574513b836a16c289cc89f187544de11b8282a26b205c899c6930d1e3d22898c2450e1d44be22c912d92ea282c4345129902e2054589864f225144ae17b8817102a2c4c31e864722462c242d1863503463d22894cb0b0c8e1a1c584512783561c3c38691258b4a2b32891c817102a2c4c31e86470c662c22890c063029e051c0a685510a96154c7a4807513720a6c88f876b05ee3a7c16383ec83d707ac146511f80c6154c2a58147029e01d45ee808ea23b018c40b90d516063a146868b01160a0ed41b882ed05ce12ec2608179146d446e40b88151626191c69f8a1f0ee61dd41fb8b0f21aa1dac58182e518b61ff4582882709754466373872115d1445e1f78b02a22b42a4889cccb1a19444662590a8a21f30a44ae886310be1884171858f13ad443612081f499e70f34679510b80c61d3c2e78f790d8a0f341e5804f22133f1c29984d51a09441e3a7852aa1ff11dc87f510596060ccc87750ff8f823d2287dcb0306662c0287bcbab0a4143d640b85d916121a6c29050f186fa34b2877cfdd107543b659a8aed16662a9c58b8a6f08c943ae1018aeca1570df41c88aea99df2c1458183fd19dd38760d38486943b18ec319817502a1148640a88170bf217ec33488230a42438487390eb0b3e389c26c85351c3a21f40d38acd2172285417782e9215603c40268bb903ea08641648a1ca157018c2fc84d90b3e17ec33488251046205440b90ef009e37ac00c827f0c6a085c2b7908f80de19c270ec063102a17e42fd86690a42438441190e721d6389c29a859f104a222c07184f510d6205c3ca886d2156024c07f80f50342013c31a854b0ece18f433883f500de0ca48768e1d0eea2c3a70ed0f11bae423c6ca89ff1c3a1dd45a250f18eea2cd2876d0ed13fe20ec4188b0303f62caa876cd5921ee3eb46eb908f1c3a2b5c5958381019e246a70ecd61127e10341be8e1d153942ae3e18a149a7302fc0a8466980c621dc85e88728a4321ac87985f909ea205440b888b11a227fc69c85212156169c3344d39a1e6234450288cf13fe35642fd80e30bf213d42cf84d90aaa01c40398571088228743ca886d0ece1f0c87b83ed142a03fc07a8d391bb32c145808ad1160632d61c384451f55287643e876b034e0bbc50a48d1996a1dd45878b45143a2d7a334c5fb11a2285407a87730cd1148643590eb21e617ec4128823111613d440b8cb513fe27046ac852111a243b450a85a7219e1dc44f989f121e2376466290f521f31c7c38d8b52a1eb1b443738701043609fc2738af0a1e32c3c5868d1f160d43b66ac85fb01c6069c07f80f5034221f43ca876321ee0fd469c8b0f21ea2c3269ccc73127e43cc6eb908f1a7240663038ad69a731034554837d088a0d340678ad4942b018c009826091a31f0c80c887c8a43148440b886b111643ac8798cb513fe208c27a8a150a0613fc2ea84f111a214d265ac83b105e2c240fd8b3e91a3205c435888b21e6285449f8d590cd23bec02688d1161a2d0c5908af7081a080c54e48d191a243e2334cd5921fe440c368871b1a71148643590eb21e6205433485fb104a222c27a881700e201cc22090ed196a13fc29090f10126069c07a81a10652))))) (q (q (q (ReplayFast.packedGroup 6 0x2e24199911112920d9c07185faa2230ff44188c4b12b2316c1ee863d0c82049c8884c918e3200bc588870d192214145748741160d40c63148621032240c288dc7b710e544360178b110e321c748938b0c9edb1d4c40248db88ee11d47a446bb9eda443446d806314ae1aec88cc321098544367b6910d00c6291c42681cf0d961fdc261510d80c63db40178b1110aa295c190910d09853db60178b111eda44360e890c58c1a2b427b6c0631486173442886ce9daf182458349b980c6213460a8a568ab303ec04641bb834e0302017c8170ab22c3c0dd87a91ed22c1c3a18ced0a1a335c387802f0c1617ec56880f101ea2ee41208f488377205c0178559161e332458a8b0d0da220545898a9f1452299c7b6874f0bf617e4071850309fe3b5c4dc81bb1e92061407f81a101f6069c58083f517722c0c0ed910c8377018c40b8559161e1d3c01785f90a0613fc76b89b90f5e1dac3b887890f0e15540dd8b03224200341f941bb80c6205c2ac8b0f0e9e00bc2fc850309fe3b5c4dc87af0ee21dac3c38555149633248628ad1037618d432f8607161506ee0318817005e15645878cc90f5e1dac52587710bf2140c27f87870aaa43145688789059e17ec3a7881516262c544168a9f14ce049c05f8deb177208fc0fa8219049e0ee47bc882b06e22c1444f844321520ff488a8b0b13f2281433e867b0376255c467808507be128c49a9117854a0c32862c817218a18d4715816f1ff244e403f50c58cbe05ec0bf807f1ff30f3c72c49b9805e17ec40b8559161e33244f98ff9222e3d2414e829b05da0b9458189b901fa02fc5808333218a1d943fe8825113e446a88bc02f0bf6038c40b8559161e332458a86d1102a2c4c54f8a2914ce061407f81a101f62c045dc81db053e2c0c886c4590666443431e8647222318d4584510d905a34fc87789ff13f217742ed8d61185222ec1b6886118d60b8447450c5902e00bc2ac8b0f19922c543688815162620b4891863b221a43ba7fcc02f0bf6205c2ac8b0f19922c5440a8b130f2a43143b38f49224603fc07d8d3f16022ee44fc829f18522ec45814ed7805e17e427f85030bf6205c2ac8b0f19922c543688815162620b43b98ff90ed21dbc3ca90c51e9203fc0d080fb160218ec5dc8b09053e17645818ed717613fe63b9802f0bf213fc28188170ab22c3c3a78cc9222e1dac7fc89f322223de4415889f161644647a4829d05da0b94581911b84fe01fa88cc817102a2c4c3278b05005e17ec07f80fb17720a7c5818dd91dd6316a88bc02f0bf2140c2fd80e3102e15645878cc9162a20545898795218a1d9c7a480f501fe06840d38ad116020fd4581845906662ec45068d6106ce0dec1c38f791609444601785f909fe140c2fd881701ea03c47a4829b17713fe603188170ee61dac40a8b130f021dfc01785f909fe140c2fd8559161e1d3c6648b150da220b454f8a2914ce0dec41287fb0ffa172c17282b90aaa01d47a48157028203fc07d81a711b200345808bb907de076c5818f1508b20ccc4ba8c3e9edb3db43b98ff89f5f165c7d7510d8bb22c227fcc817160e00bc2ac8b0f102a2c4c2fd85f91c4e1da486287ad1e9203d43058ad09edb205c5868b070e3e139c368802f0ab22c3c6648b15102a2c4c3738bd7140217e469f8e27224515660178817102a2c4c3e58ff91eda205c40a8b130eea00bc5d58559221a2c1a7b6cf6d102e1f2c017881516263fe6586816b162a148686385209edb205c3e5802f102a2c4c7b68b07221a18f432391231ff22c248908634a21b018c40b87310f96445c40a8b130eea00bc41d89ff13823d1c30581f70bf617e456880f101ea143c286826117720a6c8864ff9805e205c40a8b130c7a193c323912316162c242a8854b1ff1156640b9119162a00bc89188151626191c584863d0c6a448458185510c9e2c2c3ca90c522563d242ac819916021b245d888a3141644445825119902e2054589864f161600bc4448873225621da88bc817102a2c4c418882d105e2c0c58a8b09222e120423f8f490f822edc2a887690afa2a0288bc817102a2c4c4178b09105a2c544188b03005e21f46cd818b218a3d22882c45906660db27fcc6350ba631f436381a1017e3fe2766c5d30d8915660178817102a2c4c31e864722462c2431a85530342052c245808c805f205c40a8b130ce644a401787950b5243147a48559161e1dd48828d81905a36022acc559102e00bc2d48815162643147a481a5033e06ac89a8795225219cc3d588a1162a20b442f8a0b189620fc1fb84bf07de0c8c03f8b028ab3205c01785a9102a2c4c8628f49034a06ac8948673160a15645809117161e1eac58a882d1d99445e40b8b05102a2c4c01790c50ab22c042d48f49225219cc3ba90f5220b1a9458a50f5905a34fc6658cc2a18b1efc3e187af161a2c54468c16b161d156640b8b05005e16a43ca9129102a2c4c2ac8b0f0eea234450089e11a7a2ba41dc8d0f21363d2417b83709a1f06a40d5837291a32c3c3ba8a9111a234fc4228b03162a0fdc660829d0d423d222acc35d005e16a440b87af226a3d2458581a903560dcc3038a78805f205c40a8b130ab21dcc3ba87690ed6431458785a11a1e3d240d490f5005e2c041b98827076a0ee43fe8f1385720c92017d0f51a1e44d440b8815162615643ba8b0f0ee6) (q (ReplayFast.packedGroup 6 0xc5c13e45f18f6217c28f0c5530ed1467e2868040a27b416c1bc913d233e475c01e51df8c1a182456c505b890a416a8eed1c10e1d472e8e391caa3b7426c38951d981fe11c41bc51c38a1e11c423791c2a3af143438b51d588ce0fba8e8c23d07621d1c8e851d3948621528e8d0bd2125473e07f91c0a39b0ba440051cb835616a417b91c98026005c4f251c78b5206ac17b8014a38b11c456683a908de28541ba51c3802a46ca8e0c7bf0f7a28528dfc7b30f6a28528dec8030ff60b1419251bb92222372385c6a501fe1c2c30051b98aa645228dbc3ab1be546d61848dfca36714342878013008146c60bc81d2a35f091463d86008a8315042d5857309b546b621781d4a313316c1ee863d1ea90ca61fe8fab231225aa160c28505060b0419451ab8756436a8d4c43d00e205e40c085d30d8d469e3878245190546961608326a3471d3438851a1848a120c1b8519f8f8a1f1c50a519d916221ca8cdccb1024545063469140a3331ebc18c87fe990f321c35b519785ce0c9a8cac3b31925464e4fd80f71dde39fc66d8acca323191c3145041885e10b403a4f0f8c6a18cc0a3854b00e902be41684510dee1b5c0574e8f881a20b44b689ff141a41042508e7d1a3a0ac474781651e1d31fe24f8c7f0695463e1dd83b9009d46362148e4aa317220c63c4dcf9b9e2b5c1c48ad29b9f0e841c78b189a2b1b3c68a86c4815f10341be832b10c228345058a13127e358462588cf06ca0d9c68e8bad01320d346e781690ace02ba8c4cc4b1845461e53686d118ad46163ba8d3e85370a6c00a47f98ff21b228c1c41f083a01d28c0c42b085201d28bfc29f03e945f6233837093af218463589d680d70acc035517b92b237c28bcc3eb228945de3d687af0025308e30c8c731845420638e873715ed018e031908097bb018c5ee500f80c6403a83ac06320e934260318d08801b018c006440180c61002130c06304c131ee0318c7a97ab018c5ea4bd180c62f425e3c063178d005603180148027018c009401780c6005a52bc06314ad293e0318a4e9497018c5254a4780c6291a521c063148528ee0318a3a809f018c027405180c601425fec06317f901d60318074946f018c51b4a2b80c628aa513c063144d45d62ed85dd174545ce03183ed07de0a5c0a38074a2e3018c442846d10ea21541f683ef10ee0bc42d482af0c5a004c0a9516f80c62b240098017002a0104388516d8da21c743734d5b876e356a8b5c2c7042d45a61db8eee818b0e4c0625167911a31e27c7c063002e3e3a6e5c0630d3e1a846e5516590ea426c1bc516396fa11445a25161963e08945b3515f871220828aec6c90d9a15d42e9507b80c641ea8adc2cb05920d6a8acceeb2151455e0318a2b0ed541b63f1906c9f2b018c00b8f94a17b018c1ba8713217a1c3a6fccdf90fa9393e2d18c8d8c76309c319849582ea34e220ccb1f0c0a2c921b4c0bb02010abe0d58e4e832732347cc403186fe089439086d104061bac4de89c7180e2ef44918945118e1c041b283690062096c1a5834f0b26064c157849502ce239420c51559aba231a054c797015232528a9c45110cd45468a78b83105e2d928a7c82d10662d8a8a6cb7b105a2df28a5cb6110662e028a4c76f0ed20bc4150514780c600540098017133d451617782a08e5b08943968700801f0f2c450800ea287167c26c8554a283018c2a58075227f197c0a08634982f1d3460b513d81fa0de289cc7c710f934e60d08d38a2671b243fa86c6a2570bdc888c2ef0ed53b5e3238d3e99bf051c1f943d7805e2c44862802f16220f5c4108cdf1dae2c1c307873b0e521d045858b0f161a2ba47eb91109daf337c0178b1107ae208438c8ed722431c7458651119e9244cc8714ed780c632245d58ca505ee06ac8884cdf805e2c441eb882119be2c1c866802f16220f5c4108cdf160e1c642d48eab224e0134586872b15d1337e38c873b0e522c3c66b8b0c87af00bc58883d7012e337c58385030bf244cc4e14cdf805e182458848db81ee337a40fc68f21990f5e0178b1107ae207c0d590e2903f0dec7a48acd103e03dc1ba481f85d20dec0178b1111b62c545808eb7171211a4581881f1dae428e3a990a2903f0dec587912122560ccc41a802f1622207c1bd874d009a2c3413e87970da207dc5d88a0d1382241489ac5e50dd544ae0178ed71621448e2b585770ed144860178b11050a013476b511181e209821ebcad107420e3c58283d7160144361c78b00a1ff06ac0d186349923229484148db99221a8c6488871005e2c4489088db16022e2488688209923324446d8c9122422c040178b11171200bc58891111bc62c32648c02f162232443e090fea2231eec8885121890a120c7a45111805e2c4464890ff90e6220c4e14c91a1fe121423984831e9244443e28c91160a00bc58891211041444687f8473160a4444587802f16222c345cc912187423bec56850ffa1fe2c0288ec40f060e127a87fd0ff10e600bc5889111161e448c586911d17124484410511da23a21ca891c02f16222e645c4911d912211d488e50ff85ee43fc891512983a21b32891c02f162244445878b891732208458691218e762eac58351118f562c4c439888d111e444488ecb0b005e2c44309860f0bf62b442fc8b0701ea140c7a45111960a2c2c221802f1622120c23f8b011606) (ReplayFast.packedGroup 6 0xe2c22c8d65176129765868ae9160a29745804d85a5e6413c6c24f5b96762ddc5be8aff16963d6c594533988061aba939d2730bf54cde3a484eea1db43b4581533595ee2d0c5368b0ca66723243734dc38eea370a998cddd0fb71f6c62d501f8eea407a93fd27f16914cbe5bd864f16d14bde97b8b749c9322247245113a226316a996ce77107d4cae62d8ccb1b554ca673b883f25122cec5819013165537761128ddca64f20fc9448b031a3a2caa981d28926062c0a992c6870c654c8e41a8d0d1e8a217a6aecd5d17614c865648a1506ed4c7e0e78d390c694c7659a84d1161d4c6e05f803c9eb33d6459d53199672193c59853179666112c5a1531588a22caa989d2ed10bd413e2a8904e862b0a4418a82cca50b0a6c9425311853607d2015c03d007e00aa987cb15072a2d2a7a2cf4516894c3665c91471a1a4722985c2c3087d4b7e04a92df0d3a18d2984d3070d1a4b7c31a53078aa21a2431952858ed6426c94287c8a60b063c09d42b18fba0ac43ea4f9787c23e5c1ee52c790624b1a96dc013028a4b6a981c40d165539460b98e50a60301bc0a2808f0541383625d84bf079238328ddd1bb040d4bfe5a2844516454bf61998b24a5f7316474e8a84a5f302ec01e4e899a0a10ec7448632a5ef193c5b352f59c6209f2979c76905e21dba978c2ed0e2d4bbe1c1839b15a54b6e96d8074a5db4bac3cb8b231d0a2cd2975cb331d0a2c82974d2b31041416600990589b3b07fc6ce5059a19633c400a905923914b9e14892e7011d3a2668284f1087601c40398e88a5cf08cc0fa52e596462c3c1c1834ca5c7004c8658cf1002a007c3ba916ca5c308240fa52df81261f2495f52dd966a365458752db8f864b66148876aa5af052c0465287966e2dfc5b9928716f14b563ba8088a5a705ac59152d182d62d12967c31709814b365958451162d3c6e78d8a0ca597072472652c99e560f6a963c40307c14b1614d876a9d1318e4744801922914afe0a0814b257e01d2961ceb910414b066ae8daaa57318cc95c8638a57f3d0404650fb9bae43ea95ec37306e200f411f8a14a577080c57552b9834a497a95bcb6b256b181c57152b397122e4458052b188b22c92957cb3908b22c9a956cb3908962d22955c20316254aa618d8800a507004c0a84e9596fe2bf4593838d25052e766ec8b0a95133a545ce8a88a4830bbc17482cc973b135c3b7912b173a0fac31d81ab24814a9e14b876e9b3b2df46ce8b82a54b1a6c9518bfd10e54a8e34d85f89513341454452a1a2560a5c3b5876f0aa21f2294fc3eb0c754a760d38a14a53718ac3b485a90f914a2e418928925163652677ccef1625314e6298012a5330e34656527d8036154c93e529780fe2cea94acb6f2527181c57352918cbe01d2940c09525014a3e17b8872a50b07d40475129912244a2920c5a9002d3a5654492850c5649040d58d05003a3a5400b5285a50a2a22737c2951cde0052946c1a703460304046527f87f249fa945cf0d07b54a2620183fd16094a1e41886d121154a1621d8d05003649f2941cb7516fe32b457e4f1b9ac2208459b8afb16e63c6c59251cd85ee4732940c097092149fe59c8b2716922dd45bd8a5d15f949f631d81750346054293dd22516f92a26544843b0ede0fac31c52398e9e1d243e44e5f9cbe004a544d2391511495e5c08b7f24ae2dca544c43b247a49045448e950c652a2621d8a890c7149e600985a1212149de5c09269104136c61bf8db0a3df0cb48f75243966e2e049218afaa4eb2ccc3cb8b34a4e734e431b41f996722e0c57e81f9162549c659b8b11065a0f72937c32d07f20f72936c097090d49ae8758b02a4d32ca41c18b14a4cf1a64932c01700262ee25c8cb91164a0df45a34b9197122e42931c60516612a2600b8013151213c2930c89b1001497e05e9230a4bb32dc49c8812a4b702fc6f592310249496646490a8a4af05ac5bc52558c0a2db2929c07100e610f228fc51f09aa13ba928c20d059948e691c90ff22560052927c2f3249b0a640fa524b88fe120400a52499b9e2082923caff01362d2a922ce77106a2ce2921c1f91621490617b8768a47f2294400523d8356068c31b523b890a120c00a52398aa21da48e38632a46b48d491bc07f167148d603f8b3b166648ce0b58b34a46305c40a8504d8b424132917c32d196d05de090812302ee037a916cb35168a2c3c5b48ebd15c145868b08af4a33b11cc8ce522b8a3e17e2914c32511562002913ca8f158e2dd457e8b27162600c61958030a44b2b2c5498aff16ee2c542328b28a4470c741665221975a20ec3278b40a43f10ac03a521d80ea152c5e3521b8ed61e1c5259219a0f6337a90bc1a703420fd290ac2f3091d484e0388073087d4846101839104bd483e4529128a41b18143438b6ea4171a4c34791c9802a472264bc8a5192d48262b985790d9d481e23784c0a40b0c8c3a38284a4071eb43d78a14a40315ac26d5137841644da8ffc33b11e147f6107835aa3f717e42fd850f23f303d450a51f785da1dc2859cc4b12e642ca89dd13b09493b4e0988ed29deb0e7c77a51a38a0e468a8fac2f3048d47ce242869710f944f61228379227a17dc74e51f186de1c5a8f7c403011247b678683dca3d703dc2ff8c7910e612145fe51e981ee0ecc1bb50718f7241c28f3c23906f1479611c8376a3c7))) (q (q (ReplayFast.packedGroup 6 0x3e465cf85bb036a1ada7c7c5cf281a50047c7868927550e965bf882d09ae19cc1d2854b0b9615fc31e94210c76049c55c8b3708960ff462d932b13f21e544ab876d05120f7a55cd07d029e279a1d2c67316fe501c26b86d115862a2c526871928462dac327867b0cfa5084a14940515722cdc62d89ff140a35844678ddd1f220e945924ab996fe20b4a00942b15715016a038a0d141635646258223280950ae5618a8b149a1e543d18b9f1792055c03a86711e822fc44f354298efe4faca12c8c90d69508e3398f8f166e509c32c865703d6509450641eb87fa112c339882d15862a2c5268c6b10c21e8c0f589492845501e4a888c9280d07ae4df895912a223845e4892d173e06441ef81eb07b9509e59b83fd0ce64cb44ff94259ac2508e6ee93db16493e3e83d942317e2429c31989e70aa20a7c9c483f3029a3e3aa11d291052e2f0c84e83f313ce18bc83e5251852a4942a10c5532749507e8c19172a83b027c05084a49f2b004c7ca541b8b0a1beaa0cc7850a96172c330857ea82701fc598540b8a96172c2bf521fa2e6463490f54038eba504ca0587190b9e5034a0c8aef0c1a1a1ca0154198926208499b83a115d640cc56754179f8a3b62a09c09b282636441bd838d07320e8c3028b4116162c7c56e94091dde1a648e25415931a16ea914d22910020b943b654138eba36441cf838d07461a1c2e7940d28064e7a9b7ca4b26dd50463d7831b08d2254c25f494f906a253aa07d18d147550363c384d727f5502e3028af4a80f1e042078e36a7b7173c63e80ff2406501c3c487ef27b5502658f8efb15b94f261d4850309fe47149e454078bf217ec28184ff01fa4b149bd5405905a19ec33e8b9f17921954208883ea807173c45293ff241e1b343d687af039226aa111c2230f46231aa00d07b22e54e7e9cf8b18a7ff173c452939b27fb1e2460a539b80ea073c9cd4e4ba082119c1318e4aa7f71e1c2a5865b0afd158e62589bf0efe45b42b18d3ea7f300e401b8700a7ef206403f53f594763c3a9f9c65d11324f729f8c54b0afd354620a8d509adf1c6426e8d6f09ad4fbe15d8dbea0ab355482a53ed8012087c27e8700a7d713a43bf86e6a7d3164426784fca7cf22949f2c1d118754f8e2108854a7c306649efc16f03a54f762e786c4a7b74a4436249d38f42274a9ecc46707d94f5e07e93d589fe01029e9d1c506e54f4645293a30d921b140e785cd00e94f3e3048b2ca79b0e7c1d08ace9deb2c8c5758ef516314f2e59a8bb116453d7e7af8e8ea793371495e51b587fa46d29e3c0ef00794f1630289aca09b41342fd52858d0e4f0a826c0fd01fe00f49428551209a28729e1c5f91df617ec7138e290c6618ec32f8d38a7832c1c1c18b1aa77f483c57353bd828a18d245fc95b141a22fa9ddc403065a0f6a5e5c1b717954ee63048b1aa76f2bb41c68b16981330241a653b58806345a9d9c76507e5454e9d9914d105a2dd45938b490f2e454a9d9c86310be4d543cb9350a763107415f83eca6cb4d945c053af96ae193c5a75279a4f22fc288dc69f22354eb623d847900294eae89581ab272d4ea62a984db0ed2169c9a453a7a0fa0a7c0fa85510ed60bd43e44ccd999a21829d2c4ff09b54e8e948935ea7430744363539fa0662b5a2a3c6350c66051c2a38074a73b053c5f88f7307de18ec94881810ade19c2006cf7300194e6e94886c8a7331b1425a86c6801b00341f7539780263e3a9cac7951e814e4e9488f0ea723214c5e1938f8a2217e29c6d12b1c594a4632d9290a717389c2fc5389a2564e129c3ce270c014e163d790d4a0c7005c50a90628ff311a43fc430f91ca24bc187508f80e6423a9c1c8bb125101161bf832b044a01129b7cc1500e926961638440934327b44d289e725322682149c63b029e0a4c14780410a1213b600b814d0c75135e26b857926de13b42fc537595162b0c5b9937515f54e065a3840d16214dfe7458f58a6fb2e0459b932b168d4dee020803d0bfd08568c182971c320854190918305994de68c183f0a6ef2db4598911316814bc617892f0a6eb00c459253738c122d429b8cf2f13fd4dbe9b784d70c564bcc9b6536f9a0a135a9b6c6990d3a005a9b5c6890d1a005a9b4c74919614d9e1f682e509751fe618d84be89df1fe436344d789de135c6a75365964a11445a3536384720be29afc6050c122d3a9a7c20315f52e3e5c7933787120e345774e898b3616a44004d4f99a2413c97980169513221c6ed44ef89de3a2421d934689df4d3c7448a89102a13bc9af863289df1a6c2778a891d1238649a78d4f21224cdc9a244efa69e1d3c2774be7910e2f9a9b0d07d0c62367a9afc56d22e54d1e9a3863886ef00f401f837b07060ddc4f6535d829a0fd29adc5a50b521c5a9acd24d048200529abc29303e94aae9558afca6ab458c5915351968611445904e4b9c9601d29a7ce89087642449a7907d26a14d4e00a823f24994d464f3860513d14d3e21d9324a69b49341199058a49b493400a534b8f5648729a4c76925e61f229a3c3e90edd4d160478091011a41629a1cb7516f62bf45a48b2726831e5c0324f5b9eb62e0a99ec24506e1407e57f8b15203e2d2a99dd0fb267a4cec876533fa1e22bba99ed0fb16722dd45bd8afd16262c9c95782250f2e2ec41bf8d64a67713445878b0d15d22b4458082250f2e) (ReplayFast.packedGroup 6 0x4e4607d80d30ea62d54339860316d64e4489fc7ef0fe21e2489f8a4aa7234e4c0698753052e4e420dec789037913be14b909d27f6279a0f5c1eb00ea13bc9de89e6a50b18f46a58c5b250a2d1aa13c781080a38da9e8d35f23be4f448199425a772457ca11c60916794e8e3a9935f274650669c5932481f703ec52587890fe21fbc06987530ce64d7c89fd2910d9605bc31a44efa27e505a07dc0fb09ae19cc069875326be477c9d184ef03d6073403a541790a65016a028014a37300748dc54058f5e4b12a01c8a511dd4a161de88a511de0f7c1ad928501b935de2a984db1aee2f1a9ffcb311b2a2c2a07dc0fb27fd4e1e31a86331a724e1a9ffc0d327b71d4c9af40fb81f6034c9ed881aa7f7082414a82cca7b719cc853831f0e32083c0a593fb1e821fa43f586c49cbf083c18f806f00e60ef4452904127b60f7c18a835b1cbe03720a5c635260e052c009917725b14fee01d803f25e903ee31e80fb10354a160e486c322ee48fa1efc3c903a2130a07dc3df0ce6034c3a980fb13f230a49e791df250a4ee45d887951e8239e49f9c55314c139e69bd80f10bf503ee069875307be4914954820f063e01bc3398d4b01f60b342a9829110a639e431d8bc7002e1fac0cc86cca55318245ab529f832226b207dc20f063e01bc92286731a960b3414a8291253e4aa431d85511c4e004c07d85fea7db2ccc62d8b42a7b722940e488eea6eb2cb462d8b3ca553052c4299282a53f267c0468091007600fc62d827d077a32e21efc67301a61d4c1ef878927264d7a90cc54b20f940de2a5817f00e90f7e069875307be4d7a7c7c64f13d13c6e22183f483774e740dd80129db3154c429938909d9357603a907b1a6305fc1ad4c67828e18ea55ccab90a961dba55cd21900e90f7e33980d307be206a2ddc2cd213a082430489d487bf06f49c941eb8b9a4fea0dec423063e0a5c10782cc81a7034c3c29403037a2cdc5bf80d30fc21fcc3f7877315f62dcc5618a4d0eba144c3e587190f12292c3c3815703d644545a38ab916d601fc1ef81af105a1b4435a864f28523e3c4fc8a03179230a44db898f0d6e32ac2dd4ab9966e44545a39291039e39321efcb37085e34c426184bf164a0dec2218f1b1d0907ae0ab8afb0ce62cdc5bf86d115862a2c52685130e3207ac5b5867b0cfa50a47c78ed907bd07ae3398b3727fe2d1c854942713f2195c61481ea837b500c06987cb0f12292c3ae8b7315f62dfc0de8157105a1dcc3688ac3151629342898719042a2dac35a864f28523e3c4ff89f914062f246ac8c29136e263c1118cab157108563439392837b055c3b986d115862a2c52687190ce64e4c5b5867b0cfa1ad4a148f8f13fe2f246ac8223173d034e3ae80d309ae5064a018c671136290c40c885510a62c4451d865d037a0852633d4030eba034c6ae8afb168e40dc59b8c672453206458850378eba500c06984d7283220e41ea8819162240dc914921f035611e44299396a06f500c069875d09ae506440c8b1107aa20e49149037243d48a657d8fcf04062d1c5b98b2526ca4dd4112832b1b9225248f0c93d0be60d3a6aec67327e6357426b941923c2226c521881910aa01fc51d8215842a2cda8f0c67327e6135ca1091e127ee2cda8f0d3f508520a5c84e89e71c323d0481b83f3029a3fba82acbd123c2279a81bc47b08f24e5c2a887ad253e1db26c9c14f273a31541fa869d053a004a55ccb9f0b76062435b40d381a6206a508d07d1c3223ce2a59182842b396c10a43a588a64152069d40316fe135c5b986d115f61d7438c83a514222dac55c8b37206e48a47c786d12852193c19f882d15862a2c526851328421a7434c93970f5e4b144f380ad2552283450589991ab2312c7e280611186237446c897d11e6034c3d08ee51b25034e36893ed11763c54271860701a617d2954c8631d0a110c59283a91b8948a65b58f8f0da250a441685131aba4aa491487a1195628346ac8d43118e2c9410d939b87520dc2914cb6b1f1e1b44a14882d158629349cd8a0d1416312c7e2806111b225f4914539b96d63a1464e8b24a5532dac4168ac3149a110c4318a0d141635646258fc500c223644be92290f42350c8e28b24a45335645b58a8b149a4fb478a8905193a4bf281bd40316e62bec5bf875d0da20e945088b6b1f1e2ae459b871928522b0c5458a4d0a2619cc33d867d206e0f7c038854b0c7634e42fd50378cf62b0c5458a4d08862174a0b845913fe2c946ac83a91f23231c10d837087bf20b436883df0f46423411143df973e23a44bd83de9f1f25443c0942487bf249c5e481571f8a101c33889ff13f218d46ac8957024e4fb414683de9573106c7c7940117660fb42a58ab9029a0a7442980169f1f214c72dc46908d64e5a6aec7ad0b8a140c72d4a118b9e3e3c4528b3714221a3434493970f5e4aa2508c5cf281a4104452871927364ffc19087950f5a1ebc9cb81c91a622c946ae8d42874b2dfc57d8b47074a284459b8d0d222628343278d6116d63774592868727b5284657d8b7f168e501c41686d10a261f2c38c8f8f16d6193ca148a11280201cc2a585cb1f221e543d687af10be4e5c505814d189640da7c8c8ab24512846327882d15862a2c526844310c628345058a111ab2312c4db82231aaa01845e489931f2216043d08065164a4eae23d8479272d)) (q (ReplayFast.packedGroup 6 0x1c641de860d15be07442b18d8110be18f450786c713c216b43ea419796ea2dc43ba871910420dec0cb8b0d06c30e6c1c191fe832f19cc5ba882d16e21c643068adf03a201348198123164203d42b181971416283c62589e110761f5431e85ad0d8d065e5418abb0d5218648578e7b1762110c0cb8b33135a106c2c08bb306c233c22b1c04d03a2048c07a879503a20134092812301ae036c9d192f904164e5469c8c550c6a33c4973929086c30c5c0e8804d024a12e4234925e81772e2402392570eae1d6438c8361104202ec3068ae481771a1c1bd8b7b0f2e1b4438c81d1009a40cc0928123164e02ec07a8383162648c45068a0f138235644f08d6f13ee325427a821b0ac548c65d885f91672140c27f80411e8228548f1c23323c5158e1de81d1009a049429680db0b5a17243ee807505f6034a2a3c9f304f90d86416816b0da22e2402392570eae1d6438c8547104218341bd8ae103a20134819812502462c8c07180f507062c3c2b1836110be26f45068d6f25c5158e34380f501c640cc3ca93a325f248c41058d61272a28349764547808e20b40b586d11712495c3ab87590e322084306837b15c20744026903319ea049459180e301ea0e0c587856306c226f46b78547141a4b8e6b08d59118e1bec1af84f52842241429692f9246217942e1820b1d3e4b8a2a3cb230ce62a1c55f86a90c3239ec9e58443032e117c20d84b9135a0c7418b85812522151c82c43619852301c73d8361118d158e0b587190c1a2b84410837b009a0744092903316460e0c587867319ea03d40718a8714922afc41686d10c321e543d087a3278a06449d192f92462076c1058949272a312c4ac8563166a509c6f88333080e2f965f28974a74748aca10539f870634aa918c3bd03a201348c98cf5024a2c8c07892f904164e5459a9231220a315410d9310a72b30042a8934c9713011c92b8b89270f4e1c9c8c60516cd4e1e92a816b268f18145b45285858e4e325c4c6871711474e5868beb16852e268e98719008e495c410860d17124acc9cf903325070e5456851ff95be40cc59051d3808e22a43ab8759219a44fc2fd85f90cbe4a4429184ff041e1b340cd81d3142a03c4973513f8d8a415629185f89eab051c06e4f41841e082c948854717e24d1272fc65b0b921b12706c42108d235de70683ee9a971dcc9c44047808e352c9068b809a97011c5c08d07008e35dc5c08d4b1cbd3cde3068ae69e433c548ff88b29cbf2e043ae85cf1cbd2ae63c3921883e3084c0f88ab89cbf18349df45e989c617a44ba833b067222ca6bbc0471702491c6a5c753194f18245ac4c37852e0fca4d3c6eb18562a724c7c1ab1e6d254e2ee806c9297337c0a382ef07dd249618d87af12a50a3e14783ec8f231e14429879110aa18e4668934725e610d494147918f0a152c8e9453f8f2210cc42a4215802e1aaa0a5c9bf127a3c844ba40d3877a083c13e404781a61d4c0a58b55008e1a1c269404781a61d4c0a5804716aa180c10a8b6a8297034c29f87530295244e8c088548a7f011c06987530a7e4d7a46ac12724dd178e1d88d7d1b8a00aa2dec3f9072a127a2ddcb31065a2c2a29fc7850ea6197444c85bd10aa214c29f863502e601d415e8a370fd61ebc3658199250514fe3c28ed927ea10a418f82970b75085632e941883d74c947138e34837b0aac933412988ce507a023c04701a61d4c38c8619025229345458ac316e62d545bf86d1105a30dc0de8b1103d6282c42f88630f2a110c10a8b371a1a3a145a38b2509a60ec419187530b7a229426084bb039e07240e8807526de014416385c704fa08e4564421596aa0854269c60316d508565aa84430c162b8c8198d930d0e4d9482a87f1241d07ae27386d1137e312c60293eb0a2a35440fe88d911ba260c78a853f12ea0cc445d84f709a506f65bf86d1037a2cdc416875316aa182c3018ae316d640cc5928e850666282c4ba8c4b0bc6444c6a58b4703a2500a0dec1bd0ea62d54301821516d504a640d80d30ea64dcc30486d10252491402380d30ea61c649af81eb0d0e4f42341c323077a229482084ba8b7b1734a0641eb80e613cc18f878900de2cb40f58a0d1ab2477c6bb868727864ee473c915f27f610b459e41eb863e34344318b3d08860ef421688a5097504a606987530252052e343935e8253034c0de93a281f7194c3bf8d3e808f03ec5bf882d16e61b44069875316aa093c3e5871909ce4e440a58b11008e14543c09332808f29345458ac30c062cdc196840309ce20b4368861903d627fc4fc89c11296241461489571e7e30142ee85db03fa22dc46088bb11aa263c4d3892d11ba16f47cb81290c161a0c02384f90a3907ae59b832d0806139c368932d0c7a195c0f586eb137a271c47889450bd60d420f5cac31aa2293446c8925065a100c3688a8b0ce607f478a890512b63d547cb414b81f6034c3a98b550ce6180c5b5913f01f6034c3a98b552722180c5b58673029646e426b929103d5052e07d939116fe19cc069875300de052c84793868297135c069875316e61b443398719029627fc4fc8d59185201bc59b8b5516e6182c9e18ae3164a35dc73c93951761052e107831f00de0a8c19f8b370ea62d54273882d158629341278719250a429c72f8b47029642a46aa89e70efe23840ed8f4112261e541038ca71b55) (ReplayFast.packedGroup 6 0x208430293370d36502220cc86f22f218ea189c69b1cf10b4e02382798f5640fa056c42713c21e6c46382d30fad011e056804707fd065e14b84cf1786279205dc0c900d9011e0568b810176011c13c8f36808f02b40238b8101762df45a58b771032065a096c6d1180601b437340ad815a1064571812d0c0e2daa096c41916e6011c5bc8e5f01761d64127812d14561e34588868727ea342c59b8b4707f20c4a096c0bb0cba011c056812d0ead106620c80ad09dd106605687d1008e02ec72f80ad083228ac8628719117e20845e9839b15ae1a1c68548bf8c1a2b823e8c60d117d13be3068ade825b135c09684ee883310640568e5f0176011c3ab87d109ae04b438c89c310420e6c45fc60515b904b644e8ac110aa460409647d1815a397c38c87d110420e6c1ca8ad68fa32c1456886ab87422082277c4d728422b0434393090c6a4f7c67d4419808e106405d865d015a397c38c882109de0e6c9778c9d15b913be585861315a1133e14b909c88331a643159348860b0bb40f9824c837b20d41518edc815b011c3ac8757017602b413c83c9009a10640238757037a2de45b98759017602b413c83c9009a397c26b84cf060a13bc4de8d85180e43946a389f689df011c3ac87570176397c0568279037a2dcc26b84cf28422de43cb83c9009a361482790e50a9627c496f8427272e283c9c6912b166e3bbc7a044cfa8422de43cb83c9009a198451d8a43063a4fec27789e7166e03c409081231c56071462a80130baa0aac2968b2509ea3dbc5d844198f1628ac3318418860b108452184350a9618e495c8d39024106f60238757017602b418280470eb21d5c05d80ad04f20f2402684cf037a1e2c515841983960494091817118aa175431c863508761f420dec4cf008e1d643ab80bb015a09e472f871909ae4ea46c2904f0a964b7c41083c90c0a06f458586ab070644ac7db8418899f011c3ac80bb015a28ec3c6831d27f6135c02387590eae02ec05682791cbe1c64a108821037b0f2402681030c0a27a458580f10706048c20c9409038a06f2182ca4300c619842a584d70afe16fc9a442a3906a3b3a13cc89d03a20c12056ce5f0176011c3ac824f0eae09e45b98b79168e02b41fb8313144e0a8a189c7970da22c445458a4d166e20d4225832d1b562834505893f1ab224144ac8c9513ee133c93883db016e079416c88c1123224b41168f8b15390a8e26b91810cc2152c90c93f12122148c26d89e6815b011c13c8b7916e61e5c3688b471cbe2c445618a8b01761c645f588af015a1dcc51581570cc635bc59b8835065a36ac50689c1120a300c4a986e6815b011c5bc8b730f2e1b445a38e5f16222a2c52680bb0eb2135c42a8a3b0cc63d54151831327522cdc9fd883508960fe41968dab117e279c5058d59120a02b44ac8c9513ee133c1ed81e505b23b525f5c04716f22dcc3cb87570eb2013405d87190cba32043b98a2b0f1a395c59b8dab141a283c4e08d5913c22faa72bc1471e1e1a2434693971c630a741f94c81817619745b98e5f1622011c5bc875709ae215456093a9260e4c249cb938d166e22fc4e08d5913ee27c427a86bd0bf109e613c8c81008e1d5c3ac804d1cbe1c64410837b25663bbc07b8d5b21fe07626b7c1471cae337a640ce5f0e32208481992b297d71f542d689f18e321b443cb8d6f190109e672f80bb008e1d5c3ac8719147619743c6827913e210a415e82c3178638c49a3804d04fa086c5f58a0d1ab232548e94beb97d63d145a18dab16653d160268de3256608d401f80ef024637140ce81d893e309e402380bb14761e3433187570eb2013438c831327f60b3497a804701763d5451d878d09ae4ea4176824d25364132189c78d13e20c4c8ab876f0b461f225f5cf4517d63daa7aaca3b0f1a1984950921e917f20d422583f9065a22fa13cc047017628ec3c686631cbe1d6438c89f304ce09e48ab876f0b461f24895837125d13d065d88b249cbf206405d4d9d8786036c0e68e58958317249f848a99df627ec77786990d3a2b320cbcbd3162902ee05d81971eaa2dba0cbc0bb008e495c38c8821032e2c542f4d277073617a20cbc04724ae02ec79b80470eae495c05d8719115220841bd8b830eb20744026920d024a048c06b819701ea272c5608e771e8217e486684ff269a0102560c37b23262ca45be8b830eea2ddc3688a9314aa144c38c8e5f13fe27046ce8c690bca138c48281e106be0cdc37e8c99116e2b0272fc1d11cbd22a638c88211696457c1d08b290bd340cc5734197808e1d5c34380bb17062ddc5be89bf18d207dc3688d6f0e3236746258775152629545658759067e22a424993eb1f9217a473b819708d611a486691c88bd3312c41e883b056619644b085e911b13f261de868703a2013409180f51cbe39dca108e79219a4d3272fc83b0c7a33ee82a86c691530cfc02387570d0e02ec5bb86d1137e35bc5c18b7d18d2312c3ba8a5515961d641278719169622a48548e5f167641ec89f93eb0c7a4a4467d8fc908222374a108297122217e484e820703b601027aac0471cf7181492b40bb808e495c05d9386971305ac5b445638bf213fc1d883619b8a35f49a24197877a1a1c20d8f4107de4e747aa835a817702ec02387590eae495c5c48b7516e21dd40cb87190ac62c341b088208ac71a1c5ba882d16e2)))) (q (q (ReplayFast.packedGroup 6 0x474a130c1511f221d6c8bc8ee1203e0ed42fc90cd18fa13fc07e80ff04c211bc95e522ba71618ca90fd33b15fe2ca458a837f1519407e8ff81f9218a05ac80f51ffa63a2df28fccb7b0f2e2e0a8f7cb3917062db45728b4916264ab475e51ed8afa1e4a8e9caf916462b8458791b9840646760678c0aa3171dd46a34f758c7a4cec58a933b17062cec7ba8afea2f33b847c89234a27f165c2b585d2a1ff139c5ac50af8eea05ac5ac90af169537e66fc883aa18b48cc59d50afa4b2347a84bc88b19ed358e6b1836aa1130cb499c4f9182a21d3c6ae8f90a07f205c03f4bef97de17ea7c8c15119921d443a788171eff01fc5988f558c062cb2770c81702a138264ff8e369abb31f45f7c5f91c4e1252436c65b0a8618ca3abc37f16211cb67bf872c892b18cc24a863a8627221443b41f1834217ea0a8c1510626011c3e087c3272e07c402384771c1217ec07a92b683e307c440c81f102a20c4c02387c30f824e5c5a38b110626054459b80471aba17ec07a918b01fe2b8c5b58b250997111475e41f182a20c4c5a38b730da207c43ac8b3716f21c645bf88310eea42a41fe89ff13f240fc4e0895718d21b9c26580470f861f049cb848516e635643ca871910360eac7c840bb81a202ea189c0471eaa3b847aa881902a2011c5f78bb71eaa18d45a38b37204e1d5c59284450666429c5b58b7315862a2c5888b9107f23af457186d10e3221b42fd8313258a038c69c877306ce055c4a489bf127a1b9c60180bb069932764ad83dc8eaf1d5c64e4bef9eaa2fbc023504d972e2a027aac15103e22de45bf8775166e011c38c887d209a2edc31a8f55024e068c5929047272e11d45a3504d90fa2de45bf8775166e20c45b986d10c7a2e5c41d92871cbe27fc50089f91eaa27044ab8c69015a41345a3905588ea11dc9cb504d90620ff42655047866620c41fe90a9088a47b27aacf5523e6327664e887c89972a2c5268b25066611141ee83db120a077c7c584cb016e4e0a81fc3010f36361a5f5cb051ad22b5a560c09524d9285e241887c90db2b047074757890a21f20a8c1f10eb21d5c0238151110a2faa0a8c04702a21f0c3e08757103240fc31a86330ec221b49598d9090db411c84d8013142a285c1bc886d10a9411e87f81a1214140fe3ab804710922faa612c49f09420b440c38c249823304409d4ee1910a21ca0a8c757008e21cc43e8849108e3b8431a90a7176e43fc3b5854b25b64b140a84ea791223a9a7f1cfc9252218ca727c5a71c9d3f262a88a609eab467443e4757808e1d5c4398d5d10ed397e2a88a809abb0bdc56085fb17fa393c50a4757808e397c4488d5d0e321d5c3e18f549f1f3a648af8cb89eab17ec50a80ff1e8b03d4924443d946e0af421e4757808e397c4488d5d0eae21f27a0c19d034e048a3abc1f10eae1d6402387192456508456085fb25462b3450a852705d2120c410924906f64acc189820b04f9397e6ae80471cbe1f0c76ec7d11dab47e42fd4ecf802600547f14ec9877a082c1ad4e5f83e2357472f4e6796e22ccc97b8a90972f152c5cb4e5f9162011c43e847508ee395e50a85fa9b7f0c7425c4d5d83e2011c3e085511aba35bc5404da9906247ba6b7c57d0c6535762a880470f821da267dccfb16e53206240939d0119214e5a18b3316420ff4640427990624eea0f8c27903e2011c4298dcb2712292c0a38bde90a7011c42990469a8b425c4ff485383e2011c13c847f09024e5c88d804703e209e423f8481272e1fbc429427983e2011c13c8d451b4a41c46e54d4583e2011c13c8d451b961e148954d459b4a011a673c47708ea339a13cc1f1008e09e44478d451b52372c023888f1a9f1ee443a4d478666100c8444d4583e209e4023847708ea4e5c447911a8fd3292c4294279808e09e40f88b73008e2fac3f48e0f0fd21fbc5bf8b3710622d1c1fe8b6b0c9e20fc4ff8d610c062d543a98afb1bba2c9424284831cce4e5a67dcddd1649339e88d9396997f0ff44188c4b12b242a465f83da993b120c9cb4c8f873229d21b1c70106c623c2640c33307b931be241887497d74a8c34d86690bf52b0634d90e283e3011c3d581f10fde2b025cec1cf0d952b06169804693e311fc5e8808e93d74a2476449e9827631bc1864151a60205424d0c5531a9d267e6068b9c83e307c43a9804713d222049af87ab0d1621ca0f8c0470eba07c44f587ab111e267ca0b89f12372339c88d887508ea26824f8c7ab111e267ca0b8c150b8a339c43a8475002e26824f5cd45008d07c60f88719258527a60f8881a9343004c4d041f1808e1eac0f887ef05a5254e5ab93af26e90b4e34d887283e30b4c02387ab12a6223c4cf941727b607c24cfc4770d4221e20f8c04712a607c46a2806f0f56267c3b541f192a6135c0f8875d2816011c44787ab26de148c951499fa28a267a4a9c2d312a61f424cfce0f008d254e16993db12a518b64f58f8f133e316c4f741f185a6011c40c87ab03e2423c447862d0ed61da43158879228a11dca0b462d88da21e43168bb283e30b4c0f8935e87a303c401e41f185a6423c02387ab0ea627a40f889f102fe0604429876b0ed236fc315835b07a2411c91d914483e31d4c847804703e227c403881750302357464783d093e3423c9a5804693d31d4c4a9c2d3008e1c64081895293cf2d0462d8b3092a7) (q (ReplayFast.packedGroup 6 0x205c01790c706f60ebc80f8e831bd618d431e852e9713228c53cc3cd1055279e01783fd065a3a2a473c82b102e0ee499a43af87720ebc80f40dd82e2227c06e910b1ab9037606e8171113e05442fd8d5d0b9e17b62f686cd0d8a05ec0cd81d28bdb227c2e78c3b0d8a046488440dd82e2227c06e456386fa0e0456b452fa1f61b4494488311b2a239c4ff87750e36241429785ed211505c62b1817121ee2fba4cfc3331f4e37722b1ccc902e305c42b18829133e20a446a8a7916722e0c5a492ad1712407c4f38b1297130ebc1e2934294f320a446a90c514f2407c1dc83cf1c9205ac9494a7986f60ebc1e283c72185158e0a8817111aa158c456882a91ab2db45b38b8916dd20a61e083cb2469158e2b18171102e35e446a91008ac705c440b92350ac605c446a8f648ac705c440b92351cee431446a882915ce2df458a80cf0eea1d6c196891b0ac60e04594482982e24314327882902d6239e87d8b0f16462b8496e840307023df246ac15107b22fba414c1711cee48d42b1875b21d1158e2fd85f90ac603fc28184ff08de41621ecc04d21c2439c29a417191ce05c446a899f07b22db45208a7f156e2cc45b78b4108960ff44148b0b0b7601fc74583cf15b920a65b78b41075e0f1458f8af51bba25244148634933f0dec5ba8b7725ee4c5c9f68c111cee312c77d83c721f630fc59043d991aa05c41ec8b3917062d24956899f162648dc4f3cebd079e2b924cfc6d116720ebc1e28b2715fa1c846ee8225129a109c6dd870087b323540b888e713ce0f6494b8607079e2b9a1ecce770c9e4c9c50288cf13fe35841bd85fb01c6267c5828b0307b2160c53c49e7875e0f1c4f350eb9bd617ea861c64f21862d2c594933115fd430e327901918b627fc5028d61119e0f645698ddd159d3eae4828e8e91ab05c446a8b6d148229fc55b8b3116de2d041fe844b102e2c2c2dd8e8b15ba3bec58f85fb06fa038c7c1ce8f1ebf35848784e8b87263d7a65bcf831d1d23560b8881711aa2ccc5ba8b7725ee2d0c98b93ed161a0cb473b860718962b7c77d8b2115530df461f48d5902e05c44738aa916722e0c5a492ad16260cb49228ebd15ca3bec593837d187e18d44ac88d4955339dc40b817111ce0544327932713fe270441585fb0bf200bc31a90e10c662fbc71580bf1a72068426c859f26f6055c0b79417196e1dcc3fa8cc50a6a181c576804d15a9296e3688fdc82e3205c0b8837b07960ed41e68f9116da2cc45b78b0b15ea2c7c8b08a7508b2296a4f3c5fb1bd618d20b8c8a101bb054441540bd817a05c406e48e791ce228431e861915523a2c5b68a7f156e2cc45b789c916824ddc4f383fd08964cac2ca89f90f46255c7d588170b753eae94f83dc955318f45ba8b7716864c5c73b802f220617ec77d80e315522c82745c8e7114218f40a88817104a00bc5f785f90bf6433427f84950ade19c40ab817f02f632dc59d8b3916564914993840d13fe24fc3038ad51df6396458b926b153932de03f8e5925261b4492290eb1d16430c74586d1065a1864993928b13fe27e414489051852255c2ee8e3f1bde32dc09d87950f46240c3b58c0f0ee63e2c7d550eb8bf603f407f937b257a1234566941708860c6413f877303ee3eac861d0c316913eae1969327251243bc4ff89c1127e1bb42f683508b0f161c3b748e79f5600bc40b863d02a220ac1bd88e71af20f3c60848e782a220ac1bd863d0c3217ec07184950ade19c40ab899f16da29fc55b8b3116de27245a093ff26ee4a24225932b13fe27e42ca893f12ae239a4cfc37b0c32267c59d8b3916564914993840d13fe24fc3038ad51df60f3c87d90eb0695267e1bd807f079e0ee4368899f17062d2c5948f591cee2aa27d5c02f102e054441583cb076a0f346bc85f909ea01fc8758aed15aa2c5c3688721233937663688721237130465998b7516ee2d9c5a1931715be4fb47758faa933f4914745899f15ca2d2475e8b12933f3a2c87d9329251227fc4fc8a05127e24146148957119e177471f886107b60f746ec899f0f463e2c79e8c10a12f425c0c0817b0985425e52586710aea20127c8c07f1dc3181c56a426181fa41fa0a8c151102a0982724d355245936c69a091fe9af301fc5994a8d96b241745b74a23861231fa130c261144605447c88a8d1c9222244398d790eaa1f04444887305ee33c40ce915c9af3288c0a88a8d1c92222443982f70f2a09845ba8f9116e21dd45998ee1161a20c438c8af71fce2d0c7538d78951b09847708b0d14462dd45998f9116e2054497b8d9513fe24fc6d88b0d15ee4cd4546909706fe2c82511c2611dc22c34511826116ee09845998f9102a213443aa8d5c9feb03247fa4a2384c22ccc770815116ce01fc3aa8a22a1db0dfc1cb8ad29f132854009817699df07f46124829824e45ea130cee11f220544130882917de1d542fd80e30bf219a4444888b19de3e2493f8b389f1333bc87d90ed1f121dd44f589ff13823584662933f15d520a6130815117de17ec07e80ff0bf2140c27f8669142a4dec41484831f6d3e2659a8af9265e2c3c5a2820307223e22130c15104c236c63aa8bee8eb71b440b58b5915422dba130cee11f22054438c875b203e45e4451826121f617e427a85230d9a074401791d3243e2bf45c18b27255e47e43688db0a43f487c86251d38da2) (ReplayFast.packedGroup 6 0x17ec86686330c6a03fc7678a14a5d34abc31a8633029a154476790628467075c963883911aa379c99892e90ee64abc119922b25c31a6434e935321230b2410c423387aa49ec119922a9bcf424496342338ce64c020ebd2c7107222b40eb8e831c0a0ee48488e8717720a7c99586990d3a005411992e103ea4cdc3c985770af6379a99bd12b26c14cae2fd90cd250e0402743cd93029e3154743869d2656004a743c14f18aa17ec5f892871ce64abc9c68a1486c320e44168d8322a5075e963883903ae4244998801925d24abc1b0922b0d321a742888e8686c30a7c1dc8361046a4eb497086991e1d424641c855321224abc853863926da051c14e877105ee0fb499ac2cb08814cc69a28d93029e315428885f90bfa1a7450a932b853a44ac84e92df85962fe20ebd2c7107223541e781d725be33749748773255e48ac33993012613180c5ac530190721ad44fc8c2922a54ba614f907d0ed6154471387c905ee4d842fc4cdd81ee33720ebc55321224abc853863919a24db471581d7023e17dc53292e38af613ca96fd2df26894b1e971881511aa4b1c9748f64a5eb424497a829f274e41f43b582190aa24a143e452f5a68a35748c884791b254ba677d80f707763bbc34c93ad20fd4b8e97188151eca2352973cacd06e94b8e1e78815115a38145ab860311a94b7e078814f0bfa315428841d5898212ec0bc81d49acb3594430524b9da220fa90dc33711752ae614f924b24361eb400a814d07e62ae483d52db81ae03b406052d387ee360a925c7af053a486a640c9f1002a492c64052c7a6862e0a94dcb9700e92fe63c991ed17f142462a98d8527524bcc94d90e093cb42444f2499d8e4a267220cc4190ee14b060a383f4815f0cac1be80af1f554af62408876a5730cac48252b3890232024f8c9f1029e2f7a640c14d1b3e024c3508c8109db154c27649f18f860a744f885530ee11a7e34f818b0aa21f045da863b211e47b41f5876ca55f423c8f652a388fe1f0c86a529f855e3dcc86980c0a517218c42f84430f2a2f427d5c82d065611441be8faa9f3f20b47cf922098cf154463387e892974e243c48a4b1e1e39cc4a541d783ae05e44a54d4b96962ca41be832b081a2ddc57f8d4b13f94a1e049814d0c6a18ec2b78e730ce20fcc0bf81bb0aa60a7c046511ba5a62c9a762c831106a2e0a6e5c7dd0eee16e26a7c83506663b12673c88f19ce446c6e590551a9d339e4478ce710ed49fe143828305ce093290fc483243d49f61db91e4a4db0f2c70240af815e405a933c75113cd496e3ba8b7c99c7227c3a785cf19c5496640a9318a48b205491dd0c5167148ce8a38fd188ea3f42918c3cd1ef148be6658e84a45b11d490fc8871a9d482e2f5834c93ab004c00b801513a947fe40a8b38a3d70b0c4004ca38b96328a8e5c779040a300a4e9c72113a53a2e2068e8a86530f5419446bb913a1aea130c01904c1464634e9266a217120c8854c8b8bb24642131c42504c50b4e3dd82d31a82322c43986a52395474e3dd888910e61a2c34a88750356472e566871718b20bbc3b8912b0ae2450a887c833221d0e9641683a48377053c0dd40af806e02ba706c3171c1946d641891b483271c840c946bb90321aea029c85700a528267038a089e5720d479540ad8e3602b2187c0a1061d44f62349366a23f068492d5059802e4162885c7c722793b3e3b2911e937322944dc4bdd9142442a336c6a30cd91b6614f8bdc844f1b641134925802e3b3a360c6c11249088e3908222a3270eb48c95191905e464287bd0c721ed323634d8c8ca2e310848b8491b865a246a878c32b21e122a61d688a88f23226c3c849f18f8627c2753c6971d4d034e18e80d2a3730cb4963519da4fa429a8bdc831245d45e634891eaa20f173c8834c7b848a31ea884c3d526fd239e24988e6875f1a1c1d7453f913614fa813c68b204d2e4619f8b90a1cf1a4490550c390ae4912438c87123953ff60cc8ffca01f0b2c80750a5865a193c4188fdd1b293e0e1e490a49efb027c05084a6844f1e6c11386fc9eeb1e6c16f86fc9ebf183456e40dd902a0372795c44b1b563cac9374d5d8bf64f5c2fc4c1195ce2c5475e8b4a9817201473085d0878f0f1c41549e7879e20aa473c563070e2b422f6c94d1242096a2c3d2f30b0d05c60bd81ac81bb05440b880dd16ea1b442fc84f50bda228c5c4881710562b9401783b50796033c5938afd2556214e3908c0a8bdb0ebc2fc84f50bf62dd459c81510bda14bc6ae45ed96922e0c5bd91f9258227da297c89f0b9e17b4415423f902e2c4a06ec17102a203742fd83af047e228c5c4881710560dec1da83cb1bd63dd431a423f82e203742fc85fb047e14ba1d7c5fb075e17e2297cb33218a0ebe4448668847f05c46ae81710bf6038c06e86a902a2186411f8b7116861dd485489ff13f224fc6b08c2912ae0ebc4448b77262e14bc77d8adf15762a0c52289e68a5f2ddc98b8b7115762a0c418915310a63f54635929e875f2d0c4738817005e2c8487d90f0847f05c42fc84ff0a0617ec07180dd02a214bc4448c111df60ebc07e80ff26f6416495e8817047e0ba4177901f050a4b8429292910d8e4f7c31a4c11982205ac3ba8b29169642a440b833313fe3d7c58a4c1196fa29245438abf168a2c8c97f802f06660df47c1452f82e217ec06e81511056))) (q (q (ReplayFast.packedGroup 6 0x43549d882191d3d15369bd92f91b2611a40dd44b5902a075c2a684b50c5b1a6434e90030baa2ee400a84692709175634e86991b2611a400944b58baa12d400e8c67271d12d625a87870bf23b64020454d902a075c3e488150c5912d62a6922a87b3205c1ec869d0d3219cc0eb8815079600ac4d387551c0a3de446a905908d20c5c14e90d507da507c1fa879521360fdc25a854b1c5609fc7fc934903ee37ac3b985fd09ea2a34327884513fe27046a58d8116ed352e6c08c6916f92a365ba8b8316f63ce46e449a787b2075c40a800f0f931a7434c867311aa41646a5846921aa2a349b043d98f92075c40a83cb00561d548668f790bf60f646f5800d08d611a482c47c983ae20541e5922b134e18b60eb862d25d20a7c83e8a110ed6154423487c89b932c4c593832b16262c9c5728d79870235a26a5c8d520b211a414e8d93268a154c5e18771151b1dcc3ca8a8d16ee2dd497b8d80951b352c3278d8116fa1b445464d4b96f62d5c368905c934f22841918751212d18b687081d724564abc9d493450bab364c0a7846b08d23154831454d8ce2051c31d85fb0aa600f2015c1d708ce0ed464980ff06e200ac34c93210503426c86a402b83ae119c01583b506e2507c039854b1e1e15f483e90088057075c1da8c9301fe119c6e283711c923a1c6be8ac900561534284863b0c66051c40a86710af229920ebc281102a00bc40b89a703ae48dc03f8d79252e39dc5958b170da24bb20ebc28101ba19cc40b8815134e1754017869d0d32075c1e790fb0c3218b46a58b748c5b175473b862d1292282c6f6930d1eb22d2c59490af0632372410d90a28c5b39dc625895924424ca43b9863d2632505c4d0910904f218b414491770ed5352e5c192ad16722d2459390c31bda1b441fc837d1a9e28345058a130bba24fc4ac88cf1e7a36f404c926f19de0f6a4d3c8170502037434e8699134e252c66fcf912825252e07b83bb1295269e40a8817005e0a0406e869d0d3219cc1dc8cdf04720dc42218cdf134e4a548f78f9f2255337e246932093df0c6411c8284934f03dc4a5d2e71ddd1e0e5988b41163e377457a45d5a52a47bc86185d51bda282c625864f26510a060eb8281102a00bc40b909d12961a6434e89a70d3a1a6433990030f05269e6a58b828f070f543e592c70f0620b47c4864f19be407c58c8aef13de0cac101837f0da21c84945814b14151e0e5a490ab0f05252e40a8817134e252c0eb509d902a205c0eb89a72672436c4a54a9996ea2c4c5a48afd15322c9a801c55326da1ebc801501f905a364c0098443053a218c969909c9b6343842fd942107a11e0e5ba8a5116262d2457e8ac7164e489c195822509d2405c4a489bf127a331479d87150f05269e14081d7102a00bc40b933b07aa269c6d886730d321a7480f8d4b9a96472280fc3d5134e407c7c4533b83ae205c40a8db121b64ce623c9384a08b20143fd82eb06493e264168b41163e2bd48228b0a934f2d5c273922685030a045b781d7134e3e24949428183ae269c40b8815005e3a2c7c485d5129619cc34c869d1eca0a0465c93852712110c7cf494b929643342fd928714293e2640a8817079e013499c894b219a4a1c7c45339809a1a6434e8f89270a0c6456690a29d170ee47248e8b1d0e4cde866930181fe2852140c82d1d5a0a0466149a7934e42be9848b6e934f205c85789a703ad4bb6195840d08a20df461f8c4b127a25d4905883e934f1d4440a802f1b6219cc34c869d258e269c1e789530ba94b1e5a18b7525ee337a4d3c9a7203e2d0458f821508a24e247cfc7731f3d407e327901f19bf20b480989f91852330c4318e9908864e124d3cb49164e2d5c86586d10e3e139c9c2829d06324e245668a4b04fe337c0fb83f7134d36c64a58db0a15f075c1dc8e87102a205c7248db09d1717ec724c3b91d0e436a6d8cc67250e418a140ca0b1896181c568828115c9254e301860715b108ce2fc85fb1c4e08ca2eaca4114fe2adc5a08b6d163e2b74585845106563a2a293c5330a6215cc2ea41d792a6149c0eb8e4912a6149c0eb8817260201fc6bc8aed1b622c5a724c8151eb5254e29381d701ba19cc4a9881721f64b847248c1125da283449f8d611ab24cac963837b215e3812963d0fb258e27dc27a85fd01c641ac98ac3670b064c52608cb3b1eb230445b7532b96622d0456e8b0b07f2294a98bc5e706994bb69768eb3259a219a970ce83215f2054456495383ae2054857881503ae0374339852711aa454c5058c4b0c06254a733ce6716e942be59d8b7716fa42bc5c152c7a58e2d0a80fc603167922a63018b1a8a4f075c40a88ad262e4b8440b8527203e440a293c0f7077622a42fe852710554b8698b8cb103ae205c45492e0a62f205445681d701ba1a7434c83b92322416411c837501ee01441b882ef05d20bdc895877104fa0b243188bf8915322a407b83bb04c205da980c07f16554b8603f8b31165a184456a52c7a62e2b7c5868ebd166546461dc8e04a1b71a6434e801523213a1e23c90da9bcf0df41c28ae89a570df469544d98bf217ec26c82339bd618ea0ebc81703ae4b1c41c88d507aa08cc7438de7268a4b8493d932b0ce61a6434e9301002a1dcc99b532b9d0e17ec866932b01ea285499892af0c663b3c31a5331a74e4e3497ac2c704314b8697a92af25c2) (ReplayFast.packedGroup 6 0x1d0c7388815102e1ea467684cf243a051c7a4868d1f3d3e465a48451164d3d267338f9122dd32be2978cae9ce316942d4870c8527205414944d796fa1cc45ac4293801a06ec14984d70e0a32e60a681ab1b3d1c16318801489af003440b8293037639c438c874b1e9218c465c814d203e02342a98cd1255e1da426b870514c932e6009801719713d260068e710e961c6440b829303763d24318d0730f7e0a743b8863125be38c27a4c68d26d6004c65cccb91e9231648e490cb1f2a007c3ca882d124a3f9a738c293001a39c41088e671b26467a738ce71001a205c0dd814d1f3f06ac80f8f9f0aa63344739ce7307dd407e0d481ab253d3f8e8d982109ce3003414981bb0d1a08447338e711f231efc14e8771195e154c0204e718d1a4dac0098f9e9a970bac173870e8a5f0bb4178870e852720540069009001a06ec2d485a10d12025c04a8e5d15024abc2bd9279174e2ee20ddc00d037614bc1494a858232013a511cae11357182c5a948299712228c299926d009d18b64e086ed068a2412297c5510f7a3f8a149c1bb001a0a4c3d49393099f0a5c3c4876a852706ec00684cf05261d2440a852f2726208c8ae819d002a4d6416490728a5f075c2974293899e0a7c0dd8815001a20749c9881700de00bc14984431cce11ec235814d0c6a0fcc31e83f7146e0b1c3ca81f5046e18b2149c1d705260b249ac44cf801a288c3a4874b0e3206ec40a8ed92726205c2e9806f1a96133c06f8a851ce21efc8e088291355133e5f884cf0026403c8394e71950a1e543df8f492392432c65c80171f2a20b44928fe7003d2a1654285531501352e40a8d4b033a208c3664a23837620540068ed91446352c633c1a718f9288e733939d1f3e154c00b87bf150118b6316896716fa2d2c57f87751fd918b65bd8c2f15fa2d24955832b06fa288a119c0711ce106ee31681bb102a00343a182330f5240243878e67046e11ac7c8462d837608cc40a800d0e86319c0068e6708d618b2804c5510f7a30020ddc1bb102a00347f2ce5d0aa24abc31941bb846606ec7f2846b08d200527f2c00d1fca1d2c0dd88151f23003440b8f91002a4d6484890729fcb08cc40a800d1cce11ac7c8c817250d06ee40a82330376053c1f5937b214e4abc5e141bb902a08cc31d86350ade154c9578671225605fc0dd937a8c5b05343164e6784222b345fe870e8c5b003440b86350c7639cc2b785530ce23e7c0bf8e31037508ce7338815273a00343a182330f661c34285862c846700343a18f910f5208ca7c8c815001a1d0c7c84f9f807e01043894f91a73a0a4c3d48a4b150a051c6194e67801a372440a939d001a399c9578633214e1d845e8937a9d17208c25d4ba78a162e9a733d39d03ae41cc00b801526f5372628785f89abb2d644d2c60b15cd18b65e8809085274e740eb9073002e005402082928a5f2f443df80148527476c97d42338e1e09040f9935d22dd0846389909b0e1903763de8c8280571c3c2d38712801b00341d7802a801b00ac006868701b9003601586870bf217ec0068211114608cc8668a1508d23e42119c6870bf600349158e270cb64a448c1829307da119c234823320c607442cc86cc842300ac34385fb1cce08443a7852e842300ac3438e67219a17ec0068a150422205c40a862d1fde3b649c992a1150201bc99a89a48c5b1a1c316400d829a069c0064211902e20546ae8e8b01fe4eb49a982111b920fb2733c02b0d0e17e4713863b029a48ac94882930cbe17ec733802b0d0e17e4713863b029a48ac9488f9f17fa29827cfc8150d0e205c3164f919db2507a468cf39142a23427c4c89f24cd3dfe3ca89669e730ee474349a59d9e38c2316ced9001a4e740a391730c5a4cd44d293a726893b66039865b1e1d399e9018a4b0ed939263ad8ae4934f3fbc4d3848e95332dd45c18b7b16922c9c5898a9915fa47e46f3832b129a1c9c11284270dfa201c6b24ddd86563b0a6e4c211258226926a5c68d03ad337e4168863199638da61acb570c162b924d5c9ab0c1627524b3c82d12cd2a4619282b905860fb2546c2c9042d269e174880291a30ee461a8acd06e5211649d8a9c90530f340e8811e8f9320b46664431865610c23adcadf02d62b82316c553214e4a4480792a68bab4b445a1454d9652446c59044ed86560df492541d783aa05349ce8d9f01190756049809509d900ae015869b01ba3f9440a881703ae075444392a510ed1486236887683af1a6c29041d5812a4a1a015c1d70056037434c869d102e15340ea9231001e337a0eac817005e2054339882920b2075491a8755062e17545bb8e6719964baa2ead23511aa17546eb8b3b16fa2e0c59484030c9e2a444ff89c1127e31a421881f71f062b9a2ead23511aa430c9898a0d1416356462585d516f63d944fb804d09ea149a2eac64f218a2a4496e41d5929611bc1b983710bee08e4173804f0a4e208c0ea454d902e00ac0eb854d001e3dfa2a6c815005623547a586031cee2d443ad8b5289b32c3458a88d1162512d6038806f0f250f6617a87708057205401581d7096a0f64918862d0bf6433426c8deb0a9a003400c846b02010f6625a881507b2075c3e486990d3a175440b905908d20a7486a941f213601cc2a582190ede49342bd942117711f262fc85fb0a0613fc2a6829f242e205c82c84692662)) (q (ReplayFast.packedGroup 6 0x312c62d90a90c7a1dcc31a92c5017e27b201dc96b00763bd24eac08f0d16223444888830026054420c84950aa627545a187231e8a28543e18e0f159a0ba494c8aef00772e641bd8b8b1b9e0a1413f80f1041600ea4eac08f11061064071838913aa281c4188333088a34b437f8948940f023c44688911106004c1c48b99166527561c48b9916e9106663e808e83172cd45bd88310315007e047868b17564ee4047888d1122220c009868b1756508c047868b1756007c19993ce803f0e2420c808f0d16386c22187bb003e023c3458bab279d1066047868b1756220c954401f997e457c4a4871919a63ac2009c08f0d1627c420c8c812566005c0098cf1003e1c8c7c741bf830e05640df484b8b5a34ca3dccad508622c0a37fc08f0d164a5a350c47d10ed1a7e57783a315ad1a6e1848221037e1292189d28f18f1062e0478b35168a2c8c19983890316252469680e318f9062e59a92ff18962564047868b166a2d143508b2281231ee4637408f81221a6c00687bb10e6222c70d8ed103160a4c04783131c3a17ea189cc590aa239746b789d483170244006869b140d024634d83130d3e062c04885f883171f040c540918122212c0479397090a383c3d586fe9097023c048939716d60c4c5bf864f0d3e2cdc34d8b250dfe339c5a38c5b140a437c4678cb515c51bfe37f84f501222dac1898b7f0c9e1a7c59b88310d3641643ca8b7916e62e1c6a246ff81222dac28390788627024434f8b6b0626154464684cb8a0641e2189c69f01222dac047869b272e0c4c62c84851c1e1e5407f8c2709ea2dcc6d08b471b4a2cdc5c386d121be2b8c40c905b06e62c4410d837b07f2033c1968c090dfd0c4e9cb8b37164a212c61380f5034e2b8c1898819168e132c588484b964a2cdc6848b47088a4e5c86f8a168e171c2c82d469f8122023c34d8bb481231a6c76e80911c9e212c0c5cc55176e28740a28fc88123212c76e87c10aa231540c5869f1802051c0a783eb0122292c5e1484b9dba1a6c2a8884b191a140c9af4edd8d36023c76e45f1846e17c23c1c78316cd41e63018b549b3304ec0ef83e0918f21f46cc88768f371e6c4634f9583e6091a62cce1b0f76121462c4d9b90322c0a5dacd9b176a418a6cdc84b272e12046cd8f94976b1f042a88bb50c76423c0a3929a9f932e5c338484b8f8221cc2a88bb527ea212c14b876c8833386c3dd848110e631642a890091f921062814cf8303de09327f3d02922753e56240887c918f08ac4634db181e63f9a6a9cd5322de2de26a9c7330e5e2bea69ccbfb16f21cd45a94bfb8e5e1cc45aa487b89ce2d52047c69b011e003414991390f8e0bbc5fd8d5322561dc495785710f2617ec31a806f1a71023e34d808f08ea41e2047c08f0d364624241887b168e023c5b58b7f0c9e1a6c8c4847f166e316c50288cf13f2255c4ff8d6107fa20c417b8f9510e6110c0498b2506660f7465a812715c618d48ce924d1a0a054467d8afb0c062d540268db10a6a1fd4a0b518990ee21f43dc88b0942f2b8c75e922890f71a6c3e18a17231221ec7078873249a4a863028b67163e2d0494fc71d22bd1a8619986a0a52f312c4ac86a0a49b485c3f7912aa3131a6c3e1808f1f291a861fe9188811f1a6c4f887c310e6023c0498097108e4b12047c08f0f8621f443982ef249a44aa047c0930d42023a943c4ff0bf12e361c48b8ca4f31f0c50b524da2ae212c9de522b8e962e9a8f2c37b23ca3ae20bcc4bb0982460c82082cb02f210fa913c64f264d488638e873516a125de4bb84fc80d31d3403452178126025c7338e1aa407420441051ef876e01344f751db953e3c7c54d517786324d8a8b7c73715f1447657e877515f144367cc8afc9a8b1dd43688d451075438664d8b749b1f363c64c4a1d812a154450e4f959f2a21f2865cb9117162c42860d2ef221a2b42711c3c91c4542ae5bd8b0f08062cd284eca6d15f5425e23a87c310f142461bf8b24a0c74acc9cb505da14e18cc31a854b0282292c95f50599c1e21cc23b88b0a03f4c141f04fbf9f7e3bac88e4fe7875a0dca7f2c4bd261613027f1cb131f3f3c1457e42cd8e5e2dea132c31d097209941664f9590e611d44584dc7838a371a7a7c7350e6e2bc27a4c1b90941344e58d8d13160d3b463d88bfa9a270cac2068d129d1708f41604d93881a13b26c1c40d03f60cac1be8ed09a273b440fd4cb9938231a2657c73321152b065608487159a4302629c00d1ce23f925d3c7bf1e9d27563de8e5e924b08f41dc90bd1be51a862a98a1c8c631efc3b84293801a06ec14986a10902386a149c1bb0d3606ec0068925052618c44ea800d037624945d387bb18b12e9e0dd800d0f8a02445d38d5321c1275600681bb124a053c629492588fe44e2318c3af037508566b08d2a837706ec34e800d037608543a18e710c621c1668980148c63003410a8743037639c4108850d1cce3f8c6578bb8842b06ec34e821487d320b46c1885e842b20540dd800d0c620854149d0090029085600681bb0526205434387050c621d2438c83e9042a31648e490cb002e004c4ea87950c9e2494416801f0b6e37e21f4c8150c621d2c9ad85a10b5239747e482470ee231445fc8467076a0fa474547059ce2399c108850d1b261c145dc42938376003414987431ce23d246898cb900293d2600681bb0526) (ReplayFast.packedGroup 6 0x35162e7852c9a5b01bc14b9156912f225c42f4a179eca2db2078c1810cdd010602683c301ea03c450b80409a13193c5c1470581ea03c4382803c9a0717dc0d4821099ff141c3a48bc58bf239c410881a90bf908761c8830904061144661832b1ace283463f821d138224fc4828409081607a41a786d3178933c61fb8a1e99cf45647544ca5994a3da407a91be83a71b14366817b03a52796451926c8b1b26844f24007905e001c0588c8b18e2163429e4cd39a7e23247884cbf9dda382265bcb830cee2d8a65acc2919c932363d487fc99030fcc1f681a31fdd319e7ac9109259931762738b5698b317348224c53963a114459f4c278c8e2d22608d1091d6130266a58d0290830ff44204bb786562eda5f7d151170647e442f4a1b8472286a5e5cf7321a60fba5e1ccc308a208545064bb787f23d0c69344d79bde4b3443043af875e18245c040678eee019a1d7c51313822edc40a84d7075e2e0a5dbc60b15ce180c5b78bc3176e2d2c5bb874317110ebe3058ae70c062dbc28990ff16fa347c3ba8b771e220ebc57f4bc3978610341894bc38a2624fc4e089a51f122bfc1c8820319fe35c46024bb793821b4438f8c0504062bfc7c489a495933aec6bd4ac184061ccc3ba8eec93b31d245bb820318d113e649f83930862294c0678b29065a0d4c59d860716de13e41018afe89f33ce487393370bf50ab627b84f91741094660187d713b20ab412891ba943b43cc5b1863f16d928564a98b4f0c162b724f6cefb06ea0dcc349868f1599249649e897509ca0d4c19888b3081623621ecc40d196d0bf63a589248577127c25082fd179509967b083d8842f0a14141831d042d03b602683c9143a0c8c9028f831592071407682c905760b1c7a0826481db01340468323079248147c18237042d034e1e4804d20520a12046c08d079201340908e2301ae071407689ed01a617fc27f937a93db03b40468cd881db2064046804d19ea03b475587530e9a1d5435189ec8a3f05ac5af40ed811a388c0e2804d0792048406b80d327aa02342fe40d38416478c00a408d9032147c07a80f1011a03b43aa80471582054c07b83c9009a2edc50a831705e609f4069820b00ea00f427585492749285650a84910a06106c1f98297053e01d401e84eb1cd92ede23a90cf14292b061e480db152b072c72c451f81ea03c41e4804d0a3e2b0427f852d24020f2454a8e590396275254ac3c901b6043c54a4ac1807a082c8f18a150a0614b42cd90cc8a3f03d4078808d01da1d543a983c9009a147c0e8810f03962b0450a89d509d600f410591e2976b034c03a4ac1a19e27b228fc0ed0a3e1d5404680f50ea60f240268e5901b62a5427592f90416478c50a90b524ae2b0430288d495831a3c56040478026011a560c5c90a5a341436349ed9cf62352076c0f501da27b4560850314292b064f683171f06082c07884ff0bee4dea076c08d0792013406d810f142e4be407684ff0a61285e00e820b19c2005428190c881db4be4275904100ea0c7450b408d879201343a68a1d011a285428285330b3a3222046c74d0792013489b80ed034e07140468e590a02036c29985310ae62a568208dbf00e9287611d83170509285e4f8828509720dbc12649f1812e024c18b8285159a12e24f6c3c9009a39642998531039615cc4ead04123fa01d2436c59d0b521b3237fc32505ca0ba41f6468b8bb22d9220cc0f1233e1c5a1d7d22b21ce47ea1c3c18b1056186400681bb16762054017892517063b145948403070e228c44f8b4b1eb22df41be8fbf175e1dd448d89ff13f2281482380c901a224fc4ab88cf153a33bc13c4387831620ac00681bb16762054017892516520e1c0078b8308062dbc3278d9513fe24fc2188ae7075e106407a922b142910666529308875f205462943879706100c5b7864f1b2a27fc49f843115ce28144678ec5169622b42768d271fae030c0d78cd7023e03d48e4418b87720f2c1c383c5079e062a1c3c3c5162a0ee459483cf15ce033c1e58b4b16ca20545c19151081a191c2764313902a2e0a0c5cb1516520cac5a58ae703762cec1fc8a5312762ef487880e318fa30420a8cded19964ca2047c40d08a2404c7478a05127e3584467834b2086405a01dc40d09260cfc6119329165e004e04783af011e1a2c00987c1204e21b40c5887280270c4c01d8013011e220c5bf89ed166e20c44488b47164a11141998151272e106437f80e301ea252469681e3870e2b8a0a8c013011e220c4f68b37164a0ccc4488b47088a2dfc4468b790d16024c3e1887d13aa25244b580a715f6078c0a8841901c634b41bd838715822b8c0268bee83c7004c047888313da2cdc4488b4716fe22345bc8333088a1f0c4ea896b014e2bec345887d059e0ff44188a8b149a485c89587190e9a21ec3b99047107a049c4ff89f90c6a27044cc89570c7a1bbc37383db03c620343698f8b0bea24b405888c093db004c4f890628027023c345801318ba27b2503c789152a1ff24f6c0130627023c3458c790626319c72b49d590621bfa009c013011e1a2c3e0886d1106062e4468e5e8027004c01dc08f0d1649e420c80ff1cad007e09d8f968027023c4418891111a004c00f818b011e2234448888300261a2c0a88419092a154c4ea8b2716322c5c59083fd0e463d1450a87c31c1e110c56682e90076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac238847b1d3644e49718d4916ed44e623d92e316753526368847b08861dcc3ca87e10fce068c0d584711d3639dc9718b4b1a92205c5c090a90e3a27fc4e08d5918061bf4410924703ee086c89c4d4996960ff43688b15065a18ec5b285d90c8e3522971c47b1cee06740d587950ee6110c666863d247a41b48794e9b97062dd459c90c30da22e0c971881716260cb431d8b630bb23a6a971c6d116922e0c5bf88610e3a28344e08d5918061bf404d882103ee086c57e913986f609fa21cc19d03561e543b9844307ee403c91e906d22a24b8c238847b0872205c974883d17062dfc5b68cb722714ba64fc8c2910c20ffa971c3f708864ba497591510886287497152eb884a10bc24452e9a2a22e0c5b18b6d16ea2c9c33b88690da2282c2ec897506660cac59c842516254b9e4fc8c2910c22e045bb871d24ed4b8e4b38b1516ee2ca45b286d10656416296fc76b0b461dba735c7bd1cd54b6e3b587710ae215526eecddd19854b4e43988751bb64b460d58014a15b103485652cd8762324a7fbc4791fed4b1e23581d69eeb025404b848c930f18fc5b246458da2138c27480291ab217644198c950f2e27dc48293f910be079c505897318e2188405a858b130d0d060f3871b0da21914324825111ba3f7c48b86eb23760d0c1a042518e36472c3bc82508683079c8dd832b06823dd41164aa1901220342ec8b5b16be2d8c5508b4ca583180c5a652bf96a62d5c0b58b50a56f27044cc8905180a0d142fa52b387e60fb40d1848ea55b120423f8014a4f30fbc9d8817500e9429e8c183ee9af30cac6bc4bf1a14e2fc45dc4d57913e205c006915110c6217c94584430f2a0dcc86a80ef01e600545dc854f150201c41198d5697df2fbc5ba52179c562f2a8efc29f07e53be63208f711c412e764528b9c8daf1b5c77c447788ee11d400a44ab895646c2821d37d16fd09061208e9f0e1d340e28683598bf21a3c138c5fd1a0617e2118c7751dad040613d82710bfa17e40d486870d1e08c400a81010f7e3eea13dc7d1256d08c613383590e9a09c42fe80fd0bf206a413d8231003238a497891c10ed538a600a824726b538568e0876920e6151400a435984e22f1213dc745042108c613885fd0bf2099c13d804f046215ec70a4231803606a427888190a5a166c8e08230842339c4108427b803209c42fe85f90352470438687170e9a08ec2008e2884e71eec821904a84e3141c133d1df15c6182c5aa41558ae2450c90b41158cee48ba01fc3bd02aa035c01f8267177208dc10581f50ec61c3c287829b01ea07142fd8123035609ec08a42678a1a00fe0aa80d7011a4b8c13387bd0e2e08dc701803e84cf0ef4133870d0e2e08ec13892791e820052133c155011a4b8c3b0876301ae0d6426d8bb9046e07d20aac3bd06b609cc0e2815504ce4aa63de91458f7e00520aac273038a07441de8819096a27542b8915b0a1e3b241de801525661efc18b823b245618c414e84bb114e004c0aa919f08320302139c3bd103212d44ea85770ae20d6c8ad91ed011a4b8c8a28273024945161de835b1d92130c25c92a9102e4ab495987bd0ee2451423688a704ce169436342678e1a099c38b52b3a52e18c400a52ad83464b6a954c3bd09723b245dc84db0a164a5c3b88bfd254b069c08f5297a28a0bbc947c46b0029045625c811504f949e611d826d1b8e005213ac2750985499603a866b063a0f7a926cae7071e2ca2914c72f16bd485e3b0870ca403068c25c41c383861ea45b78b810c1e4802902c7a90f0e1ffc2b5876883872e040e1919d165222945a587a922be1cd4900cf6916b1070e3a392010632070c8f1ccd70029070e3d4874703861c3a3fbc7870b9a1fea0e1d20106320c7c3a382370f52070c3b487fb0ad6478a0e1ca4b0fee070c20086cca4031d1c3d48b810ffa38ec40185c71fae005490087890f521dc48f1d1e319d948063a387a91006171c3fe8a4b0b9e3f5c00a8b590f1238ec8ce8b290e1e070c39a82372402457c5a5520181260a848fed18308d612fa8f1d141228546fe0e88e22a33b08f43a38c1c9dfb03dc2fe8efd0bf546263238b60a30f1ed43d98014a2df10043005159913a290c25e515798aa154434c863302ea1ef472e8a610fd228ac8f64e938a0a3a4a89dc747048d44e650e83e924a944de5bf83e9170144263998af2a1f31ccc57e50f185720c9a869c3ad1ddd418e10d8d64a0b7223434888789b4b01346d250598bb243ba020c4ff0081410e7b087709ab725744fc41d9809a3bec07b8d5b033e0762814c1ab21bd409e35286a300293f2601a8037154a29aa171c85f05c6218a7dfc7430e961342632c3c918c93e6e49388b7026e3e5a7c7c5b70c8237e2631cc6300293d961e08f59914620aa7a2c9ff143d3d0e591871b16413cd65a98ae11d062be277aca5308622c62776c48500293b7659f8a6d15e53b4604b848e9d77139c56c4ea994662df273dd0f90df92b160268ac49cdb30a44ae8a329cbf222c727cfd121b2387679a80149c1f1dd47104e09871a0894558459199561e842c887029c0330f403f4def872a3a3a6dfc92f036e0b526c2c54b0f1619843c88d84855337c4154828c9b4b173c3a985329af70c8c3a98e00912708944308d65141a203c4494d71865a461a1ecc45106fa0cac1ec4d6f8e9e3e6a00ac01524c9) (q (ReplayFast.packedGroup 6 0x190468e8ca913fe27e4408832f0662270449f8f2f1fe625744a883530efe132433b936716f91326312862102b613245e050ab805e2be459a90ab16fa004c5af89e310622d140dd8b710bb235c2855cb3520c713440174ff5906637727abc2031ca92116195820311e221126fbc32b04063d5a5f2c40d065636320ddccff03760b4c67f81bb111243a20ddc81709162c8c58790631bee2be41bf881516fa4c745f28443037532a6654834a83772dec5918af906fe32c48a683cd06562d4c0dd8b5f0c8e180c5b488a303a2333c25e80c307ee492a6fbc74b120e2e245b44be5902a45345bd848b16462c3c1958b5316fa30fc5f284152156312c28a899716fa2afc5438a490376139c5af86470bb23b5c2fa89750efe3fd25f2cc4b0a2a24f45be8abf150e29241a58e37107e0d340fe85671bee05a45f2506389162c8c587832b16fa2afc5438a49168a458c1be881516f64534747840d187e24fc6258e371bee4bb272ace8f081a3952389c7490a0e3224389879520c5122e1dd8efb173645ac6e2848aa2d72e6c2878efb0356252a87ed1c308e21c4c108836f235d122e8cf85f709152b260d58e66920f43f419f8b7d0d520f3c8ab8b5f106619dc31f85d91cea1d549708e05009a2b2481d8b2316e20cac36889751a9e241c5058b35126e4a2c519916b24fd455e006906522ae48ac00a536d8d5207629b3c47d1ddd27663aa8b7d09b2276457f53639f021bba2b1c56315a62c041c98b18a6c32c142288b14a0cb03d4832503ba07632227b5c50d0e19092e179824a99a71bc430192be91271bc45828ae9162a3dac22888928e7f1cfc2738cd2a6b71a44439408f86560e440474c7f8656114463f4ac187222ebc2068ac113fd334e3ba8cd2a6a72b543058b2ca69b0c8415e898ea69702540e4869322b94d162ea8b48a6870bdc00a4e499c922b9a993cc73264d4cfe80c8b409f1f20bc7c748e78f821f0c00a404595b62d745a68b09163a0114579456391ce158c582533b846e305a913cb491cee489c5a05339865a241a99bc4591d614cc63058acea61b4c345a853218cca290a6f0cde100294c662228eb0a61b182c56f530b8bb22bca29fc07300de19ac29f5305896207146689260a5ff2b4c3058b1a98170c846055071969a402e3058ada9ddb402c83880911dd94bee59f844b165d4be65768739165903060608bb8a0e341c474d90528f731ee458b527990ea06ac43951c195ae466e3058b3c81f32cec1968b14807b03e401e452b89e214aa861c2f505ce1ff281dc74904e3141c5d585a904e133ae4458cea9d9b4574038817b1d993a460e888a5098533de0488cf69c2b0c6c23a84c081df03bc574839b159e3ae475b837b1c2a2bb403f84731ddd3856574839b159e3ae475b837b20750dde4178c4b12e620fc31283f7024e0fc2140c57d201e49e2077cae91d720dec75b839b218622944488aff09a22bb48cd8acf03a24bdc20e9183083e39fc8ca837101de0ddc0a99291260e0dc4140801486ef0fd40f982ed04920ddc00a91c10a1615142e08e150b5615ec74852f789724b8c15c83eca5c7465c1b850c3959e074457490c32336130425e82c3232e0dc48cdc47308ce2bfc2688aeca1872b3c0e8919b223203dc8615119a232295a861cacf03a2481c97180150b8e466c31e8ae915fa4bdc25e844308e6119c57f8aed218636544fc8c2910c619cc90752f795fa2b3c0e8920725c600542e3919b0c7a0fdc80792f7088611cc2548aff1efe48fa97bc181159e074497b84c0a5c72b3c8cd81d108e203cc97184bd0982060497bc2c325f1466e0e8920725ee0054079919aa5f3465421f519b83a239348cd52f783a2171c367511988664462971c1d108e2456433285cd1a1e1b2a903c31b240d33de67b8ea725c54bae0e886cea5d327d459252e7913a2152971c695002948f686c90d71bab375400a5051a0a218928a0d0510c4144e619287fe81b303645dc4e9b8d2a3a6a870c4bd09860ba41934ed187b61e54144876c9d371a5c00a4e09835200526a4c1c316ed33463d687af00292f3e8a08cd0924b419c1a7802d06a60cc42058fde8acb0e4410187210da226fc49e8cc50dd6419c1a7856509c6202c4088924928f06740cd837891973dc441d47e38e361e64a0d87d48fc3025476844e186fe251a21cc8b709c22f221e0ca4b0f0a1dcc3ca87af0ec61eb43d487e10fc61f9c3f287610f5600540d1819d087235245e78b8316ea0f0474d8b13164e2dd40ce844308d6130c861837b128e2bf446583cb16fd232e2218b75164e2c4c1bd894715fa0f245728e09273e0394465871d151e2b1c0ab812c9c132dd438e8949129a26fc213916d21c2185426e84f5199b14ac5ab4947865633144a38ba487831b445938b8307e6122459c88ef15fa1c846a1842709860f044a68e0916fd2f3e3d587a90f0a292c3b087af0f5a005421c8d49033a068c3f387e30ec61e543b98443199a2ddc59486d122720dec91e848916760ccc97188ef15fe1c845e752e3967612245948b7708862c546a38aff079639dc9738088a47b1e143d787630f521eac3d680150346292c3b0843907e544e62618e9a999b1e143b087af0f5a005441687950ee6110c89c8ccc9d630ccc7d38eb0a27306740d5863d247a41b450e4e9b87e612226a4c4430ee61e543f087e70346) (ReplayFast.packedGroup 6 0x1ee493589e5260647fa663c00d00762cec59785d91666331c8a390c4a35f205c581514796562ccc3688a31154e29bc40a8b39102e3eac58150c5962e0eec6cdcb1711ae3b8201dc00d165e176459986d11b3621ac32390c515aa431c40a8919005e2cc4770832b120a27fc707803b166a48c459550c5a18e3bb63038b309b372cb430190c71661331e59785d90da20f3459d8eb5198e2cb438f881516724314007881724d630144de860311e22cc446b90fa998f48c49224be9a6e22eb25f2c1d1076613023bcc77912332ce4444801318e51de640a8b370ef22cac40c8b03072a331c41047798ef2227448c8b3b1d6a19749838855148610cc2a5893325e6451a48cc89d12311de63bc8be917ca2cec75a860d20662b525f4cb17102a2cdc6cd8785235d121e77687ab0f0a2fa48959279090d331e38c872f0e3a1cd459a8b33165a22643c28cc6a35f2e5459a4d9b8706366a8d6c59505ae23923bcc815166d0806398877904023d1a200c9fb1df608e42004cbb8646223c2398ca1235e32ec0cd91aca35f11cc1d884ba9abf0c8c2e787531abd46963cf845310c121de7708b1701223a6c43b8873090a1edc8a3519f962e205459c8647165e003417e863d1dc2227c3a1919f077620aa8cfc743113e013c9a98d6f0b9e3e3428286c51812067c8a350b5902a2ce473b802f166a43145608b3305fa2bb2770d263166e2cc458b919f216a42e43518efb1dc142d685a91a506e620942fd86a522c9469607b8ee0a33f498c59b8b31162e3b848b5c3bb091603dc777800d0bfa3bec2d281ab0d4d225e33985f7112d458e1db81d8a29b0cc4064834e9d1701341db874d174e3a2a62fc809101a20440a54be591062f9486b8e9b10ed24667538c5f246522e659c88191606205445c8b36845f2464117443997b21ba437381fd08713c367868278827b04f4060469b870a1a6a15dc39d0575094602f825082a339dc0a84177891605da1b0c85706c131fe1be8c7e8fc71b443f14d85802636122c6c0130b19065e0098196976f0df45db4e7b8da239ea608c35d182116ee2dd932a84e71eec13950e9872642b21c3c013070d21064188840971747945c550ab8e36472a7fec7a9178d1e6e38d879a9773004c906414f8f761da20a1c143177104f609e8bb8829305245dc40fd81fa2ee206ac0d51771035e06b8bb881bf053c5dc401b8036037a0a9c01b02a5006600c81529fb312145664fb195b6287c5724f918c8e2bca613cc27167d3d5e0d786c69e6b2e64410872b15f13b168a88b8323f237144304bef996e2fba754cb0909a22cba712c85f264649d26fac26115c137a60e78df49b8b3e445c14d57a6c22c02684c5d9167d334e8138c63a57a00525f2d0d7090a318a5e7c7271a650b5626182d50979296e6848b6e93db2e9c06e49e3805e2c424a8cdc51afa2ee2499d291179d0bfe7ea82ff1c4905160a28bb891133b1473b8b388d2f37a42c8ce310029037606e8014817f119c81689f5084244f425d84bd1ca243c415c8075192635f405f8bb91ffa1e2ca0789a082f715f425e84bb02f60b1403a427394c209ca16ac2e92349098640a826105aa2d4c3018b691712205c58790c70b21098634b90c705aa43a20bbc0f7077632c4130881702ed1a5e0dd800d0d2e222477e890781ee0f344f648d781ee27b2444c6970e32205c5918b0f065622242218b7d03760b545b888d719a62da246bc3cd09da2dec0dd800d16be17645b888a303a212f41fb8a5b143d22265918b7d09da2dec0dd800d16be176416a8b5316e2205c587832b0da22414478897513fe26f461f8a1f068e301234bc02f0b232d145be81bb001a2d7c5bd86470bb22dc455f8a871492404c4ff8d61015e2c8c1dd859108863bba2c8ca49157e2dec5438b4516fa06ec0068b5f0bb22dc4323901313fe35840578b2313f230a47d884ed96f620bc8a6801316bd0b560dd895105aa06ec5b8810309da2c8c34b802e861f1c84112891d1292272c505825b032a088c2c8830e8d2f0cac19f8513157e292440a8b7b0da220bc2ec864712ea2414877891d1416268c4ff877f0f02287c6a892dd07ee237446b80490d2e2be479a89e511163aa45b44697844a0dfc3908fd889db0b5434b84ed005d1a5e1e6888b08e60dc443b88751cfe16a484d44ed837613b419f82d5079a205407b8c9313da48d2276c2d51d06279444584c9920e2da216ac1bb16e22d144f1883909920f3c74182d5164600bc006840d0da22d7c417936d0bb2287c5b489ff13f222244828c2916fa0cb48628fa91aad0b56017869703762dc436889e317ca2d7c41784c9049e2d145438a49081a0cac1be8d1d09da32a44ff8a05018608140fe8905119e3fe478481af12660b525f2c1bb00191a5e0dd89510c8e278a264c9e30d2e004c5af864715f2278c5a284c916461a5c0098b5f105e00bc534c38517c91a5e264935513c62df457c8b23168a2afc5438a49005e1a561c2832b1ead13268558af913c620e45a281bb16e22afc5438a4907761c8440b8b0f081a0e4410184c90d2a2df48a69407001a458c5af469594d211f4444887710ea1a5c34a909aa2c7176450f864713fe32a449f855f1fe60cc47f0cfe106a5132640b8b0f13c60eec8558af9168a06ec5b88b69099225460068b5e8993080c1c8840d0e422afc5438a49105e))) (q (ReplayFast.packedGroup 6 0x44c8638815005e205c41583bb04c209c40068a5d22a2379c91a934483f30fb464092b305e61c3a08cc3ed08f611e400a40f181e204642be81f9009e421a0fcc0f1023215f44158113218e0eec40a802f23da01bc0fc866e823320ac3678a850a6a15ec84340f19056086407886cd150a421a078c2191056421c027907502321b3c8c7827101e107e6149803b09a22c02078c8150226431c130868f03f20034078866f055e05d42c842199056044c86382190a6a013c83a918f0232098436786cd0c7a199432d867322a209c40fc8a5d07aa48941b08893081a4d1210cc071105615e42b692090d8a345408c81c71d56045e979801482271d3c44f85cf022e044c039857b2089044e08b91cb0e9e227c41581131f1a04648428d6e8227045c3a7889f1056472c68284d51ade044c2fe41178e9e227c2e7811718121ea48de41178e9e227c2e7882b23963f1c08c86cf25ba441c36685a50226045c1dd83c7102a431c00691430cde01bc0ba821909fe1a4c0608015134e367c1329310a5bb01cc2be9044a397173c44f874f009e35bc29a84d5239613c295ec29322a14a7619588f0a5130ebc58a5131a2d64ae45944d0f898612f487082e900e601bc33790e70d91320e93a9131190620942428d0f10f949e606b80c0a4eb21d489388729dd71c3428785fb10fa069c7334841814e3bac42052738ce61ada464c8c91a7d47e68fc8b74970b2e14410526b96862a0c55d8a4516424d4434a4dcd81ee3bbc83f829f275a33648e38dcc8863100c21852638e9648ac66b90db002a1ea482e4ea18f521daa6a4c4e30dd52fce40e8ea10e3a352234bc697029a2fca92cc473076607445f284bd05864b8a8a2cd9f17a240240a69144a48b21cc43a847f204d318e74d8c6295d3086c8254893961a2ba442b8b0f0e4e224a91dc6071be948d60b58f1995822bda6f3cb8316962df45608afe96032c045be4dc399ba1002580cb8316962ca46e18afe95330cac41684511e322eb2449cb05161a2c046f3889294bb371454c41f980763d6c0fc84d125122972919c3f708060fb401d522d85ee4a72906c775215147fe4398c6f1d3547961bf802ea3bb072400a51d38c8e316a876d0ed15a20e2c5804f0d9e1a3652670c4ff0a06013402081210246035c0e3820b19c2005284cc69321310b8638082e10df5425684a883e9513221c5448cd39bbe334a8e5c0710b9a15e468a492b809a47bc49581c51df63aac00a51c5914a0c8c7b6c5cf1ed938769168ddf1c3946be1958c57086132d665a89f8a33f22346ed91479d3621ca388c747047a1c42624c3b7189143162fe85f901ea0842382c50d0a1e1c1285ad1870ffd312607b8c48a15b11bc23880149eb347148694f55914a410425e84bb039e0c8403a4eed9d3621e2770cee103420062770d31b0342054a655c31f1ed91c1e65587a10e0d3b3685e837094d300ec59b8a69279d07ae32e81ea98431e846104e8f911e1eac43a88730ed2168423b4e358f5237be60e8a071ec1366e3a3832321061ffc4528fae960711446f74a6994d21c6401d8b3710420dec22d8b02966b1a0422a8862965707444528c6494d309c45998a6900762cdc38e845b104129a601d8b3714d20dec581cd9b0c1a2b52534c271166600ec6f18b3694630ecc46b48b9881a287a22dc03b166e0e2422d8b2a84e309c464448778a0e0d6222dc35d00762cdc1c1838f276e2c0c0468ad4842b173c4528c09230e320a01dc03b19fe21dc3bc8b2d1172116c59a821509ce1cc4518487790ee3b8245cc87711722cec01d91d31dc122e64038877162e116c59a803b11722cc417e8aed14d21d2440a881716722c0c5608b2b1c4b0ed47ac4a69807621dc58b82fd15da116c59a8215165a2054017873f167122e643b86a91dc121de43b803b0e922cb43a58aed08b62cd410a8603102e2cc458188b9218e1cfc59d4a31a11647fa43bc03b19fe4d4c01791ff08b62cd441c891910ee2cac5d78c4b16560df448c832b06ba00ec67f8f551662474c59d8c67187d21de01d8b89166233fc7aa445ba35e28c401d874308b62b548628b2b102a246459c821514d22bb47c48b3120763d5222dca311656205459c803b0e8608547768817113e2c0c4158e25162e21dc1dc8b3b24d633fc22d90129c4b28c459588171606033c40a8919167208546c94a3180761d0c450882b079a2b543058cff1659116e4ff8a31154e29bc59692f908b5331e3a18c1c9777086c60e4215842a1aa492c4215902e00ec10a87490e862cd43a58b310c7a2eec45188151672191c59786871b921b1476685d30ad649ca5ddcaed16061de45958ac123fd08565818b310c7a00ec5188aa714de431c40a8d0316762ce43238b2f18fa038c5dd8b2b198e2c5c633837d042a3a3a663c03b01fa03fc12191dc97771a1c451931f0d911ee62838e3480771ee458b8cc715aa00ec599860b165a389440b8bba9c4b0ed440a8f7924752eee6638ad51606033c3038b310c162cb43dc8b17001a00ec59d8eb516662cbc5188aa714de2cac85a8aed24d61c842b289cb13ba282c1118c1b215a2cd47128797061234f434087dd0eee2eea856cb0316560e4c40a919f167242b464f9328a16b464444f90b48f73331c56a800d00762cec75a8b33165e1764368835d1dda182c5968817160643ec478893b1af2) (q (ReplayFast.packedGroup 6 0x100c41f81690112159c01288bb12b20cb428a84e511862384481892d1f2e191c0f6443198964b520f6cc4b10623544201883f0112256419685eb019225d409d818f04f245ec21881ec976f312c4188403107e02244ac832d190a3a8216dc8bb12b224f46258831080620e41968013176e022441f85671cfa3a9c60c8c0d069a38f415a88c311c2240c4968c2705b602c478e8edd02753c7604084491e173e2c13c4edd8c363a8216dc83108060cb41ee91b905b63e2a753c831080620fc41c8395184d3a8637089749cfb312c4188403037620fc00991889c2b1a4444890971cf9240644887bb12012ede5db8e151cfb224486c8ea7002938565db88911fa137be70a8e9a82f312ec909817897432a2c5268ba093d722344f54c858c363c240ef91b8976f312c41880131072100c50e883e837732140dd8c4b08062edc50f8b649a131d440c5882a976f32146258839218e2eda642c1bb20e929667388ac894330cfc8768aeb07022b3a218c081027506ee50c81bb18964b5452c88a11896286496a843114b320e49978d9488630cb4201893d0862003462592d514b20f54044877314eb1ea46f7876a943306ec4518431001a24f46258403065a286496a882b14b31d0c3a58df50d5e2be250cc37b07960f3452c41bb8862003450c8857127a312c2018839065a0cfc1ea922725aa2d143a1889f10560dec1a68a75019e2bbc0dd8ad68863286462588390862309c6ca4431989610c46424a5988060cb41a68a751e1510c652c8fa1127a312c2188b890e864b545af443188060cb456d84310d5e2c7417e8af2990b20e45dbca1d1b292966625840314b2287c5ae4a59943220c4201832d02d61b444ba8d090bb22d7c52c800f2615296649e89bf04061c8478e8350943325646258e7d08961dcc13c82891432124c49e8c4b08060cb47938a53143e2964750800c94b324f4625840310723b745ad8f891f612866625901312b2112c8bd815f1cfa159c13c832d190a22ec49e88310806286401280b111c2236449688fd23a617ac09d808103da25d250cc34d07262ebc6fa492992523e5a4f5cea719a224067e891469177312c6ca893d0c9e191c55b8ab311762b0c00689010186033c54b893d18960cfc0dd8a9b14ea29b41bd837f15562a8c66793691c4906ee3a58f89171206ec3ba89ea9203003404f8403065a0d341a88901152e080c54d874b05fa2e245518bb715552406006839708622a6c17e8aa29177191c559864f156e24f4201832d0c1a2a5c45d85eb069a40cc1c18aa291770cb420186471896022449e883112ea22ec06486e106a122ee418832d12ea312c044807900ee01544ac88bb120224a409d81ed237122ee418832d12ea296450c86d309ca22ea873c31b114a074474884c1201e4732864c07300de19ba800c9fb20023bba857c60923262d62846c21306b54216009907507fe004c5bb907517021c7402392910c1a18245738b59206649dc026820f0786338493f801d219141d600980f1208b00343a583869fc30bf40064f8d87a231f27b2d07300293d6e5948eab871a2bfa6f3c14d17c137663a380469adf0f440604d5d88d24bcc2a5941e9a2b1b54665c33911e132be07b8379048a327e84c801494ab1a3431a4265803a0992163c2c702fa01d2148c7af0ed60a4490e445384461e8c229908c91931dfc46493ea919734fc46589f912ba18943ba8d3f13f230a44ff899910be218c171879d031e2e7c4c28a550ab7156c271853c94ab32bc2fa80b117b1261e8a8829311110c4e6658ed6820b0dac08285f4827b156409e40f195fe205c58a8d1501e2327c1898b6f001a261c5b28b770e42080c5658a55152620e44498d47169632e45be9231252932e665c8e0e9a8f080c1c8840d1a3a2fa465489ff0f020cc4197893f1fc23fca68accff193d32e665c89fe9a1f01fc01d4c9f81e242ba640c3af13fd14a601d88890806492a078c52916fa227c0788c810e860d6466b8d031aba1c143d48c1d0fee31f42fd855523ee439a640c817162a0034345881522a22ddc0788aff21fe357410186d11f3226f45428b018776235a542d29d165114a618987750a5200ec0788b59102e00bc94489ff0111297640b8b148a5303c42948b590eea0a4c5b28647107627fc40b928893b303d46234591839247f2294c839112503c667f8b7701e22254451889f0b2200ba078c0f1005d068e0d1801881e333fc5bb80f10e9e14a440a859195fe2d2c1c88b7d1706379c3ba840d101627f2294c33f01e21d3c5be8cff102a2e0c4ec85290eea2f5c1da8a01001a45445b2864710860fdc2018d0f0076073c6498ee123a914a65948b7d19fe2ddc57f8b8323161642078ccff16ee03c47b28b891c4a14a458a4893a57a39da10ac7490226173c9188829009e085428085351a0a4b2a294cae7009e2ca457f86f10a520f5440a85911ade13d46ec459197060cfc93d452986261bc441c852902263d6a294c03b16522bfc6a3918b0ee62df467190e717b90f1e5c483cd03a2130425e9213058601d40c0817d0d9e333c2948cb086c3228c03f42658ed61dbc2d18554843320548a840f181e216b408990c7043209c440a802f001a39248a880cf1bce4d141328b7b14a22a3c5638afd23f22dd487c83090fba15944ee4265881a48d457c8b5f0406287c64f90e88433) (ReplayFast.packedGroup 6 0x3c48e48cd1201216a42ce8b7d07fe057c2338b29205e2bfc842930682bf0014140939907d903c6235935c816f1d842a8928f17a100160028a1120fa357423585512391001606e816901e24a4406f800511e61a5a03ec8391cee454406e807d02be02dc83e800502d24a420afc8391cee037403e915102be05e40018b8114962df40ef8e1908ce11a459491c9260e40240c541dfa3062ee476c4179800620e473b8e171072454473b80dd00fa292c0af817902524e4c9b58197853a11a41f641298aa62df40018b8100e64fcc9d8812908d221c459491c90c661ef40c5d085205e2bfa0bcc0df07e60afc5fc407da2a2197c03e4169883a065a0afc68d258d03c62a989a1254e4a4206ec00307fd02de2a5918300ea35746f38e6f032d01f60a3841f0d2d014e029864d0c962382029c83f107610443bf88e0803f0c7403a400380a603c400189e5169620545c1802f081a007c8228b65143e27fc27c8ae7009a28044f089c116fa1d540c5877500fa2ddc38d8d0118d213740fb8ac520460a1a03ec00300a603c44f28b4b102a2e0c017840d208a2d9450f89ff09f22b9c3aa8647130e48ac17e80dd1652071c6c980c31ff1014e40a8053003e2df2029cb591706261c3ba89a501e2014c3a58b5900062e2440b8b4b162a32045d6405396b2000c5bb800d0da21a2c00f8b7d00a620540178b83130e347c30589bd15ce235c542405396b203c41e789a4803f000c078889f1a11001683e858c800720540018b7d000a2ddc07892950da241143458b6516de2e0c4c38e0f13fe44c4017400581e22dbc3a5903b2611000e5b7929314ba03c43a883870d16205452d8987001e2d2c5c18d1d13fe0ebc5ac9131207607fa000c1bb05b600045c08003127a323c57f400385b606ec0008b81067e000c03e930f1cc1000e02982db000205a401388bb12b2312c4188403065a0f545b78c23011220fc15a856711861b844818975003e000c00281df203d01f616d843100022df4191805303762e040b488bb12b220c4196833f114a02dc1bd839b24d22b9c60690ad0886200c13c917b1bb2077c1538b65026e01f205bc2db0002100c418816903ee06ec2188b7d127a0cb41a6815f0162030c452832300a622ec10281fd00fa02dc57381d107922cac401827f254a2b3205bc32d03760b6c0b4800108622df449e8403069a07dc5c080b70c2a2d6205bc3230ea63e0c05b415f927a100c196834d05b610c40008b7d12b220c41ee8443165602de0678ae680fb2a4c01389bf0e3237643a9874716ca2d645bb86d10dae3cfc5e0405385b610c40008b7d03762e044ac893d189620c4201832d067e20fc7e2815f1c7a2dbc1ee839b261e49a42218c0d15cd000662588311aa2312c00080891062100c41f856702d20ad401388bb12b20cb446186e1120625d400f845d089629cc6138003000a366200fcc4b1062100c41f816912b209e48bd81df0c36000a000c00102f205a44ac8c4b1062100c41f801f00a609e40ef8c4b011220c4201883f0ace05a415a8027117623740dd8a8b065a1b845db800312e9014e0b48027189602244188403107e159c15a88bb02f2000400f88c312aa06ec0818493127a0cb422c80530dc20e9c1a685eb12e9007e0dd843116f2256449e8831080620e4196833f07aa055c32a815f1c7a2dac1ee837b114a07442218fe4800305e42498959127a312c4188403065a20fc1a480010caa057c71e83dd06f6110c7778c188003312c0448831080620fc2b38169056a009c45d8959065a230c4708903125a24a437089750002309c001800503be0f6c1f0845d0275000e0b48c4b01120ad44188403107e159c45d802711c224b4461890312b20cb47cb80b7027602040c78f0a800320c41ea800100fa000c53f8c23003d24a60b48027189602244188403107e159c15a88bb1186240c46c834902f22564196833f114a074464286e11cc225d40778c65088609e48bd81df016e186c09d807d1e290d26201817902d210c449e832d067e2a1c6138b5f1f262da4730834920664b920bcc431037605e445f8b7882f324a46258831080605e441f864f1ebd24a662581bb02f23c9c5b541798376100c1968e6302f22b8c49e86ae82f306ec7318ae3125227bc41c833f07aa2bec0bc8b250702346a0bcc8a5076205e268dce6303762b8c49e8403065a346a731c92913de20e41ea8c851cc2229419f837b25de05e40774e6190620cb40b48c4b080620fc04486e112ea24f49054c85927a323a494c93d1252323c0dd860d14be2b3c6138dd915b5309e0b48c4b01120ad44188403107e159c01388bb190924a638c8169004e06ec45d8959137e20c4201832d15162b8c6138b611cc22bec3a9874716aa2dcc10281fd0dae1b444ba8f3f1e123b4c4944e61927a4222613cdd9269d27be45285c713de309c0dd809502d2312c044877319a2080c400832315f5309e0b48027037622ec62588310806022441f8567056a309c3068a5f15b632163268bb711b9309e3b98e5d008d27be2e388a5189602243b987ad0ff5200e0e888031d2105e619190ad098205e40e491c5002a01444f748038b8e39844018e63201e41b260cc33f073203bc1c18b1f16322cac9774c0d864622945f241ed81fa03020b4c93d065a100c1a88c4b106220fc2f5832d127a100c1a88c4b1062)))) (q (q (ReplayFast.packedGroup 6 0x77e0108ac3013a2a6c3a582710387180c557418b8042077a078c7b124e902860108ac31596027454d874b0f7602846448aae814300845618acb218e180c55b402183860afc3978abf0e3a2aec39a8aaf013a2a6c2e78021155622946bd918703920f02010c021158e0afc39a8aaf0e5e2afc2e7871906922a8c07880a10862062c565888d07c21fec553877319cd062e0108ac7057e1c7455d8735155e062c10d8349154603c41ff8451105a25b44b48d6118520dac66180e30ce631da010c2bf0e6a2abc3978abf0b9e1c6444c802108630afc3978abf0e3a1ea455d442f860a1daa15fc0f11041062e15f818a87ff0d2455180f10142027c22884a4857f027454d82bf182e2aea1f5c0e318ed0f0634986cc857f0afc555871d07810f86446919f1bb61edc63142bf81e20afc5cc8abe857f027454d82bf075f0c8c1d743c18692457c55143af8792428a1d3c14300e90e1e1e4891486930afc1c38349155603c404e8a9b01ee40cc55990991df619cc348868f15960054419927d08863b9ca0e43878692027454d8ab70c26183c54b9163155d0d2602b805900ee01e403d805501e20d246f18efe869303c404e8a9b23a22e5455f4083876202fc2108082862b1694856430b875608f48db874d21790b6e10386ea857f183454b42a7905a027c05186770c8235fc41f40f181e2070a10fc63d0afa368c4b340f186f6027454d80f115560e841c48395152e2a8c6e18a9e81e3062c04e8a9b01e22a8c1c1838f153e023454b40f1813a2a6c3068a97009a3bda04ec21f158602741d18a97073e2aac1c68aa3073203c454f409d843e2b0c03b807900ae01ec02a8059013a32b477f421f843e097640a8ac6843f087c0174259881a3df210fc21f157e01dc03c805700f6015402c809d1dfe1c9c05080a304061dd46348f010fbd087e03b807900ae01ec02a8059013a3bfc127821f155600bc40b800d04061c8455985d90c8e09645579231152e0e5c8ed891d127a3de46bc83b51545096603b807900ae01ec02a8059013a3bfc36887210406093c28984e70c1630146588a97138a180c1e688cd156e17d40618cce843f00bc03b807900ae01ec02a8059013a3bfc127833f072210347be896d123e1c848ed41ff9f823df2078c605156e18248c98aae813b027407888171586070c3048877155d070e3028ab6813b070c56380a1014607fc55f87750e661f7c0e18ac7153e07fc55f82030e661dd407880a1013a277c48f8f2f1e3e0974555837b06fe086c551802b215a0dc20ffc25903fe2a7c0e18ac701e2093c60e852f043607cc123821f057e2aac20682a6857f070c56380f1183a086c10f891d11762a9c23391d51e0a2b0c14983b51142324c15ace511dc10a9e490896f07223df212cc1ff153e0af40788c1d1ec203c40e18ac707ee307410d821f123a312c7828ac30526287c55941ff8f522a7c0e18ac701e207fc12c8bbb043d09661fb80a1013e247449088bb12de2a9c5278a370886107c5558391093907fe07887a9153e070c56381ff0436087c48e88bb154e0fcc5ff876b1496051c0aa421f8406028404e825904ba0e441cc83970e722aac5618a9724622aba0ffc0f11839070e0e181df902a2b0a0e1c1c30732206454f41c3838629f455f41c381e2093c40a8ac30e6e03e444d8f07155503e63d487850ed61da43fe87fb140e0b942cb856b064a0054521807510aa05d45f08e3481e303c456180f9153e070c0808f031ea60e3455141c381e22b0c0c5c609155d03e60788f05158503c638c80a1013a028c01787430e9220541018abf155e2b1c3ba84e71e2227144e389bf1302248c4ee851d04ba1f6427a8cd480fb41dc185400581f201f40788003170200140e1818b104249dc1bd904f215a35f20e1c00317023cdc03e80f113420f440018b810c0a31f45b7418b97e61cbc5be400581f201f407889a1000a000c5c081c30316083c2c3854b00ea05145dc8634831703c403e81c3209e03e41de89a100060ffc0c591c925e6152c820835b062a036403a41c381f201f4078820b00060ffc0ef93070385077e0ef842d1265077e499831d24a1070e9628e9f239103e607c800307fe2e0457f8b7d0e7a3bcc58a8b95205e0e8c59490af15cd062e96b8a5481e303e407841799dca087c64c859309f905a60e486c319a248fa094c3bf1d2103e60018b8117721814304860d16de2d649f38ae681e3000c5c08b7d07fe03c45ca407d80062e0403e80b707fe03c65dc86090c1a2d645738efb0f722ca48428eaa80fb1dcc0028b3b00fa000c5c0812901e22c5407c80891e0a27fc4fc8aff1382070c5bb86d122da179447840f18252292c0018b8117e603c43b0855102d247245dc905c82d310bc0018b81063618144108b6f06f6229473440f1800603c20afcbb90c6504a600183ff02521a1c31a4129800620e41ff81290f26152c9924129800a04a40018b8116fa0ffc81c82c5085a456c92f81c9240104a60018b8116fa1cbc1ff8b150bd2208205bc00317022e544108bf316f900160028003016e0a7423483f505023b3c078d32507fd02de0028003016e03c4140941f17e2152c31c83ff26d6037a078c0b700062e0423591c90aa203c43b883eb177218ea078c55108d6001400183c110e20ffc31d93930252037a05bc00500062e0414f80b71802) (q (ReplayFast.packedGroup 6 0x7ae3048a7682370dec07b80a319b6046c0e3869302461b3429285fe823703dc05180150236434c5c581dfa3d20b9c5f2411ba15a2b3453989fb0235062e3068a5e8147028c54581dd03be062c44e8891151e05ac54941df8316028c5458a87114a07720c5ca730316299c0518a8b1bc60dec1d0839f0712297c5318a6b1b8607763028a7e8317028c545818b10420dec1ca839b070629cc52f8a6b1dde3bec18a8b9a8317062c051c1dd1526077c0518a8683bf00bc0ee8a930da22054450889f151e29cc53f882d0c0e4bb452f916b14d5077601b8039002621fc863888714f62a3c53f8a870e36363c70741c3946e0a7c21e419f902e299a0c5c71d151505c62138c9882370e5453340a382d6028a050c0a1150e298c66287750147205454740a18da21c643a7875114ee298c1018c04813f0cd490d408398e620dc5b1407b853e0a5c0a4813f0a9201d203cc785102a226c40c8b1100f22dcc04186d100f621547478b81013e36142b786650af23c8c8a587690ede2dac2ec87950f5a334433b80a1053e396c1f793a50291028659b832d225a0284958409f91361e1440a8819162201e4041807b10aa027c3b4876f19a2028c51d8de7269a12542fd40a391361e1440a8819162201e4041807b013e1da466887950ede2dcc7478b8110aa1b44791914b01460c8429f934d02d230ea051c5d914ae01d45b581750cee0284592832b225a110c22c83ef166d028673f92b4813f01e440a8b730f0a226c40c8b11010601ec7478b8110aa18f43688537013e3c8c8a585d90142295c03a8b6b02ea19dc31089a3126e241499c832b25d22cda050c89b0f0a205440c8b1100f2020c03d8855064214fc0b485cf247e12fc66881ab1875027e44d8785102a20645888079010601ec42a8a3b0cc61fa4148862b0642005467c85fa80f3226c3c280790f521da404f88550ade028472e8a3b0cba174460a40a18f0a1ea43b4889b013e21542b7881500f2366c3b58b5522861c5c30581f305da2b8c1238e7f272e153c2cb93c7182a46547b0409f80f21ea43c287691b3632c440a876b16aa226c40c8421148610cc21a85450ad6200418d84af0962182c150801515c635ac07a811a810720545aa889b0f0a027c42a8083008e198451d865d1815020e40a878511362d5404f8e8f10aa20645888f2322961764050832b065a2c9459b91d52712119c0ba8e1901063b8472340a196aa2dcc38f84e70da223c44de82670c061bac5b5820303d61994333926515f5027e40a84e716e61b4440c8b110842290c59b80a1065a3c8c2ec88370146027c19188f115f626f44bf40a3902a290c2e684d2813f008440a8421166e290c0508f23106e17643c2881916220cb42ab83f716e61c7c27386d1149a2a2c04f926117021e5415188f11026272c4de893918421bec37e86eb09ee07741028ed31f3628fc1ee407b94861e1440a85cb00f62bec3a98e9680f31ea403c407b902a027c03d8b80813f1e14747407b840601ec40a8a4301423c8c2ec8421166e0cb41fb883511e224ec1a5809f212102863308790813f290c2e5881508422cdc19683f70f0a1abc1a88ae301864c14763409d8ea6420a03cc89b00f101ee44d88151a321b445b980798e8a1e1484180f880b301641e5881500aa261c17e802f000648ac3a5903b00f229e45c488a100ee43148ab850d0a1e287400a80f5038a17ec091811f0ce62b24061807b1542027c1fb82af007602742018f4a813f2f8c2fa83e918b901ee01080c3030a28743ca879f0f3a1c3c11b826b01aa371c51b83f7057a01d42ab8aa100f620fc4ff89f9133225742fa8ba90c062d3453b8621118a138c4c4853c80f73d2c5b6407980b21d2c81d800f00f2143c915807b0029027658f8b6d08b21dd43e4407b942a072434988a322b901e63a58bc480ef132401740598e962f1402c922b0e961434287903b002a014403b80790d26311c2ac819b046e457441282c080f31d2c81d8a1480ef48ac00a82fd102a01543a587a9183a08dc2ac8c4700ee0a4c34e926325ae12245cb81710ce101de40a8559188e1ea440b8563143a285c2fd8817005e205489381a50182030c90b8dd70a51016602a922b0e960f3c03b870f046e01647b591b320ca03d42fd81a5033e030409180d504d62f1c902914280b301648d940778f521ef400a8059902a03d44158c4711590156915874b00a9015e4f98a8d0ed501563dd90271dd5012e81391fa80470084011890b009500860108ac304ba027454d8021158601541e28a9f07722a8c19583cf152e0dec0c58aab081a09644b6893f14a5015602a8ab70386008456180a1001a2acc02a8ab70c7e07fc0c58aab013e028c40a802f158e10344178d1d054e280c56589b7110e49cc87b405583fe0084561807700f2015c03d805500b2028477f90c7112a227c0ef8aca83ff0084561807700f2015c03d805500b2028477f809d153638145578603156e431c565882b0ea220540efcabf02d62b1a0c5c0211586027454d83cb03162b2c863888b156e38140e1418b83162b1c04e8a9b00422b0c0ef800f157d077e03b807900ae01ec02a8059014205ac77f40a180422b0c04e8a9b0e96077c55b8817153e0bf455180a103162b1c41681ff10ee2a5c3058aae83ff0084561809d15363e245c48abf15561dd4206837d03fd) (ReplayFast.packedGroup 6 0x22ca294c03300422e7a292c033004223a2290c0210066239228ec0330042231227cc0330042237a042c03300420212264c0211185127601088e080c30084030449580422372245c0211791121e01088d8888b00845d1443195ee05ac57c442d879a04821ffcf892462044a1e2c02100662c1c5ab8a3915e22cf40478b1a86d72c3457b926b16e90cf6019833c864b20048e6832486532dcc368832916e50be63f982f886931eac8ff4329966e2d1c57d899f16490c9e97e8b36862b2e0459b8b73164a1b446a742eb8ee2168496d42e5906a4c4a160c74d13d90afe33986930d1e218c00a829d116902860e880a08107020c48c418b831602349018d9104e10af60e280f5023d0a9e23483f084272af4109425d81ae0f4408f41d385ca43c20c5c18b071a074c0eec605163d074e0c5838d04ba074c452881903ba2eac2a6425d83160e340e988a51646206459381dd165228b43398687163a07ae01080330c8e176441687751195074e0c5838d077e07440e98b230143028472641d383161f2c0f58673071a077459483bf10322c9c0e8808d03a60fdc820841b085a1724367863d0afa15bc1f487950f2e2c843b68f611ecd074e0e982d521c212f492081ab1d32166c34490c90d9d07ae0e8808d077e1b349f285c90b8641040e982d521c212f492090290029077640c81d1011a0efc009889103ba1a44894825d0d91077644881d11bde4f920e9c4c3058a43820c5c08d0c0a2bd40e8881915fa074c7268af905222bfc0f5808d0c0a2bd40e881d305222bfc726881903162be457e816b03b9062e0468af315d6181457a81d103a60a4457f881915fa19cc0c5808d0c0a2bd440c8afd03a2074c7268af905222bfc579930b1f2219cc349868f002a0a9c1df84b905ce0bac1728015054e20bc57582bd0ee636043cb8f6715ed0af61f6876d15da14dc8a08e84854f20bc22182f705de218c5058c4b12e620ec31087730a6e1db2148c8910d221b220e9c08d0c0a2bd440c81d1077e02840e98aff0026304c448825da192172482090e083a702341df860515ea028457c881915fa074c0f5c7b903b305ac57b41d3811a181457a881915fa20b41df80a10c7a074c4fc911d1075074e0468aeb0c0a2bd440c8afd077e028457c8af303b243240e881d3185209749db808d10322bf441683bf014207440f58861088612e419382eb05ca293a0f5c08d077e02840f58af884bb30a45758bb103d71e5c0eecbab15ed0766416863d07ee410420d900f143e15bc57689f90666116468b89571da1074e57e86730d0e1ae457990c921c2062e1fb841b143e48bc57640a18b9e483c87380398d1e1a4c00a403380662a2c0c58033151607ac01c8a83014200dc53140a1814200cc39b8a8a833f39fc055d187234d02860198a8b00722a0c050838d07460e641cf8a6b14be299c53980f71eb227ec04b850f048645bc051cf5326bd02860198821151500de3a68507218900d64488cf724b100ce01c8a8319fe29dc019860b14bd00ce01c8a83014233fc53b8037006600d4245881714d6299c19580ab14c60dfc05140ab8e96279a051c739040602aa050c039150633fc53b80a10c0629fa050d0c7113e22544518a93150e2a3c53987750146028453140a380722a0c01a82fd102e29ac6e98a66814320b4560819e807300e405186f10142003453d85d90da21c7c3908a7714c64644741926d1c0a0f1440a802f14d6158c7e48a8f06563e12050c6d10141046e43a88732256409a050c039014600dc01993f9139627444df89230236074c53180a11fb648441cb8a7314f2297a0e9c11b27f227446e889cb137e00e405181d31c0a29dc40a8a8f1056347c3a88a8683a70dec1dc8fc8823700bc01cca8b0146046c549803904d6074c52f8a8b02362a4c0518a7303b20e241cf8a6b14c645e453f916304b9076654581dd14e6074c52f8a8b0072046c54980a30d2245e41f08a6b14de111415341d39516184c53f8a8b02362a4c01c916715160a4453980a302362a4c01c81d90206004c53d8443057a29ac242847d090629bc813801517ee2a3c1948a7f0b8e074a15eca8b057a184c53f42bd9516028c08d8a9300720764148869107c229bc153c2a7090e2a3a153c035006e0dac6b0896d1292312c5398c5b07fa18f47d184a08523028c08d8a93007209ae3d5829083b3040c1c7839b07420e8c5358a6714e6298c67b8cba8073046c5498a870e4600e452f817114e620841c7861314d6415c53f417187422e6201cc11b152600e45318f3507320e7c1c68a6714e6362c5354039950e00e453b872302362a4c051882106f605c453580f722f217ec0ec82ab204d05c6410915f070629cc0468a6680732a1c08d8a930146183c53f917914d62e641bd8a870e46046c54980a3006e00e41c1838914ce29cc0b88a6f066609ac38187950523436423b887484d7046c54980a3006e00d44e88dd106da110c3078c7914fd05c620d8521227a409a08dc11b14d605c45438b9907060e241c6838f14ce29cc5318a5f011a07aa0b8c18b02e2077212ec60f14ed05c608d8a6b0e3a028c01b803502e225348828a6f10420dec1c18389071a299c5398a63083630e20b8c037007205c212cc68f1df507fe1db8cdc823707740c581eb01ee336c64f818b03d6046c41087190e461cac54391ef14c5))) (q (q (ReplayFast.packedGroup 6 0xf64579881d147a3c8c5b18173167e4bec40b8b0904060cb41c8870282e700bc0b98b5f011e2d6c10a889316b90856022803b103a05cc7918b6308060cb41ec8af309262d7c0478b5b0432000c2548b1d076a3de45a68f7b072e241c56d41738f96205c022800307b23aa20a5c79f05fd01160478b5b0432000c1ec8af3102a2d8c40b8b090296011459f851f15822d7c44f869517d21dcc0b9847b08f2334400a85c723d60c920b9c045167e023c5ad8219102a2d8c001881716120f645798ac116be1a545f48773113e147c0a58233042a242c0b98075052e3dcc51b82651dc21ebc7234173902a2d8c0018045167e0f64579808f16b6086440b8b0915822d7c44f869517d21dcc0a5851f042a242c0898b4d02e6367c7fb824906e20eec805421585862a44220819782e63fda022c14b07ee0f6457988171612080c40a8b63011e2d6c00188a3083a01145af91090eea32fc1bd839706fe2b6c58e917d08ce465c5f240458296107c8c1808f16b6228c24983f7102e2c2440a8b630432000c1ec8af30f96065c02284af042a1fdc5ea874316ba12a418d824922fa2c72254c20306560dfc1a589fd127a1e04187421591461fb441540458f0e173434a88a307b22bcc5848203247e242c4028cd10e9e07246cb84c1079a01120cbd1830f0e11ac23484a919a216420a5c817161220545b1808f16b6000c1ec8af311e61bfc58e851f032e1dcc0a5844309c208545ae414b800620545b1881716121bfc28f88f3011e2d6c44f81971496073c3fc83d9117a12fc17d87f3029630745ae4197800620545b1881716121bfc28f8915032e237a48ac003102a2d8c40b8b090dfe147c0478b5b11e6227c66887a908d607245ae84bf05f6052a46fc81711e6000c40a8b6316121bfc28f808f16b6227c2c882fb0296237c5ae414b902e2c241ec8af30dfe2c741bf832b011e2d6c479869504060864368822504b6052c48e4591a47e171c2e6859100291bfe0478b5b11e61a5444f83d915e6205c584881516c6086415a8b3f17d21dcc37f847b08f2334400a85c7099e0c9237fc89f1c320fb41f78297053a1bfc485824906f206846688c610029242e3a18c8c91e7205c584881516c6023c5ad821907b22bcc5af8ac1167e228c47982b5876a324c23382b523a923ce0478b5b07b22bcc40a8b630432205c5848b5f15822cfc001816b16ba1dd48848203163a0dfc65f88f30886386448590710e923fc491983ef0a0a140429781490029242e45181d121a123ce40a8b63102e2c241ec8af30406000c5af877522122c741bf832b02d62d7410c8713169a30fc4df8f4691d31dd41848fca91270f6410ac2150e862d345c4900a8d2b0f6457987390e422d3410a8b5c8a3f2cfc1ec8af3147a2c74629869488cb1e74294408f903a3c8c354851f16c6224c50e8003163a0f645798a3d005e0cac101837f011e32a459f841308ca1f2c46f8b5d0da21c840a5830e91bf228467f874314f241c2232cb63143a000c1ec8af3005e205c03f8b5f0e7e11945a68cff16b9147e354916b0c0e2b6a1ecc81511d2147c50e90c700062d8c51e816b16be1d4444f8f89102e2b6c58480cf001e20ac59f83b907b22c7228fc51f15b6237c74188f31699237e28f8adb11be2d744798037169923ce479860316b5237e4798b5b2582242c5af888700061b4446f915111422d8c479851f15b600bc59f916325da2c72485c8df16c623cc5ad851f15b61dd402c8b5d02d6180c0018b4d11162cfc01781fb13fe27046348d010176360c8b18b1c91e7205428f8adb1f122d7c863800316c605ac474c05916b9147e28f802e91cb4554430451f947a033c3058607169a2d6c86389e5102a000c59f8b6307b22c748c882fd113e147c5ae48e188be3f4a46fc81d1e4523766d38a591a8108b62928917045923661c58ba49197290c97348c59486488a3c7c78f10a9144604a80930a22007412648c383564492460c0fd20fd22ee1128ba5202e110c5f380028f6f025c3db9138916f1e546004733916e1ccc53848b795f21c845b841bf837e128245ac5f90a1e4572459d07b1c6122b65c088959bc62dda43fc32b257521ce06f863890e30c9c47847579d6e2bec3ab8b249063102c7a4409f8a7e121a029c521090d00ce019809e8043008402947e980422e823ecc0211d811e9e019802116051e46019802120691d2e01080331a8d10e6010803308711c9e010803323590c3e019830e88c700cc01084628d2b008401986948e0700840198e54811f00cc010808e84a300841284341806600841a040678042019a2b2c03300421592156c03300420ab236bc02100662492361c02100661e9a35cc03300423f7a1ecc03300420f6215dc03300420aea10ec021006608720dfc033004206fa34dc02123751a2e01080330d3519c60198fe68ccf00840198faa815f00cc01080ae8bdf00cc01085ee8ccb00cc79040bb804200cc05d412d804200cc096464d80422582325c021006626b21d2c03300420e92315c0210066275a2f5c0331ffd00c60108033006117a601091748bcb00cc010910e80db00cc010806c8a2f00cc28b44658066008423245cb80663d8a2d8c0331e2916860198bd88b27008401989d28b1b00cc7de456f806616c22b3c0331181002e019800a8ac700cc45b455780660084774453f8066) (ReplayFast.packedGroup 6 0xe444ff8baf10862d0420180f087232c2c4e0893f198a2bd48c890f71116458c8138f390b7503c6078803a832733fc02a417780aa1d3c4e4802f04e200345b386d102e617640bb8add03262c7c19591af11e2103449d8b411af222849368bcc8327205c02a874f04e200340b985d902ee2fb456e90f3005e1f2c4e48a410326000c1c888a1168210341c99013249627fc502832f0662266449f88cf0bea43a483384e3040601b428cc53f1b7d0e4602a874f04e200348798b67005e2724520919110562bd41da87210e962d020c9c887219e487c6ea41778e9e09c45b3802f24622d040bb8b1f077645ac443882a82ef103436889c91482199c4228b6f15ea221c933405580aa28541e681771142064c3f6800c83270e4402a817711422ea450a8b4f139205cc2ec8efd14f2003c0178b1f0e862bd48f2832b16ce458410181930da2146439643919cbe01520bbc05516d205dc0b983911cbe2dba0bbca15052600ec0099157207d03c6675888b076a1a848be8c930b52437202aca15102e2c2c02a8b690dc2221c078926702ee2a2401d878303762522370c0030dc245ac58f46e1902e2c2c5a089c914821144195837d25da1c0c3708a9880ab2d043e589c910722c2c5608baf15ea27fc4e0805500b2235202acb4f13922b0468f8af500aa2d9a1c8c81710ae191c3e58b4f10722c2c46a873f00b22bd2022c815008908869988af0808b1c1c0228f2d0441011611087070e9e2dd4368871307fe173c5728817005e033c022800f1c4a20a457e92ab164e13d442940458e261c1c110889f005e1d3c41583ff15ca173c1c8800d008a17645ba86d1130e2d2408983b9164e371419591af12ea0fe44a48b391a56038c66d8c47002a269c9c24713801a0e445b68cb7008a17645ba86d10e0e2e0c0178749001e2d243038ff50e262b923a4c02f067e00341c88b6d196e01142ec8b750da21c1c1108987170648dc3a489050c0e28345728863246237141dd8dcc8e9300bc1c88a1706561c4e8b58b268e0f088467f881716261c4c593832b07221c1c5b6898716ea00345f786d1008a28342ec89048e270e44383916b142d1c1e1108b7b0722261c5c184e1008a17643a4824f13ca205c5a48b130e260d7417e83b916ea235c84c8ae5019e0e4c383832d1672207c46847078e361b444ba88f11396282c49d8707192a469459a802d04591c4e1108749102e2c4c4f28b490722138402285d9130e2e0c5938dc506560df43dc871316e91ee63688ec31d891d261c8822109c201142ec8b7b130e2bf440b90f916261d24593832b0f722dd48fc87f38da231023dcccff04411d261108cff06ba08841c8881716264aac5bd90f915fa138402285d90d52144c4c38b8314a22dd48fc84d10da2088c4df84e5221a42ac0f484e3013e15945a488a3120e1d241cb8ae484471b444e589dd14161c1c111885f10c21a0423185211a7a0c244c68dca8e930e4402285d9170624f4151835316720fdc15a442d80b200321b0cf990be615920a4c14907dd0c9659a82e30a5108861108c3507762d5c46b8324847f08d48bf42218e92088402c8afc84431d2461a839117062c9c62e8b57130e29441278739196208fc195837f040610b41b08293008a1ee45a48dc50c062db43f98b7b061208741108c7f0d0219fc204840b187e14a44df81e909151fce44f8743183a086c101837f06560e445c19017129225344df89211e22096c3b982fb12151ee63a48c35079a1ee445087ed8e8620aa3dccb27186a2d5c1278cb1047e080c1bf832b0e921ee410d8325079a0cac66781d10186048c1a780e31c3d1ee65ab832511460f34101824f19620e444c38b83199e07440618123069e24ec614889711690d8611f824f0e9230d41c88b83164e00ec3dc8b49079a00ec19f83611f7e20aa3dcc20306fe2d5c39c8391170631741fc8a6d1fe624ec4b68bbd1d462ac45bd821b198d10b6101837f06560e445c1880d0bb2317c3758b631292271c149894500760d3c536858301862d24071842c8e932c9c62e8391130e2e0c5ba800d008a17643a48afd005e0894368837f266e00c23a4cb570c062db41c8800d008a17645ba86d1186a2e0c5938987079e3e245bd91f9005e0cac4828975141a272c76289f71146074427a934b0bf219cc3478869002a110c96742218f3e08846b246ff8aa200522cdc95f0b351a562f586ea8b371484a0a40618b7201844c945679df62e6c33984f51ede217a28fc5a506ea14260d58acc89c31ee40064391872221aa1ecc71b1396277464d89650fc6158c78b439180aa0e441ec87bb1906004c3dd870f0e1a141428092db095f0bb47ca44a988fa2f421ecc3910e9221aa078c8870e8603c21c8cb57218e0c963018b6c85ff205c02c807e813f0324068809e845f159c11742c3968a0e2459142659d963ad459d42198a12380a10ac3c9152906660cc81a1024507ee3028b5a82e73afc0228e5f008a431c41c8a1d02e62cfc10a8b5f0eea27fc0fd802e82e72cfc10a8b5f0eea05cc1ec8af31e5e00ba10ac3d915e6205c5848215167e0e44101881516c6011444390c716b61eac6648875043200ec6ed92d308fa166c58e91bd06562ab43a1893b16ba2ef445d421987223dda10ac045110e38720b9c3d922122d7c0228af3110e1c6439080f116b90116022803b0006)) (q (ReplayFast.packedGroup 6 0x520bbc3f71b19055e89e9239002a314467c4151876a119c15a837306e2107c7708d9f1fee0922047c32b16e209845708af904061b4462b8d7880af00a401285f480ab1b440f0404b902e015402b801302e6023c025802f05c60bfc445882f0bb2193c0a88b21148a2dc45a1832b1c1e180c3ba817715820df46c98607068627fc5018b5119522bdc06180d101922b7c36a86d3138235844db86dd040a3fe421c809f035e0c3c2da415180aa015c0098173011e012c01782e305fe222c417864f0da20c1c0a8875506860cac1988f43164632e484581f720d601b41e7804d02ae49fc6b58fea8687015c0098173105e176402a864f0c0e43bc3ba8df4861f23d433a86790a5203ac62742ff85c600bc0478057002605cc02a82ff061e054641786d1068627fc0a843438bb2241419588a8861f0bfc01782e300ae004c0b985d900aa43dc81386d1214a4a8c01d4307811e015c00981730bb20154327923b0da220bc3ba8cb910fe43ba17fc02f05c6012c02b801302e620bc02a8b710c062d448818e5f1d063c645a142e380ae0154327801302e6176417142e59bb6334a171c887002605cc4178e5f19921eac3399027248a046c43a82ef26061dcc3b888430a6e3dc20f0c82f0bb2193c70787750e3632e44ff8a0121de422c0f08d5913c202b419b84e309d2002c2b187e3131214a433c853d1df1012e0258cff12a60152025c2e300ae004c6a08ee30096208c3e3852f1ed64b6a171c0570026012c04b87c705e60bbc8eb92da856f442c813424d856e093443e42b78f8a1f1c3858014849b42e40c9c50f031f47c43004177905e10345a181770eea1b441a190ee82ef2d1465c8b42811f023c02b8177031e17e4334888721ee28520c7c18f00ae05dc07f86a3204e17dc85c921f06e208e484d804f18de208c2938a14831f015c412923c82ef17ec35186a5217232cc8b2408f80ae0eec07b8efb1dde0dd43518fd880af05dc02b8055000620e44c3864f005e023c01d829302e619dc0c78193037719dc2ec864f202610344ff89f907d22664614895d05c62cd431086250b1e14a447f898500ee156c2fa4193a2d64cfa0c7c03b052605cc2ec835d0926228415a83f7143e0fa44fc8c2912ba218c17186210c4a063c2c78462811f00bc0bb87cb00ae0154327883903763c9c50589f9011e00bc1968817130e000c03f8e3f11e23f840b986770da21792047c8170bb201fc7f0808e82ef015402b860702ee00ec001881700fe0bf48b5875a82ef015402b819313f225740018839130e205c0bb835d0c9e0f5414981732476176433b86210c4a14dc126886310be0b8c0c787950f3a2a042318493046509360018293146605ca0c9c0032476193c8c241778c9e282c6259185247503c658380cf15b101de058815b0271015e02b805500ee03c40b981771152015400186770bb2124c41c89870c9e064c5068a0b189625cc69f883f0c4218942ae815d056e180c51c8b51093a1b444b189051a9e0cac20b41938006015433b8e85007620e44c38863088617643278193134627fc312883f024e31d20c9c0551072261c2ec860316a21b44482832b005d05de02a800301e205cc33b85d900ee015c41c89870c9e205c0bb819313f22574310853711421d0c02c87a919da30743b487871db630241238c011a1d064e45087431a7e1dcc02c87a9183a1fec8618faf048e07cc3b64177800619dc73a8603147207ac02c8af082a3383c73a413b827623fc294407780aa015c03b808f01e30a4c01d82ff001901de03b80030c062c6c6728b3c80ef20e44c3864f1416312c41f8603167a1034017405780aa015c67f81512202015402b8cff02a2205c02a805719fe01dc3e58003001a05cc2ec8839130e03c42498f79005e0dec83586d10c9e0cac4ba90ef0c0e1e045678203061d03c60788fac82a301dc3e58003001a05cc33b85d91072261c3279231102e0dac0a881770f461e840c98025146a28b46c98a2883271b44327867702a217640c988631aae085c50f89ff120a0cac5758b190e421d2a10bc6d1081a104c58c8aef06560dfc1018975061d064e33b85d90c9e282c62589731a7e287c07d8625056e0fdc093815d07de38c4245848f030a14a20bbc67707d2217c1fb8a0b12e6189409383ef1c6240a42474077800600340b9867700ee09840ec816b148a07aa03bc8390c0e392202bc055000605dc14981730cee1764017833f1072261c3278cff00ae28345058c4b12e6181c68e8d3f143e18843b983f70a6e41f403b800f16862c6436892b880ef1d5441c875b268a0f3c0268217271a093202bccff00aa000c0bb829302e619dc017833f0eaa20e44c3885f0f2a4a2c0c99153079601dc02b879724fe013488141939072000c4c3867710be1e5419f8755001e03c41e7804d00ae49fa078c0f1203105de0178055000620e44c3803b0376282c0bb8677011e33fc0064177800605dc0078dec82ef00ec0018cff05c903c63279013196a3ab202ac17716d21dd402a89c91072064c0068b6711aa05cc87986d10e3617640788b1f060e205c4458b0b1bee49b457a430782ee2da438d86d10eea015428989c914822d0441d908b21de27fc50084e309d20cd419b8033138235644f0853f13221f8c48685b9179e1f7c1838a0881e343cc40b817716d21dd402a89c91616) (ReplayFast.packedGroup 6 0x223436685cf169a1ca43a08b5d03c22bca171c17316c20b8c306860515b62d6c446917885c705cc5b0839510422c74693896b00022d8c6dc829085c324bc18642bf82e63cca15ad05317ee42e2057c7a7127e35846b985e7015d0a4e0b98b61049620841308af3006e0a4638e8b5c84c305cc04d8b60849705cc5b0837b073e0e245798dc3163908865d58b4c842f05cc5b0915f163a20841bd839507422c246e18ada83eb0a7400a41e18e8e223446e41d98da23264170822c838313a427189bf0aca42ac04f4177988a33ea0b5d3cd0d3d055e579801315fd044e115844d06c904362e385cd114a1a0c82088ef033a073c5668bb481e70744148404583a20eb420d8467097a229497b400d801a0112072c7c3204d03160428934811f2ae45f840598792399202bc3a90b9a171c8568f5480971bfc3b6402f966a306c290400d902e0032016c07318b1008e3b58f131001003e0e380f3024500360258057113e1f2c011802d1962003c0178839218e261c00189d900b200340b980c501ee023c1e68ccf01ca03c600a85c70d1e483a072c1d101ee0c6c74884c125ea05f412582ef03ea032e00d83d0818b016400681730096003c4ec80570f96008c0168cb1005e20e48638987000617ec347894b19e6023e32385d919fa20e41b583c50da2139c10b92b71e890166025800f13b2015c44f8023005a32c401788390e86335c8c38b8910560d6473380150e1e0dec3828c09218617ec35f8773023a030c90b891b0075015e025800f00ae2764036801500b2209c681852f0f7e34447c692da80b3012c00789d900ae01b402c801480db1a3c6e440598096431c001802f005a015c3df805921aa134401d40599072012c011800f005a015c03680591962431c7a087e11fde4854244848f23ae0a4c17792da80db32c445181d12696333c45a81231c561a3c2fb801525e201b49168acd0e2d01b645183f5078d01660078b010095015e0078261005a00bc01188390096431c001800d03b24afc0b986470e7d00b6025800f005e008c41c90c7130e000c127842d1f120f3c0b982610bb2191c0b587751dae27fc50089f9189627044cc89e11852015c02c92bf09ce1cc42fa92b71e8e0344064855f0da6081446b8439013e2c8449885b302a201f43ef400f805a008c41c804b218e000c036808f018a182c0078059257d003e21681730096182c323802f0046227c0078751167a20ac1c983b91a25031621681730c8e176401780230eea03144ff8999127e182c2fa8b530dca003c8748b3c818b1dd42168173005e008c45c89ab001e466a047c06d005a10b40b986470bb200bc011804b218e000c75d85f5133227fc45c8ed715ae1dd40078ae080db00b421681730bb200bc01188390096431c4c3800301e2033c273806d1dae27fc31686d100b22b7a036c02301e2139c01780c9019e0344012802d085a05cc32385d91072012c86389870eea1e043bf805915c2121c56f800f0bd61c7c56b92b7011d00b601780231072012c8638987000603940b985d90c8e00b44d189ff1aa214546ca8ed70ee61dd43bf8a23113e031450c92ff065604345108acf090e080c47e80cb019240c42f5853720de01b2065c0cb069d043606780cb1ad2080c08640cb9276250c47888cd0dbe17d2016c9c1133224fc02b82210406044c06783970bea00b41a9914d0196104c35c41138406015c56c8ebb0e723c442fa8c051ff6055a072c02f00460a4c01d832d080603944ff89c1127e044c5108ad9159e3aec39c82031e2230147fd835102af1e043bf86d5013d044e07289ff127e00bc149803b08060cb401186af021b182c57840e5852600ec006802f0096431c00192d501124c743b9889f0e8629d2062c1730c8e008c02590c7000636548098a1f00760fdc15a91c0811f27fc45c406d9aa24bfc195890511e223b44098a0d137a109c6e88195044233f49868c1f0b26350a011c04b011e01b4270802302e501b63a785cf07fe27945ee804f0d1e01b2047c08f0076012c8638003018a279483140c58096431c047803b000600bc268808f007600bc196804b09c205cc41c90c7102e4c0c0018a1f13f230a44ff893f1896261c062934514a61d6c0a883cf11ae1532062c03b065a431c0018bab006e0bf43398ef51d19023e14981730096023c1ff85cf113e1d3c40f802324da2f74027806d8d263f1c84380150af6338a011c04b113e33fc86381570e9e20ac1bd802f07fe1f2c41c88170c8e1764289898700061aa4089824f018a2d0c58c8a3515ae0cac36880cf235e23c44ba8413082a265449d88fb129217d45f5901509d201b4245802301ca24240e0810c818b191c2ec9013081a27fc5028c4b133224fc467815100ae2b4c2af80cf21d203142fa906700da138c28c41578e9e227c4159191076a044a047c8390096205c14981730c8e431c4c38003011e279467f84d9268a404c625881f02a2153484c88d082a30cac2288aa8811f33fc017829302e6191c41c804b218e261c001808f268a48d45248af90e661d2a047c04b103e00bc14981730c8e176441c90c7130e000c45181510a9a0cac04781d906fe05dc0ab83cd03c237ac8ef83ef07e60a5c94b41e1852605cc32385d91072012c8638987000617ec6238673057e00545058469053a0dda0abc8a3218e20ac89e8157188e))))) (q (q (q (ReplayFast.packedGroup 6 0x222420e91830a9630040c0c25310e5012e1658013111206047fb81ef046603040be8bcb266a0f9423d804a8467004c44482cb01fa07be6008d9f0aa24eb20c0c00d169208cc5898b7f07ee0b2c00988891b8a2c9c1f482550386362403781810f263f8c6ec827703de384438e8c1d16e909de00988891b3e493c636863484ab095406080e31a5635844b684a102120f445724255801a2dfc0098889101620841a6893b127a2ef44b58365273e127c250821b01c609540d7810715fa2b9408f811d04ee45fc06043e982fa2f2c99a83e50ed50b2e00988890596152c3b383f320f60c1a05bc013016d0c1e006881a859718ec0098889060e0fd414e90da858b0e845734017802622242a98c330c72094c00b93f284a700345bf929124a9005e2d48297254e0b2c1f8900d05ee005a023c0131112051c3178047178e4132023c01311120fa406f862f029a011c00b82f725e615f48079172808f0034009888907d2037c5bf814d19a20b345bd87950c5e051c40387bd0b4e2dd40238a6509ba15e403a92a7058a0b243b986e7137a26fc60389dd0dfa20843eb821b06f6094c13f8afc87d300343178013111205340a38b83100e2dfc14f8c010ede1e5466887730afa403c5bd807522e60b34164935717fa086c56690090b3a2dd40238c95139635644df89df0dce1f5426e851b19990f3e009888901be154c1e6c00d00262e0c5bf8605264a253a1e2c29d08f245da1ddd34516950ee61998fa71a6d0b5600980ae849b0adc126427584ea0b521c8c4af0ee10df614e907302aa18c21bbc4af23ea0fc21b5c5a90b3a1b1a1acc8e71fdd0d4e0c08440864b306c1924349865a04d44828c9c807700ec59b400380062e021a1d38d0ede1dac95985a302310c36798848685c72fd49518014857f434c85c80f70d463362149c0e31a6d0a462368e1a84d708f47358261a15a424a110c8851c9d085e27c89a883f74a1c1e84173888a2a92057c173015e07ea0e3c88f04d506266609007053a409a057c17316c20a4459f8217015e06240b98b610e461cec1108b5c815f05cc0578b1d03122d843068efb15b5061e07f8600815f02bc584817316c20a4459f860d0c122b6c1498b4c815f05cc5b08b5f015e2d8c1c88291167e061c59785cf113206240b98b610c1a36bc3628adb039a071c428881f0bf6395c7708e30815f0a4459f8187165e05cc5b0838916be062451e8609169a0afc22887a7015e35845ae83eb1a55092e28e87a4848b22341a44189807206245af824b02e62d844108a7d17320ee41ac418986862d8c125817316c21a445b2914f05222cfc01c81890ce60eec38c8245163a314c6618a0b1426312c4678261081a2c24171835316990b8e125817316c21ca47e68b5d1fae2bca130c83d093e1dcc17d87fd0d7a1ffa122c3bb00720c34130817316c2479c1bc8af3048a0b8a130c3bb031217dc130434385222cfc01c830d03122064584818721aa2cba186c30d05e606241a1817316c21cdc38e873515e62d748d18b4c86a718341498ada86870a4459f817316c20d0c58e838906ed0d0e1488b3f02e62d841798479165e061c58489fb0d562b6a186c1ab03120a4459f817316c23a6c55a848f0b4a0d0c5af8261042f085c04d8af2842f0a4410b8b3e84c305cc5b087370e3a2bcc3888b5c831316a41b5818915e60a441308b3e83130a4459f817316c2062458e838906a60c341be435382e62d84148915f167d06260b98b61049606246f18b5c861b1c741a9429182e62d841488b5f04960c321b5c2f725a10d665af817316c21cf439d872315e62d3460b8b5c860f0bdc0d585a900290a4612583c5060e1f943f388a502e62d8441082910d9e21b4366900f131e4d0c25f4291878a05cc5b081c9230e0a42183c17316c20f141b58b4d238a2bcc1ac817316c20c1c584836b169a47147798af286d705cc5b0873506d50f161e283ba879701ec3b443c7914a21e4a088eec878b0d0c5af817316c21cd439b8b4d1af62bca1ddc24b06ed0e9e45289b910aa2e74523407b853a0a5c03d80150a8a153c1d343b996ba08ec579401f913a290c8ac84bb039e007a1dac89d10aa1b2c0e78a2a872318245a6437f88d24a3a029c77b00a50df60b98b61172a2d7a1bbc17310422d821b5c24b10410d6639583538f522d721a8c77f09150d0e125817316c20c36186882085af119c16b430f9cd625c48f8916e861b1f2c0b9922916c10bf619c866485af30f41318ee11765092e16b82fd04960c1e0b98b610c1218345a681e115b5092e16b82fd02e62d8459f83a104962b6a17ec2fd16110bfe1a3883c85fb05cc5b0839b15b60e0c58e839915e60e5459f80f705560b5c177c0391df50b5e0b981fb83f62d82168c3231d210afe1f08b6484cb3a6c4584257a00a14920f0d193031506262d4823d0f7e38241bc4187830e05cc5b0839517a6208453e8b5d0e762bcc5a6860d006e2b6a0c3c17316c207845b283d504ca124c97d81871b560fe41ca8d0d18d604ec24f82d70942062415f879082770fe4196896d12d624fc4ac834d07b649bc16e81910162056c09d418787f20cb41ca8a0d1416284c49f8959119e34941a6882107b649bc2508099093e095c0b082d1030e02c44f441e183c20afc3488b5a85c71cac5ae41e196be0b8c0d7817316c20e5441082bf16b6) (q (ReplayFast.packedGroup 6 0xfcc8078f0e816f2fc40aa908f06a602da0c0c08f1572423c0aa863b0a96500483d80b682ab051c0f780de816f31547188c33016e00520a7c1d7029a075405b411b8c4218a40c88e808107378c5b34013810606040a78155002608cc2498017801a09ec8b1935e80270034009808302362dac0aa814f030202bc00b9079001a2dfc7578005001a2cdc62d89f916e61b4424985d910e2458c13d4017801a1eac00b867310fa4ab40cb800d0106134a00bc00d0f56046c0028083002e2dfc0098eaf05ca062443e92ad001a2dac3018197a19a2d520c4c013015e409c0cb829d17be0fdc3b68127107e14dc6ad862682ab1eac0aa81a121aa00340d0814f0302046c041801303e2091412990d303122b745b583a1240506260d080130106046c0c0814f03e2091412990d30312070a129c00d0926094c12a8b1084a700342498253264e27fc49f8255213a2cda12ad0812585094e0068f9f16fd0916041811b002628720f8c00d09263a540f881f31d5d07c624981f103e72e3c90141f1801a2cdc57d87db19f506860aa8017225505563d5902710fa05540d090e3002906960068328834300340a780170302124c3d585030b3e16643ae876d0ffe0ae43db4189a79a480a0aad0270bf1053e00b87ab0026053c6c4907317ea409c8d981a5200e44ec825414f802e053c3d5876b002605547b082ed03e601cc8a18ced0e8e091c813904910f905560068083139a4d7c83c8b6a802f004c3c48189002e0b4c3f78155183a3d845ff4017801a06243c487870ee6046c0418181000a1eac00980af03e209145bf8b7303421b444fc80170bb221c2122c013046603dc2fe91430ee23d849af823f8a0642e41bc42338c0a2c7c94f8b6683e30034041827a83c7003413d41c3801a4ad20d0d0a91c422cc20c4c7870106062417287ef0fea0684351935f0a064a1c29541a18f560b8a0c4c00d0f56004c0d081890da22dcc5fa82e50fde06961be91e28343004c2ec80ae8313003408d8b7f002602bc3b9808316d638844fc895d1d5e1e1c52580050f5643bc17287f503122c941958b1120f6065c43e92ad03421d9426585aa83430fcc0938fa50c51065e813886f1c5906268038189032e409a0c0c00d0302071c5a3411b8f0a22043d5811a8303071c04180c18c0a2d02041c7ab111a4d6a023c00d1b9e2c940f18b46802f00341228b6b20f21eac00980f70bfa140c27f90b910fa0de481382ed05d500160068005015e20bc8a880170f762dd45bf808311ce12040d281810182068402341a5800a4544041801711ce120415781f107dd011e0238b2707120e0c5a4841b162506060068005015e20bc8a880170f762dd45bf87ab173213b2060c005015e20bc8a880170106239c240837b0182004459340c1801a06045bf4047801a2dfc1b9837b1bc5005e00291510106005c5ef80c1000a409c8a84017800a011c00b808303470f2c3b5418187120e0c5a48c431625030600280c110fa4542060c005008e1da4041876b053a454424080150b3e17e2025c0d50181011e002808322a2012c023847d200e060486a815e830300340029151010602bc4178b7f05ae3f8c50d9026808f003400280af105e2dfc02582cd0106454459380470346070c00a818104660e0c5898c43034a21f2119c00d000a02bc417882116fd06060e18005015e20bc0c041c3800a020c95191508347012c00280af105e2c9c0239151012e409c43e418180962c9c023915102bf003443a826510f9055e0068d4104ca386a023c00d000a02bc4178b7f059a020c8a8846d008d012e3c38005015e20bc041915100960d7423e900702ae0f143364157801a2dfc7f1907b0311012e0068005015e20bc5bf808322a2012c1f083e70c1e3da45ab404b801a0014057882f16fe2dd438e8b271496020c8a8929915fa011c447846d083e0c8c1e38d76808f457c5a44017801a0014057882f16fe020c8a8829f095230046c48bd1164e15c42368b49002e477c51b907b096a3f8c2f88046802f0014057882f010645442548b2717a2300400e829f25b63624006800522a2020c23681a3015e20bc5bf8b49096a005c3f78155008f4a7c5ba4017800a377c8a840058026222400b814d0302037c14f80050ee2293c6c48ecf0aa20dfc9d6848e800b004c44480170302037c14f80470c5e00143b740478026222400b814d008e060406f882d02ae051c0e1876102bd011e00b8047002622240a68cd10302037c0a381c30ec218cc8e391450095070e90c904f00ea00549428e9e82af0034001882d16fd001600680131112005c0a68cd10302037c30c8047201e47b44168e190592000c002835922fe08fc5a5824302ae0e7c4564181838606020f7d3f32535070e00981c31772000a0e1c82d002e011c00e83ce80970034009804a8303004c00b85530c66011c4168003000a18245ac8bab210a491a025d257177220b41e640178026012c00b882d00062ee4619404b802622240258e3107de0fcc8ef82970d2e02dc62a8014816f06ac0d3863b206e0302025c04b105a02dc009804b105a000c0c08005261d060600982cb1112106c83d84250a96070c5cb887280970034165801311122dfc1298b4900960e841ca838915ca2c4c59381ef046649e2025c01304a60b2c444804b084641ec212854b03860602129c2cb0026) (ReplayFast.packedGroup 6 0x6c247868f0072446c5668317113a482413a428587d60ffc1bd85c90b86005423b8317091e2b3413ac28504fa0b1c88d889d04e9006e02693a10a5a05fc00d8d048a470fac026837b07fe074467a81a7006e2c8428185f7002a2b3423b8317091e0a14291911b113a1b32333d0c107d60ffc31893e71b4a230c1d74399828e02ba077c33f073203ba332d18107dd198e2c2846286e34cf498083728633037c2dd42e79df642648d886c8822322642e791cd05ce3db440082f502210b9e44c85cf239a0c6417381118b9e226440c837906e20b2c08886ce8cc3332c33242fd93fe27e417e89048cbf01cc03785e489b7143426d465d8af6163c03a465b829a16742dd46518b8e16543654161933205842fa4645a08217349074381870206ea321c1270b7507ee0fd85fa8c772044405867720a2217a31cc1530032035a2a2c65101a215142fa4635829a0fba319c89b27c518be0e182aa8ac709ec29483e5091607f47c344fd8b3e15d400a4441855609dc75e8a6d0376312415c417784a611641ea827702ee37b215bc9e304a60ffc6b642b593c60ca416b90690571064e85c87c5056e064a0b8c62f13c62e540b88633160a278c1ff8eb907423124568422789fa25e44be8563044e1472048c88101220ad20b8c0130c6a2c2c3198b0f08822c3434889e3160a05c44108ad11df60ffa31bc6470bb242ca11fc23f0bf918d6586863313c61aa421c8b99161d18ce4f18e15138518c68608b2b07d518be0098b0e88eb0fac4488475062e18b61bd9011218118662ec8fdd143d0e165c68253070a0ae22f8c7451d9917ae1218ecc8ac31f5c2b087dc8bcf207c00a42f393f60bcc869439b960a10e41ff8eb90736107456b43118b2a07062a88462805300a40e0407d80fa0c4202dc05d00b505e63908178804320bc010411b9022046a0d1cd890345179630c866e8b97186433540198c3200620a9c61902a5155630c8554815f18e405745bb8c6a02ba2dad2d7015d037e06f80ae828b051405745a78cc602ba2d2c62f015d05060a080ae828f051c057414d829a02ba2d1c661015d167e34e80ae8b3b1a3405745958d1202ba2c9c687015d163e32f80ae8b0b1974057457b8cb602ba2a8c551015d15d634c80ae8a87150c05745538aa602ba2a5c54b015d15c641c80051c89159641c8005107d007600e850d1fe1157e3e5814e843f15d410f42518e36191202dc05b04a105e600481788abb0f0c6704363980e0d8a08dc80b0235156e4178ef88a8b00a436b40078c8e001a192c833064900be419802e8a5f2294401419f8e8a067a295c0711bd1149e1d98de0813f01cc4624025804a027a28dc3ad200114664198b348a2b1d4c4954509913a4462076c74d01d913e601486b8804f009c34d44eda4aa07ba237c46f0c8510061d493d282f7403c0bd41ff83fe1002273c89d1abd13863d98e9289a70ef44ea44cb8ea647ba03dc29f00f50b0e1618244895722fc12242cd859a07ba254d3c103a912769e7803a891f49a400144419726278a0cec19d095503be07782b8876f45a428483b681230244813443988720e545a084410c1e2cf2231c633015d113631b80ae888310e41ca839b15ae0ffc8b18eb888733ae41ff8b0507422b441eb9168885b18ec057442588f60dca20fd393015d107677d803904720ede07b83b706e9105e00181a10f2e09ec18a86030bb6172c498897909fa16147d941e5906a218a059d0fb07fe00ec15589e304ee094c41a8eb307f22f0c6b38a0b1426256446782e507b620c424f80b3054a0794612440f848a000c0d08c2f106a11646db440d87a217f2025c3d1009505de1fc92c8801b00340bb43ff801a432a1f5c00d0ead0fa60068d5287cf00344384327801a0c9a1f2c00d0fd10c56006831487c3003482143d3801a44da1e7c00d1a710406006810084cf003413343cd801a21ea1e5c00d17f50f1e00688c6878b00349d5437d801a33ea1acc00d20a90d4e0069364865300345c842eb801a495a172c00d24e10b8e006924284df003413742d7801a3f3a169c00d1a310b2e00683d28573003457d42ab801a2daa13dc00d149909de0068b4684cb00344574253801a2c92122c00d16f108ce00688a683e3003445541ef801a2dfa0ebc00d116107560068b548377003457141a1801a2dca0cbc00d0ebd0606006875882ab00343ae414f801a2e1a05bc2ab08de3802047c00d0926004c00287cb16d62dfc001864f04f6180c5aa8f2d16e6023c59b90432226112c1fe8c5b0b2a1e8c33986b10cfa27fc4fc8a050a423bec6b08957119e24bc1938cfb0946445c1ed408f801a2dac3018b551e5a2dcc009827b16fe193c0018493000a023c05785d90cee02dc0a78a0b189625cc41f862507ee049c1f782af1c621a9c24785a51735053e0068b6b015e19dc1ea8ce510c62c9422190d303762c4205bc00d000602dc6728f4c816f003400186770bb20f543278a4d092628345058c4b12e620fc6aa862507ee103c07d86d1024e0fbc24389051c6223f405a8efb02720614247408f801a2dac5bf864f0026000c002808f270220fc4fc8c29029e3bec05b93651efd053e33990db20064a2c431829d01be3c6a047cab9011e400c06f80d71add023e55c80b7011e3344847814e816f06040cb8bf102aa02dc73941979b122f5414f84cf028e))) (q (q (ReplayFast.packedGroup 6 0x7c1ff81d1113a0fac1ef932114861084219843506f61b24142856b0b824bcc8a480151ad606a408f42ad852e4a9c1bf85a526f109b621081b1836241cc3de837f0cd50626049838080fb0e04155405380a6024c0f78245003e0ffc03e846d07961dd470a82d503de00140ea8245055619047c78795248a21f43398188846f409c072901a8113259437e86fb04560ab203ec09303de278c01d800113ba272c02982d5000a0754122827b00361dd4398808913fe27e44e0807d03421e6c3f186d1180634041f381fd09be17842ab83e508ae36a203ec09300a60ffc0ea89010d11014e04981ef000a091400d89e3065609ec00f8063091e014c354807d0f2e1e7c3ce81a10eea01b4062803b08b2000420192d51b52282c66f84a913fd0316839838280bb2e9c387823700b901f61e783ff091e024c0f7800503aa091400d89e307d6093c249877500fa37ec3ea834713be27047a3407d83de1dd400281d504f616bc2d9826d00fa105424580c5079a0bfa062c8e110be145c430407d907a37f44fc8c2911c2218403e8461018909b60f78775000a104c10283cd26c506b611b917e80bb00e402e41658ce601766818e7880a7123c04981ef000a0754122801b13c60cac00f806307fe0fac1bd82ab00ba014c33986770cfa19ec0b2826d0a52117c4708a0d141635846ac8001007606b40d08725045638bc1b6426d812607bc155864f07fe007c04989e303de123c15583eb0036018c249800506f60174029867702ca19cc12281d50b6e09ec127826d0e4a06849da81ad007509b66fc877b0efa122c20a857112ce28044fc89e118520ac20d6d07303621ef41bf8015038a03d40a681ac836341cc6c487690aa2154c2a5837f002a460c0a441658cfa19dc33982450f2a21740ac87690ed615442a5828902ca3c3401d81a306fe429a0b2c27b0c7a195432985bb0916049c0d1877d1b5200ea029c24503aa0aac2db81ef000a09ec327805282b31e7c232405382b21adc64389b1135e1e7c3ce8c4b18523ed469f8e4100a505662b886551afd017611982ab03de00141278493035e09b402e84150ae206c40b28159140227e44f08c2912ae25746f8803b09b20f4c4318795088612f43b491830a6e189c2a544d9848a30a447081d50cf6021449a807d0eea0f3c69a426d855607bc122827b0206124c13686ad0cfa19ec2c6879f08be1f243bd877d0fb109b611982ab03aa09140d781ef000a040c24986b309b20684136883f07a627e43cf879d185239042c6426d87ee100c25e84c300760dfc2878e6b04da431226cc0050f2e0f4c42f83f7141e130c4f082fb133909d63de827482fb13643b440ed81da02540be43df913a0f7c42a831d14ad148e3b484cf09b3152c03a44a9832214a43c881370c3a1684482438380723b52065c14d19a2068a049c3eb00360e0c00f806307fe0dec0498b130c1212a43028b0b03a246fc72c80cb02fe01c446543d7a2460a12049c8390126018c1f5801b07061824254817109b1024e00d83830126270a143c6431be1024e00d838307fe0f5c318401f80c60fac1ff837b003e0c8c143852301250ace37386ef0daa0acc013409381260aac1ff83eb00c6007c1bd8323050e0e0630181d48127018c1bd83ff07d6007c00d89e306560e041918e91201e229459581d1050e075416480050ee6325c89986cf230606ac3f889eb0922024c2c981a10bb21b4438f89da87030dec1f58063003e0ffc191828707990b261918a47113618b2143c04d0ea642dc164828680c7006c860838113c5007e031801f03aa1a3434442ff941a282c4e08c4b05fe1bba346c06307fe0c1c295c1d10f1a14aa344c6030555018e1ff80630442007c1ff83eb00c6385400d824503de0b54155827b0cdb00dc02a81a081ab39640658e2280c70fac00f83ff01aa15dc44e8a2b00c601646858317007103561ff83eb0036007c2478577048a278c1bd8a2b00c619b42d380d48cdb19b4155832b0bb219dc343803703411a1e36887971dbd03560e5804d01aa388c21f911f0cdf17dc2dd466d906a20cc01d8a2b00c6072c2d380d48aef00dc175401f80360fac1c181710a46007c26cc03709b1007e1f5801b07060ffc1bd878b003e270a06ac14723be060c06a8553015d007e1eb801e8a57295c44e82850a5615dc03a466b8c6a0052334c6cb0ccf15dc2e9462d886a01622e2c1470b75165e32e831086d71b1c2e9859706d61db2158c67d0cf6216c42e87dd056241dc062807c8ae7152c23145238c1212a2049c093012e399a00dc01b0952182412944778a7e019a23ac0f5038a3d040cc859f0359032e6b580ca81a7388c07a804d13e2034c00a831d1b5a140c03a85730a6510fe0928e2b015e10ec872852c84eb15443b4401b84a6430400d827485eb0ebc3a9832305ea034c3d980ec84eb2c7c302825282fb1d4c19180970b8a42d4069401b87d6013412983ff06f607443338475024a006c2e4801f04ea2ca4448862d097a0c740be9183087d09d612984750b86199c00d83eb009a0ffc67a81d106f600dc07a8b21002a0c5c13a4475a182199c00d83eb07fe0dec23a848f08ee00dc5904475a1820ffc23a8e9b225111de0e88275063a446c142c89d14ae1b3a13ac4c1113a446a00dc37b07d601341ff81d1024a33d40d380371642148c1428c130a5a) (ReplayFast.packedGroup 6 0x278a165c81905c5095e13b839306520b5c12b81ba80c3158403042798a521484245806709d2340212bce8b057108be13d89bf127a13948a685a11a920f920f6c54b0afd01a62838069039b00e45d5416f8a0e2eac99d874d0d2600e468185fd00d24c6c07e82f11fde0fd20a1c98d05e9038617f8245000609dc0a1844306a6112c01d918d058e206441980e103421e5c2b3826682870bfc1e683cf048a000c0ea827704f6050c0d087971032278c0e685850b2616ec0938f2b007605bc0d841cd8da21e5c41985d910c228345078a13138226646ac890513c2233c6028e7b06620d1410183410be906c62c2827f058e164c2dd81c10aa610a414b814d002a037c1f682f7258905be3cb87730f1a340416389bd106630c20a1c2ff000609dc0a18305007620644f1816f05c6099c036841d04a60fe4196838302a21efc13c416f85fe050c01d82771032278c1fc832d00060c1437883cf048a075413d87730f1a28ac7f68a57057205bc133806d039a1074333825300021b1c5df867300721b543698d67059e095c117893b01920ada0b7c78d14ae28ac2c985bb0382211c0b786688287099c0a180c580da03120a1ca2b039a1e3452b806d0cce211c36740e1861e050c16590731b12068c01c83ef1df6460421580e1036207b2187c479078a1ef4287830e84af20cc6148bbd18d6469428c8257010d050e5158a271c320fbc1f6813f02861d8c14e80150a161c341378df3032d0bfe17f942285971efc3de8371002a32bc16580ff1a410e162ce801480c301843ee436d8f7e1ef41a3c015029a16ea182c8350ef10bfe1e7860922be026c1338af1083a2c6a17ac0670b7217bc3ef42e9903200020beca2b02f90b1e2c985850cc6152c2a9918100ea0c640a391de856318245a9427f8b26198a13cc959197908d62238f5c82271e6c4e78112842f085c34242158eee34ba104cad51e061c745768037166506c62a487688313152c06580ae822f0e6c1d09282821f0e541cd40f39016204431440ed841608d46be837504fa069c174848c813f0e145c782768113094c01d8327225d01ce28387b50e8a173c7b580691d3a14cc206804e80c715ec32e904106421e240b484c280a70b4c3b5401f8c8e416200dc41b03610006029801300e60fac1ff80530646006c049801f00c60dec2478079000a07bc04f81a101da0b4459583f701e648fc2e685c72306000406a8593271d00060ea871f0da2278c01d8001139630844a48443065609ec081810f022e256c482818901021e8c04441898bbe040c0c48185222200520c4c4450a4a441447b80ea822f278c01d8001139630844a4827b05ca09e409a828901121db43d185550a4a131447b844501d64412087c5e1026e4972079cb2b05a20c8c66887ad245a1a4c23582bd0bfe483c90982c70a221fac13f40ed81260aac0498073070103562a9876881a7117c3d1822b11c9027e1918747013e33b49028edb1b6902a6287870c813f1d1c1918b2b192214bc8c3922d188d01ce1f583ff00a6007c03180ed05ea10bc1d740538036024c13d806307d60ffc1bd824500a601cc0f7809f00060b54054866d055502a60e88e5901e605fc06a409f812601cc42b805300c615dc1f5407380c60fac02980930036278c195801f07fe0dec41c818900e6290c04f8855110a123c0548245006e0684158804d01a6072c10a8e23087e38ac33740d3806e013403a80d5063a12b408793fb01a61dbc090855307a102a6155804d0ce619dc23185bb08ea154471581fb002a08549c68d4c813f01cc1ff83eb00c6007c029837b0152027c24740a9831202a416a409f87fe01cc1f58063003e014c0c4804d06f602a42d38075063a00dc087809f0412045c33981fa822f0fac03985a700ea007c1ff837b00c6014c026831d006e043c04f81f70126068436882450f2e157c23a81171012217c50689c12269045e00f83ff10ae024c18a811725be00520d4d2df0559045e2d38075012e0ab2054c5cb039605fc72c407380c6014c1f5803703520ffc08b8885091e024c1f58063003e014c0c482ab00e619cc33b857280e7024c1ff8117110a123c03183eb00a6006c00f837b00e61c6405442b190660a0e2ec868681530684442807103120aac41c804d048a093c24980d5095a12dc087902d00763a1422c840f141e02a44f0822b0452105a087c3050a8d034e715810f07de17f401d84f5081d01ce1ff811700e601c41f5806300a601341bd90b7096612dc06941a99092045e1f5806300a600dc08b85a30bb201c404983ff03420a0c1108093007620dc0d083ff07d6018c00f805303120aac122801b13c60cac0d4848e8507024c1ff83eb00c6007c02981890556091400d89e3065645c42478833035319dc343411787fe007c42a842100e601c41f5806300a601341bd81170ada06a42c3876f22920c146b5827d096239620d4c3eb00c6007c0d4411787d6018c0298037003e045c2bf809307fe2154210803b07d6018c029818913c6068429b82ab0a9620dc2ec863f0da24ce449b86210cee0884001411787fe0fac031801f00a6062487285bf0506071408b428380a60ffc1f58063003e0624872837b10aa10840398071009a45246b58124835301341bd874d0b0e1dbc7b08282831322741ef932125d6172452140538126014c0c482ab00c6)) (q (ReplayFast.packedGroup 6 0x112c043803a8137278c01d8ebd0376312417140938052091401182ab04ee03743ca879703422064087809301f2282c4b980cf01360d4a067c02301ba099401481a1005a0aac067863f0bb2180c303862103aa06ec29b85071ece348c7a98390819f00a44f1802301ba033c03080b2821f278c0d082ab04ae0e0207cc02301ba09940148795005a09dc04980f8805b20cc41a803b1a5a00b207cc029048a008c06e879703420aac13b8cc304a6026e303809a819f00a401182ab04ee018401d8ebd013706ec7a983808127278c122879d0f2a0aac33b885910ba018401d83f902763d42014c029029e008c40c84391041021e03087bf0f7a4c042fd40619a5a05f42d3842b028e16ec71884fc80531814014402d82fa169c215814707324ecc42a402980462da43978b410c1a4d7c04d915f15ba2bd47458b1e804700a444c808700c209dc00187851032278c01181a10da200b401d8305065a0fe407c85d91ae2204c15c8945083a294c0dd402d8052018400180230f0a021c9c480cf113221548c085cd012600e477d802d0d9646c40ce8947033642841b982691009033e0148785022d008e40c89e304ee1ea401182b50076112c19680ce81f316142c982e710a90186043860901f2183440c825500c2093c08788210e3a0c02030d12100c1045e52b885102230a5c1a140f9805220640438899233a03e43a28b071e0a2bc2075c93d262e25d2070cadf09960bba030c2551042043c0308b068127426444c85cf103e005423c80930d9e0444523884f1c15024e52b8851051d00b60aa802c810f00a4049800306a6094c40c89e30656000413b80cf03421b44043803b060a0fe408b85d9120a204c98c83b9235e0d244ad894504560b941ed8dbd026e03ac7c58c0f11f1021e368881913c60cac3c28087271220cc2ec88131ba20d9c07180390bf5033e40c89e30f0a09dc44c87a900461dac01d8305051238d41fc83db0e321d143a3895b079a0ae41018ff2812700a440c8093022e03845a58b77162a17640958b3b106e35c40678afe825718243068b5902562b9a070c0290126045c419881900021e1444c80e116322d0c58285d90da20cac3048975167a25242e7860d15ae04ac6338ba515de1d4c655919914ae00e49ee412b8f0a4e2440f838281c300a4049811710662064000878511321f2c0a18c6721f603840958b210da24182070c00112d2480c41086090c1a448407085bd05f63db438e8b50825720cc6148bbd0256135c98a83650df21bdc37a85d906c5050e40c80010286378c59041438f0a4e2401c81171066206400084511042182430685d922420cac0a885fb12ea038c1b38d61141a21843ca86f31b122d440fd8ade812700a440c8001012504ae6148bbd0a32407431540cf805222643048b590c1a173c3a98ae71b4a013427f855d0a6a13c468280ce822f22642c2859304fe4f74713839481c3082459640cf886e1e3a049c8210e3209c466b82671e9e3f5c1c140878f0a22642c281891225008e3d48785113241cc2678a5710aa46042e687f70e8e008a034c3891651018608b80f71df6336c1db4029812600a403082cf04ee0e4c16b81bb083a0ae2030c2e90053024c122800304ee09ec07082f10a261aa4034835d039a06843cb86d100520c1401d8dab141a282c50789c11ab227844fb8c9509ea086c02d83950bb20a8c48289e313f6018412783090302013c6ff87dc80c30cec2ec87971b5628346ac8c9513ee284c4678a0f13c2282c4b989c106820182014c1cd03421b44122827b05e2144c35483d5036220cc2ec881913c600a4482868711e2277c506867f0d0226f449d91a51e76050a014c8330da21e5c1ae86a9065e021c1118029040630b2043c331065e1764419835d04f61aa415c841d0376033c0438c951396109c6ac89bf132e283c4ef8519183646940a183e50c920bfa043c331065e17643cb8087141a282c5078a13138226646ac897313c2233c85589f7068203cc2fa82df045a1a0412840879066146460d91a5045901a60498245000609dc070835304a6021c182803b064e01a40d086d11e4a28346b08d59120a34dc4fb85d901c613d42c985fe80d30c9c01d8003060a094c03488611aca283410d8d6105260f2a034c79500d20b2a043c09304a60d4c122800304ee09ec07082f10a2606c441985d905ea21845068a0b141e284c4e08d5912e62784467808703421b449a080d313ee32544b28905145e0d0402d832b01e6089c340862118e20944266812b08ee1b9a113c6d10a42089c48684e305b5021e0498353000606c441980e105e2091412982f510c2284c4678a0d1ac224fc2ec827704f61aa40b788190572278c101821d06563cec0438d790cfe1a0434542f5800609dc3ca8797034205bc40c8f670572278c10d8309040617b4043409385ea024c40c8117083a3ae2180c34515bd024e17a88190125018607980610d0204d463840f3906619fc2c5862080c30cec19c822d044e0c042668061026203ca1cac5930bf107360e683af07290f2e63b8f67075f1efc01c439b8b2617ea1cac1cd239e31da1a2c41d15ed0ca66ba836685ff138c2fa41cd8a0e3eec0e642f581c22084178c71910ee053a163c20306c106c6163878d0361029625280a50941050e290827900be050a16fc30105be102c03042cf9032) (ReplayFast.packedGroup 6 0xdfc8c6902d14ae02e205dc4ab0c1200dc5a94053801a22742108467017e40b442a83b103a6014a05cc04903e902ce006889d0b0a164c2dd902121d5026641981b10609024e3a68876810f0bc41e74077801a161413f859300ce152c5d585d314860ed2033c5850621014e71c8a2a805300a40064049801a1084235885507de04fc51540298b3a026c2dd88cb028228aa006c00d103200a402980130556180c0ea860703c609dc0b882450126053c03b891d0092458c07b82b905ae080c184825b043608fa024c9b112d6068436882d50c7e176413d817104a600041958049037203442058f3b094e24ec4a188f1119a238c2fa861f025e138c35b87d30f9e0f62024c0490656044c4ee89cb1362252416a863f04f6021c2b780670cea1e6435b8c9b0fba126427a8328810f0cac4e589b112d6252431f85d90cf206d42278d290d6e0d9c3e787d3031a03a464d83d9025a13344de895d0c45019e31f85d904f215bc29485210a4a27144e0848b00ce23dc46684e90ad217d429c80c9051605ca03bc1a10556180c0ea81e304ee09ec0b889bf00ee458c16382b880ef06840b889bf215624f44cb86d10c06075416a863f0bb209ec12980010656044c4ba80871e7620dc15c803b009a01dc4d989b5137635846ac89e1119e026413c87990fc6326c4b28f3109f600942fa86e5069d026649e832b1e7625cc31f85d90cf2113c04c8d2906ce0d9403387cd031a03a4114853f19361334311407785aa1b442ec8171065625d441b893d1e76044c4df90ab12e618fc05982790ade160433a87990d6e4ab405c834d019204b43bb806711fa01da05cc1af02e20fdc24d84971c321f740fd89df204e358414e8d2b07e2038c715811c80ef0cac2ec8a9d069a07f403b80250a76188a059c93d06563cec16a818511ce02643b98d89046e07ea04cc32b137e17646018d01025a02ec07481330171024e122860303aa0b542ec827704f6093412b80370a0e094c15c83e90656080c1848087123a2ba412d4087840626fc4cb893d03d2151438a834f229a121c2f98694809342ac615804880a720640148439001a004c3028bda809308142048a9c80530034011c883217d00360118029001a014c40c808704ee0aac00189e30cee181c0dd860301ee0754796916303420ae416b827b040601245068a0b13820d82024c721040620cc22985d90a32218c60d8325005e110c11788d306f224740248ce8810f2064029802900464d7c796801704a9014e00680290f0a008c40c805280b707741c480c080a7021c13b82ab0006094c4f18ce50cee18fc41985d9141637744b982d31f721882016cf2d26bd00360148023005a09dc1558003001a033c01d844b1032278c75e81bb00b6014c16b80f90571014e067803b07f20cb4001844b106a014c0d081e50da203ac505405b805a008c155800304ee00a400680cf0076112c40c89e31d7a3ea40dd4053819e044401d400d805a000c13b80290f0a0d4c129881913c60004195800d00b600ec41a83f903ca05dc5068a0b14260a2449f8959119e014c54e8f3b013237c45178cee80b700a43c2810f00521e1406580b30cca44ac636400d805a094c40c89e3065600041a9800300460aac13b827b00521f2c339867b0cfa045c02d81a10da202cc01d8835001a0fe4049895b12da28341ed849f1b560b74152872705c102ce3c280cb230230dc059405b80521e1401187a900b63cb43b5876900763ebc03f87471fae36cc3ff831f0541045e339809a8127358448285e9182100b630280290126033c0118b3103c6005c03f802d1df504468ce93f6819f1e1406580cf021f168c0c440cf9fee46041f783f308f60a5c00a80750aa2169c1cc40b3813616ec2d38074812700a40118087a6be3cb4950405b80521e143d487690a96035406590731b12148c8c083ef18da169c18c402d85e613f2014c029005a0684049824500460aac13d80dd029e021c05988330c7e176442f8687141a282c507863b016a27044cc8d5904a225cc4f08c9513ee17d43108f3100b6079c079815b099a3e72059c0870052008c155827701ba20644f180cf00760b8c2258ebd016606ec07cd1630701033e016802304ca018407c9181019e169c1cc876110a903e63c5854b013615d49a44087805a053c01481a10126091401182ab04ee037433986770cf619f440c89e3010e00ec04d80cf0b4e171204dc5a30ae5021e3688835089636ac19683f9141a282c5078905138224fc6ac895913c2176c2ee90ab192a0f6c79882d90ac500b6014802304ca03740438833021e00b2043c087005220644f1824500460aac13b827b01ba026c2ec86030c0e07540dd8037057208747a982528137021c07c8a0d127e00a440c802301360184087c7bf255213f486f862e8137278c13b80dd0076112c22080b2810f00a4011826501ba19cc31790df255200b401180290556037433b808701f2284c4678a0b12b2283449f881913c61bc413b810f00c220c401d809b065a0fe493782b701320d2c1ed80c919dd03e6014809304ee008c13280dd01f2219c43284430076217c419802d0f7e1ef400a814d07de0fd48c087670b4602ba07cc0930052008c155826501ba19cc33b808710c220d4016803b06da169c2d180cf945646040888074810f008c01482ab01ba19dc339827706a6)))) (q (q (ReplayFast.packedGroup 6 0x55a134c00107750996002859a84bf000425a425b800a23a212bc0051a290956002901c84a3001484a4249800a1e42045c005011508fe0028452846f0004724423380024d12117c00107c108b60028eb08453000495f422780020f1a111c001255d088600082cc843b00042a6421580022352108c0051bf10826000843c840b0004276420380020baa0fec00124a507d600091a883e3001481841ef800a43ba0f4c0051aa9079e0028d8683bf001484541dd800a28ba0cac0050329075e0028bbe8387001463841bd800a31aa0dcc005120906d600288f0836300144ba41a9800a37b20cec0051c81066e0028cc2831b001442f4189800a21820bec0050c4905de002862082e700141ee4171800a218a0b4c0010465056e00081f082ab00045934151800207ba0a6c0011691051e00081d682870004572413f80022dd209dc001170504ce0008b56825f00141f1412d80021e4a095c0051075049e002883c823b0014421411180022bf2077c78106a103a603083ef1c620dfc27e85510859033e2c980e8819709d47b240c1879e208205fc5530ee102e61f48820816f3d3c41040b38e8e340c3d48ced174e36cc8d980390ab217ea04ec7470ee61ea4648409b914a504401c40998b9e1d143fd4091800a14a40ac895f1f85021e28a81e280f3000400281ef1f021bb203bc7890cb9019e32b88c880c3051c52580ca80bb164c2e793dd0d8e16ec45293e080a7173c9ee86cf0d8200e2024cd7b00863342016c7a90e8e0172014c001060d009623185530631008e2a984da801b164c5d54005800a000640c802d004a018405f82b913c6008c0008397037628c4006402380c202fc4f1802507d200b402480b3017e00b403380b900760cb42c28029002a003401282b90406227485681df0376008c6b4880d12822f5c13f86e90a961dcc4654023805a019c05f80b900760cb40118003060a009415c8203037635a449d88f10da201dc0d04049805a018405f8023000617644198079007602e40248a57109a0a5c96f4049801a108405f80230006278c01282b907d2091444e805310aa094c515832b0092073c0d080c101721ef4006889d0842215451581cf004a1e34870819704de39c42cc83b480f3018405f802d0046000c4f1802509a10186006802d113a00943c28079010e02449908a570c1a0c845678169097e44ac0304091813200b2043c00d005a01e4043800d00f21cdc04840998f0a003444e88551196173464b86c503921b042588e8900290246006882100f1021e012800d06f603bc35d407b86fe00540e484bc80c300340e8889d070600e42e3886d074d00b640c802c80931e5c3f940318226078a016c00d044200b40068079006100b605f802d009200040129202809320640248025001a1e14030842108ce27d408e86331c3201ec14e81751fd23ff4668824923b101860248091004a018203fc1e31df62e6c07b83b30a3e3bc2030c07f14d1012605f8049001a3684442847310ea16a415590d70a4e070a024c81900610096012804900c200349af807880c3003419187531136328c5218785013a334467c898f0bf501260128049001a074416483c90a12325c4654049804a003427382668087072423884c0804b206402180250126099c0068093113a074429583df2696290c21992a907ad00960068043019e02fc0d086d1048a010c01180030f2e0034043809913c6000412980b3065617644ba88ed1026272c5eb894513ee259485584f5009207545df821509ee1dcc012834d04ce0fdc1ef4049813217e440f867301720222021c00d044200c602480bf055600c405f800d05c640f40e14031817e278c02482b90406000c12288390002094c03f832b008606841128031192a47844e54043817e000c02482e30002278c15c82030556018441986770c06176431f81c303aa141c02192a901ea17f2021c50707d23d9c10d84af0ee214dc872843b0c4214b44d18043123e097a024c0bf000601244f182ab001a09ac0d08111013600ec0f180f7016e13f477d41118da202fc1228797001a19dc2ec863f025606f431d803b024e27d2024c0bf13c600041298111017e091400181a10f2e0cac155827b029e1b440958049007620d422c8f251aca28345078229138224fc48289e121563cf42d8830c825720cc33b8282822302fc15581e3006e0e0205fc0bf0442003205fc111017e341a068c0d10e9a141c2cf8210822f42b41b84111822e2064088411d801a119c81641118c0a047408880bf001a253c0958b3100fe09ac5b38f290acd04ae81e800c8137003423389f5231a40b414e807b0135047605f81e2813705340a38015145601d43b485a9013504460888117817e4d1a089c18b26bd04461748b94809300342108048821f176431f8e6c81f3116c58b40d1a67631dc1608deb0ab2154c216404981a201249c680eb89fa07041a3404981a200344238a2b1c1a01241cc8551002903a62fc8e2708c5034600685a70b4628ac03a82970351018600680610b4e168c426807504ea0ab2030c00d04da211c02492a900c103262d086e6817f0324006860d15ce28c405f40c9817e003440c80d11462099c40f80b9019229a2068c00d019f11bc51882672132179a064c60d09a22b42060c00d01721ef42e18d2d050902fe40c8001010e208205cc00d113a) (q (ReplayFast.packedGroup 6 0x2a40fe8e3b1ca60d6a054c747015203643fd40a981521742088c087171e00dc023410d805202dc043837b021a3a947ad818b196204440aa88a503a2048a0aac029016e00c2088c111071a0552086c02900921d1c19182db03b222940398051021a42c20ecc2db03b2285216dc029016e021c1bd81ab006102de01480b70092021c1bd82db02d60b8e77782f31eea379407b8c4d05c50b6e01482db236e266c0cfc1931eea48b205bc049010e0dec0cf80b38052045c3d9850f0d1e25c405b80b301fa15047aa419f805201240cf810083b33cb4024419f833e4d7a05ec1110746050a024c049017a021c0ec82f5808e2e3c17782f1a8460e249dc42ef805236943a9855c858b05341c4815483b3016c043406980d22d2a05ec049010e0dec05e81d911ae05aa0ecc029017a012404381d9029a0e840ff814283b300a40438049017a07fc102871d0052021c02480bd03fe0814162808704da093c1ae82eb07422b5422583fd0da2191c4b3932d04f2444c3d089ff067219cc3408d591b760762175c60d15ad0b1601481ff00ee099a136c2c51695081656f83a1168506360a6839f022102f602480bd0052021c099c16b05e6434c6f28efa817b005c024c18d017a050c0248615026504a66688a4b100101260c68087017a050c1d18111071e0554191837b0092063413680bd831a063c01481e104090256014812900e2229418d832105a6197403a86c9039212c400a8543089a025405e908c825300a402b88a503a2481c16986cb0af61974820832102510b4e2ca8384843f00a4820868328064a0417b91dc80932294024418d805201fc452808706f606341698ea51eb6062c0e88cb10247048c07a80f10636130c26083f72082110c10f8c9685a7063403f808706f628c4169826f84ce084e0148a31009e0a849e48d4505d600042bc904104de084c69842eb80520a849e48a31009e351445293dd144a00e48568fb71eaa13ac46042d795fe0e8c57342d394620b4c133418d80fe021c1bd82eb05e206ac926817b84ce191c19188a50b9e35ec15091c505ae1e540c687c90ce6110c0bd93dc835700a40e88b2b05a20bbc0d58491208217348738c9685e30bac03f808706f6164c17782670052164c17788a507360a849ee91c506d2456c32e42ef8052191416842eb80fe28c4043837b0646229402182e988de0b9e2f3826685c32bd41c68b1e852b2c7c1c78adc84eb15d42a8842d038205d45e3426b817e23020f6c0292602100203fc07f006200a20e5c13d04d6065a0c9c029075608f44cd8c4923ae014407680fc830f141c2cf8186831f1824099414183a2164c0a086c7227e1132060c7b10326416a05bc02907520dd461e860108e231ea059d1c3031d021e17080c105c202dc04380b305c24d7a0c1c7751c0d04f601483a90bd643f461e837101fa1ef47b540d98052292c3d487471fae335c6d98f6b002a036409e414180520efc0e8911f020d016613a80590b260e0c0e885bb0ae61efc14a836a80b300a416a81690bae07b482082e500b2072c06d83170306050400a42e58052410403a84d3063a494406b429581aa0b9403a92d9052a16d400a42e581aa0504962814485c700a486989fb04862b3406b928c85c300a404385071042040438c90c485bf0c2c01442dd80520ea413a811685b700a411e83ab0be1072645281c90b3a1b22039cbab00e600e201ec0290e8a0ea42f58ced09c202ac280803d08010b3e098864907f6417a15fc0290316023401a4087970a004c043428f857e00a212ac449213d04fe2bd8572820f00a40e883bf0245025604a85951a9a1132038c029114a0ea403881cf0b1e3d5432890ac80c7018c01440e18cb2101c2b24087912a00a4043813f04aa319c1678de316422d0c4108719029e420491093910b9e0384083855d1b4903863548b4307fa164c07089f912d24fb414784a081c311641998c29177a03847424255810e378c01493730c1a062c56f40e184aa06f407042d98052164c45281d1077e018c364419580521274306818b15a903860ca864a80ef0b0416c807700b9021e0438de31042053c84092210c1a038216cd099072a0e6c668850309fe4b1407e42d78ee6334440042d3805242649e48394810f480c00b8821029e021c91041738aa216aa083c3fd0e3a2c8456f833302e625244b58583020e12820b9c3fd1896256462d90a902e61b6c30d81b0827f378c09f42cf9bc62cca166c33f0051034601b80d08597051c072415fa1aa057a108c77b0b660842153c593083d05260a4829d054d089e22e82268593191c09542c7a15a3bc2160c5931df50ade86a8a4f055a0ad614b865c855b196c188801482fb191c09589f912ba05f20c6c31303190a9607f8424854722949f381d10ff200e2150c1c9114a173c1e042938ee618f4145428f8c7a3d5a145c5930622118c71385530c0203fca0280fc811f023c13b4097812e1eb42c842278d0207920bbc19102ed039686c9245255a0394113423b84761efc234829d20490a26966846f260105268ea83770e2e39ac8eb91b306fe0522002c00505f9034e00280d2850b0014470401f800a007a141c0050cc10226002808884ff001425440018002197a13cc0050c3109c6002863684df00042f2408f8002023a0d2c005034909b60008a1682bf00040af41578002) (ReplayFast.packedGroup 6 0x8640a9857901d500de00982ca806b1a042308170801f003c01b8221006e00e401a82c5104100e601b803500d200dc0028035001e00e409d841d1892458c0544069831a208201cc47d0306239c0af4037815602e401c80ab006a003c01b83cf284900e6007814f015600d430480392846457c58d4039814600d400780ab0072191c09589ff0bb218240a789c1017628044f08d5910420b0c03f80690d2207ec0ed814107122d0c368916d0fc607bc271833706be002c380897d098d05060ed85d9001e053c01a812b13fe270405d89f912ba28044f08d5910420b0c42b807f0d5200141ea8b210da202b48b687e303de138c0ca80b5191605f429b8217030a239c6004069801e053c01a80688073003c0a780ab006a00e40e2877300fe00140a086910331071600787750561066602c804d03f636243e088e7255a06646cf4141801e496c00780ab043a053c01a915f0ba902ae03f800500b6050477782a504b22b32051c07f001e00d400282d50582164c0518bab0bf20e6c036850d01ea00541e89359053202ac057819703f1028e01a800f00fe0b0416a814f00d308744108389046601a203fc0a300fe4d7c01b80b9806a003c5c780b88147028c03f40e5a0fa035a03fc035001e051c00280e5001e01fa014c2cd0565006e00d802881db03b401441b5a73600a202bc0570051067e8158028832b0b3419e418f84ba00a206bc0d70051062e869802882030404014408d811a00a2020c0410051009e1668026830736c4014417f9b3a00a20bac2cd0c9905a6725802882b746ac0144155933600a20a6d1b7005105064fd8028827f098c0144137859a23aa099cca10051048e477802882270ea40144111859a081a07cc35b005103a6211802881bb106c01440db841e00a2057c20b005102ae1ab8028810f0ef40144083875600a202dc3ad005101661e1802880970efc01440178cba012a007c017006a01647a7800f00732e3c410400f80b2016c00b8cb1007200a41d6800f13f603dc1798082807300a41d680050a363bbc07b82f3054a00e42ff8e2717fa3002041c24318f645ba030c0610106012e01480610095020e15a83f280b74d7c02cc01700b23cb401a81f280b300a4002805b0e8a016202dc029075a37340024059815611ec6d84017802e016402d802d2441016e20e803505ea208202cc2ef002f4d7c00b803500b6181401b8082809702bc156854b116501162c98462802f005c01ac005006a01640228029077e106c16a8c4308da40ac9f781d306b612e406d81c50c710116014803500b20014043804503160ac4304804b172902ee0c18a48810f00a401a8059000a05a40898029077e106c23384bb03a64f6202cc029000a023420d805908da4d7c448838680b3021c0148005011a00d43048059047601b41c14087817600a201ac08701ba32c401a40dd8052001481e818a817702349af40878052001420d808d077e0b449af40358052001420d935f03a2229408387f901ea03c2018c029083603a2002c029059a03e4043803501ba05ac127803105aa02ec45f872f0eea0b240f1826705d604044ff8a0113f21aa428983a1040a27046ac89e114422b5436893eb18d234043f185d909c6095c002813281f3037401a8087029a0e840a140dd806a00c404380dd171e18241479423073e2bc206ec035010e04441788087006a0444162824f00620b5428980bb01ba0b0c3ba81230d520b244ff8a0113f227046ac89e11c0e00dc34881fb0bb2076c07c813716860e245904137859a1dd463486d11a021f8c0da93eb09c60ccc1418b19026724344c682070b723702091c087006a016a088c02903fe4d7c1478030806b00c40888087006a3a9482b81e3006b04440188087024600d415f86090095048e08880870246181417041238052362c0184111806238540f18029011a00c470a935e8177004c018404985c600a2018c029010e00c40248133171d01260148087006202ec0238049022246dc4cd82df033d04461368233074208da06ec72f058502ee06e8087006202ec01b82f081bb021c01880bb009209a41c4821c8177312401481ff009201fe302821480972bc41c68b1a806300a40188049010e01fc16b8101009501fe0148049006203740c581971962021c1bd80bb00fe07446818107024a097407a8111005200547338d4b04820d5425c4111832e143c954870c821b00a40a083950cba143c106824107050376518807e81b3165c05ec7bd0aa2298205dc02900fe00c40248087146207847ad80a98c1208a2025c0bd0eb60e8c21840318052012c0808029011a063c014808d194e0124018804b017602a45058c4b0462008e2c98022815300a4024804b017602a40ca8fd5011a00c43048a3916361dd4199845917623a143398023044e007c76b81590daa16844fc8927026e255c154812e804700a4046813f004502a6014804b020228c4018404b8052012c0248087016e0234304805984522d62025c031009228c401fc60d046d008e014904109e600fc011805905ca05fc0ba8ec9009500c6014803101520b7c50a8c49015102de10e838f046d02a60548049042a184c11b40a98052012404680dd042a183c1144049821a02dc02480a9010e2e3c0168046815302dc086804902b604440438b8f008e021c1bd87a900521d1c7b58db301ae))) (q (q (ReplayFast.packedGroup 6 0x14940428529126a03bc00f8ed7006627fc50284e31332233c2fa81090149010e007841100850086007807f0c8e17640cd90f5141a282c50987810efe26640dc8c4b12e607744678335004207a40e1893509f213242fa8903021204e404080a4809b020c84c8e870bcd009e002807f001e000413b81a10da2000c01886a9004e0ae43909407047e019c02085d90c8e0144129809f06a601943ca87a100ae0f3402686810a52122c0f4841113fe0584128404d800a003c026800280af0014081851300a61a04292898b0c2d014e007804d833609c450540418062005c0224027800a00c4022800104ee0684001824f083a094c00b80270d0219fc0208005001e1b440ea83cd0e3e034c2928529122201349998ed6809b01fc007878101de07a420889ff04f2270419a81111809010602c85cf0ea63694026817f0a6a010427f8a4b087603940904027801e001432385d9083a094c12786d1033643d45068a0b0f021dfc4e081b91896077419a81e905de009c27c81d50e3e1baa022c005001e011415c800104ee014c0dd839d0006068411f80310d5200ec22583fd00ae094c1be81a512923584625895912da283462d8df104aa186c1244057800a003c03f80530376000c0d0800104ee011415c94070e4200ec22583fd0da2019c02b8647143e08bc8898a050f421a0446782ba80af001400781a1000209dc01d8031008a0ae402981bb073a000c11f87210d52112c1fe86d100ee0f3402b8773051618f411780692225015e00793332151014e002804500621aa401d80010006040c028800f000a09dc0d082b9047e112c1fe8253013e0df403289491ac21e844ac896d037e37c2028c05b11ad0116002800f0002014c028804704a609dc01d81a1049e06ec03180310d52000c22583fd0b26015c02e81d50e3e034c022863d045e01a612887a10366192a022c593008a16ec7138deb0c01017600285cf00ba1d4c31e865d045e1e2418f8d3a80a3001404180530342000412781bb00c600c4354800300ee0144076806900d618f432e822f0f12036c18f87950f421e8c13e80d50c9608e44a88185091901ae03b8593008a0a2c2dd8553028a292a034c005001e00c40d08001049e014c0dd806304ee00ec03b8003222a0a4c8894063801e01fc002800304ee00ec22583fd0da209e432385d9143e0cec19c822f222627fc50287a10f461a044cc88cf059e149429483e5122203bc27180790bea0444085806a80a7001400780310d52000413b803b07fa06843688003083a094c19382790b26014c0ea871f01a6015c067863d045e316c3d089f90c96255c0c88df080af0014007825304ee00ec1fe81a92226282c31e8959050d014e2e787531b4a013429a84d5087634142314043836e0942018c005011e00060188057008601a4000826701ba026c05188a50096483c2e3807a80030374151804f0542173c06e88a50146026c02980150d9a000428181cf00ea15e46a24043800a010c15c80310bb200ec02b81a10da2000c0318253064e116411281b1045a25241bd838b220a06ec07180a11962041a031c113042628c41334043800a00c402b81a1000a021c4528003008606ac031867304ce35ec8e293dd0afa087a031c005001e01fc2ec86d1064e06e44d18647007602240e187950f421e8c09881351af614a40ea80ef0e3e075a021c323010e22940218a3105d1015e007807f000a00c4249800303421f2c15586410cee015c1ea80dd0bb2180c087899513f226bc35a80fb143e1e040ba816302ce05740f186b70bea070c81e86e312e6094c0698a0b033a099202bc00500620aac00186770bb20c5430181d503c6236c16340318062005c0028031000600ec02b8253064e018c15c80050342001439084590da20b640dd88d9129a109c6a1879504ce22942e7805327fa1972031c0570062229404380630356164c87585ba80af00c4089805700e2229403181c902520c8c04a40318062001415581a10da2000c01d80b304a60c9c05c8513011a0ae43908225011628345058d590372312c6a187010bb602dc3d08976817300141c0408d811a078a05bc00f01f602da045c00f00fe1b4403380d308b238fc04581e50a4214744be80b713fe35640dc85e927d2326205bc00f00fe0384a138486816702dc08980b303da42b43d781b51f6e0bb413540b788de07b4059c7ad04e901fe002827a801f0544002c005001e0402002c0050e3a01fa057d0d502ad02ae00682a7032e03a414b80bd023207e2030c0e9052e29842d283f2802f005c0748060800b0014007860d028502a6051801b055a0a0432e80bd06fd01a645280a301ba021c0344097815e06b2002c00f0202001201fc0dd034636240a44039822602ca002c0050072003c04b80a8800b003c01f8039001e0014054c16b240501fe00784ee800b0014018803900fe003c901837b04de3a9203fc00f0fa100e601c80970026003c03f84ab008e2e5204bc00f1c2a1f4201cc039001e492403fc00501063a1c152800f05ce078a034c123064601ec0e78a4b012d00e60028039010e0374007807f00d2191c2ec812b104227e405b924d1cda05ec14a406980d20012051c469053a067a03fc00f0ee6183403f875b15cd01fe0f191c504cd01a60078031016e208201cc08701ba0a940b4828908ce04fc2f191d51d0e) (ReplayFast.packedGroup 6 0x19c200ec00b0002141c0c38fbb003a032a00dc00b0002003405480a30036007611180ea801b0004002807f001e00240018775002e0fa415c803b001a07541e6801d0bb2191c76b801313fe27e440786d30daa07ac0a589c11332255c33f868104023d1c2fa8521010a0f9405880c7090e24b41088f8b10ba04ba00ec005001a000c004800f000a075430182ab002e00ec15c801d04ee112c1fe825b06f6027c1ce88d70375007600280010016075430182ab002e065c65881cb003a099c005800103a2012c086818e801b0024002800f0016000c3ba801f001a3b5c4fc8c290076008c1298e85004f19cc5d5402380160014004807f001e005c15c81cd0556008633b81ea803f00240058005001e00ec0018017057209dc22583fd04b6027c1ce8f5303750036002803b00060024007800b000a1dd4006850705561ad44fc8c29003e094c7098e84803f002c000811305ba045c11185750381005e002800b003e005c01081d50c060aac0368691255a386a00bc00f000a002c000801f0f760b5400b85d90c8e04ac4ff89c1133200840ea83cf079a180c7a385f5055604040fb80c3120201b402c869101f2082403781f48043002c00f87bb1c65007e0008005001201fc0078003002e093c00f80210046094c2ec86471dae27fc50089f9138226644f08c2912ba0a1401a802703aa0f3c1e68f47002602442fa86d5121e2614064811100be001a013c00f000a002c001801f002e00840118253004e09dc85d816f0555009e007800b000a005c76b89f901ba043c04982aa8047002c11e8e6b004d0086002800900fe003c00f8003002e00ec2ec8ed713fe27e461489570046094c193845900420a145d88e8504ae00d40de815904fe249c6f8812f080a0a32011c00b18920402010c009001e0454707401f8002002c002800f0006005c127801f03aa0f3c01083cd0c060aac0548023004e0d4c01687c90312195c32c8a0d141627046258029024d00b600580050c060aac04b87950b260a9c0308024804f002c00283c50299008e06c800a804300040048005001e007c1e781d50006005c01d802104a60f3430180270f3e1e740118277222a411c0c8864a804f003c22c8017049e1f245d886570cb2283450589c1189600a471b40238016000400281d50c060aac011826680430014005801f03aa05540a681a70c064aa4155819300160364130401f80160b7c068401780121dd400740118de2002e000807f000a003c004801104a60684101814f0eea1b4416a8647003e077c0958337066a138c27489ff140227e40058d5913c202b44ae89890fc60f9429e800f0c8e17640bb8c8a80230004002814f03421b4410182d50022004e002800f00120f3432381de80230004002800f0012004415c818104060b540d086d10eea053c0098277051e013c323812b03be280426e89e1109614d2008c001000a080c00b80210106179c24280108043120c0ad4017800200140098147247a080a009c0050342005c009807f001e0024002825305aa385402a82aa802f00240008005001e004c16a90570556190423981330342053c36881df09ba005c0c0800501ee03fc0dd804f11ce21f42fb86110a62075200bc009001e0004002814f00260b5482b82ab0c82068436881df09ba04cc2398113143635f407e821903d9004e000800504050026000800504890006009800f000a0024013835300060004080827704a6005c323803121ea04ac3e4867f0d0227fc4e08d61000a00840008ca5079a0754004802704a61bc43e5802d04960ae404f8e430e72203c3734031800a009c004800300020404010827704a6005c3b987a9005a027c029867f0d020314002800f004e002413b8253002e191c00086f10f9600ec193822f18b6092c4ff8d611c850026002800f0012009c00b86470bb20004080804b0042229403981c703a20f3401880c30bea26644ff811d07ee3a4425e82d1063632c47a080f08063074400080730096049415e8cb101e22cac23481aa8013000408080050002008404e87a90ee600fc01d88a5013232c40098003004e094c00b8107001203d410d8e6b258a1062013c005004e00c40ea803300020304017810080670014344403180023d4c080402f800a016c0c5830f0091009e0028001007a075401c8688802f0004080802f004e000416083950736143c28680f50e0a0f441c187090002461c16a8017258a0a6c24482f8805f001404780278002040416c8021800a0aac1c081e3194a000600980008013003c452804b03a2041c07180f5220a03c44a4831b189633c42614001800a003c03f804507aa000413b81a10da2000c01381bb0082008415c8721280e08fc1ce85d90c8e019c018800908a20894021848b090e14a401780e71ac5002603f800f0da21c842ec86470062019c1ce823f280e00cc021848b090e125429488fd130600bc3408a0d141606e44b981c3023602d409b80090a7900ce03f800f280e1b4422a83a50a5214944ff8a05091625ec6ac81b9082206dc066816d0c1602d40bc81368063306c3d08a0d141635644b980f30df5008600280410062009c022800103421f2c002800f049e06ec1ea82770da2000c2ec864704ce0134129804706a60084340867f0066034c3d1822b0f9206243718a0d133235840824033801e01fc32380430bb2)) (q (ReplayFast.packedGroup 4 0xe7412a82350d85004e00480050002002c3dd91f3002e0ae448082770612016c8d081571d36005422185050b56153c251904b12e206bc1b780d7023d0036004800f00160014001877505aa0aac320803b002e0ae40038253108209dc2ec850704e614dc2ad86731c36433c1ac4007849a002a001c00100fe002c002800f00121dd400b83e90572000c00683d5003607540cb801f003a0aac0108253079a004c2ec86471dae07ac36986d513fe28044fc867f0d0204044cc89e1185225740b285f5050a02441f288ff130a031c0f880070a6e22dc1084021800a0004005801f003a0aac00b801b032e040409e802e803f0004005800d002e007c05480aa803f001403e801b801201fc00780050016006c00180170572009c0f5401d800a0024007807f0006005c01082b880370014004800f001a005c15c801b04ee007400f84430046027c12d83f700520b4c9598297053e1974012402980161efc005800120e60a7471880bf0ee2037c2a586d90259008e002800b08f20f1416985050f7a170c0b9401f800200140058009001e005c15c830907d20adc3ca92a903ce0fdc31a401d8002003c005800500fe002400b82b9003609dc184800d00061dd41f482ab0d6a27fc5008a05123e27844678d3d1a661e543cf8f67043600741a9809f0606) (ReplayFast.packedGroup 3 0x58001002e000c0068011255a0014825802b0a0a065a002c00f0012002c00280010006001c4808277002e0ae40088443001a11f404f825b07ee120423f87bb05aa12bc123876b07e6097c00c40118002002c0018007120200343dd80ae800f000c0068007006e002c0068003002e0374051846d05220abc70c8e28801b002400780050016000c00b82b900760034008890104ee483450288cf014e09341294011800a01f2006c0010016003c0028009002200ec00188570eea005c1f482b9001a240413b920d07fa46d45008a0513c2233c69980a70b5a162412980130376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h50 h58 h59 h64 h107 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2909,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z858 50),Z3877,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1487,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3964,Z1000,Z1000⟩,Z1576,Z2398⟩,⟨⟨Z521,Z3445,Z521,Z521⟩,⟨Z1172,Z4048,Z1172,Z1172⟩,Z1775,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3658,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4166,Z1378,Z1378⟩,Z1958,(R u50 Z2771 50)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z35,Z35⟩,⟨Z903,Z3903,Z903,Z903⟩,Z1511,Z2297⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3308,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3984,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1610 u64 64),Z2424⟩,⟨⟨(R Z577 u108 108),Z3512,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1204,Z4071,Z1204,Z1204⟩,Z1829,(R u50 Z2651 50)⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1394,(R u71 Z1999 71),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3182 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3923,Z937,Z937⟩,Z1533,Z2332⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3325,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1638,Z2471⟩,⟨⟨Z610,Z3568,Z610,Z610⟩,⟨Z1271,Z4094,Z1271,Z1271⟩,Z1879,Z2667⟩,⟨⟨Z763,Z3778,Z763,Z763⟩,Z1414,Z2039,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z3944,Z977,Z977⟩,Z1553,Z2363⟩,⟨⟨(R Z473 u106 106),Z3378,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1129 7),Z4028,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u50 Z1699 50),(R u50 Z2548 50)⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1327,Z4137,Z1327,Z1327⟩,(R u6 Z1921 6),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z800 1),Z3829,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1453,(R u57 Z2083 57),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3881,Z872,Z872⟩,Z1492,(R u44 (R u42 Z2237 42) 44)⟩,⟨⟨(R u71 Z302 71),Z3296,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3972,Z1004,Z1004⟩,Z1582,Z2410⟩,⟨⟨(R u44 Z540 44),Z3470,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1181,Z4054,Z1181,Z1181⟩,(R u107 Z1783 107),Z2630⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1382,(R u7 Z1968 7),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3907,Z913,Z913⟩,Z1516,Z2301⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3312,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3988,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1615,Z2435⟩,⟨⟨Z583,Z3521,Z583,Z583⟩,⟨Z1213,Z4076,Z1213,Z1213⟩,Z1844,Z2655⟩,⟨⟨(R u71 Z730 71),Z3754,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1402,(R u71 Z2004 71),(R u117 Z2833 117)⟩⟩,⟨⟨⟨Z163,(R u122 Z3196 122),Z163,Z163⟩,⟨Z947,Z3931,Z947,Z947⟩,Z1537,(R u42 Z2336 42)⟩,⟨⟨(R u42 Z431 42),Z3333,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1647 1),(R Z2484 u108 108)⟩,⟨⟨Z618,Z3574,Z618,Z618⟩,⟨Z1283,Z4100,Z1283,Z1283⟩,(R u117 Z1884 117),Z2681⟩,⟨⟨Z775,Z3784,Z775,Z775⟩,Z1418,Z2048,Z2857⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3237 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,Z3948,Z982,Z982⟩,Z1562,(R Z2376 u106 106)⟩,⟨⟨Z486,Z3385,Z486,Z486⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3614,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),Z4143,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1926,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3837,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u42 Z2122 42),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3885,Z892,Z892⟩,Z1497,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z310 71),Z3300,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1034 117),Z3976,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1586,(R u107 Z2414 107)⟩,⟨⟨Z559,Z3491,Z559,Z559⟩,⟨Z1189,Z4060,Z1189,Z1189⟩,Z1795,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3691,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1386,(R u7 Z1976 7),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3911,Z924,Z924⟩,Z1520,Z2317⟩,⟨⟨(R u1 Z373 1),Z3316,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3992,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,(R u44 Z2442 44)⟩,⟨⟨Z590,Z3546,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4082,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),(R u50 Z2659 50)⟩,⟨⟨Z743,Z3759,Z743,Z743⟩,Z1406,Z2019,Z2837⟩⟩,⟨⟨⟨Z189,(R u122 Z3203 122),Z189,Z189⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1541,(R u42 Z2342 42)⟩,⟨⟨(R u42 Z440 42),Z3341,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1113 7),Z4016,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3581,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4107,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u117 Z1892 117),Z2691⟩,⟨⟨Z784,Z3792,Z784,Z784⟩,Z1426,Z2059,Z2872⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3952,Z987,Z987⟩,Z1566,(R Z2381 u106 106)⟩,⟨⟨(R u107 Z504 107),Z3403,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1744 u106 106) u114 114),Z2594⟩,⟨⟨(R u70 Z664 70),Z3619,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4154,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3854,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R u44 (R u42 Z2130 42) 44),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u114 114),Z3899,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1505,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3304,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1595,(R u107 Z2419 107)⟩,⟨⟨Z570,Z3505,Z570,Z570⟩,⟨Z1196,Z4064,Z1196,Z1196⟩,(R u44 Z1808 44),Z2647⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1390,(R u71 Z1991 71),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3915,Z929,Z929⟩,Z1529,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z391,Z3320,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4000,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,Z2464⟩,⟨⟨(R Z601 u5 5),Z3559,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4088,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1857,(R u50 Z2663 50)⟩,⟨⟨Z755,Z3763,Z755,Z755⟩,Z1410,Z2033,Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3225,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3939,Z972,Z972⟩,Z1547,(R u42 Z2348 42)⟩,⟨⟨Z453,Z3372,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4020,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u122 Z1315 122),Z4112,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1909 6),(R Z2695 u114 114)⟩,⟨⟨Z790,Z3825,Z790,Z790⟩,Z1440,(R u57 (R u42 Z2070 42) 57),Z2882⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3261 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3956,Z992,Z992⟩,Z1571,Z2386⟩,⟨⟨Z512,Z3427,Z512,Z512⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1752,Z2613⟩,⟨⟨(R u70 Z673 70),Z3644,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4162,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u50 Z2766 50)⟩,⟨⟨Z847,Z3873,Z847,Z847⟩,Z1482,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2910,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u50 Z860 50),Z3878,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1488,(R u44 (R u42 Z2234 42) 44)⟩,⟨⟨(R u7 Z297 7),Z3293,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3967,Z1001,Z1001⟩,Z1578,(R Z2404 u43 43)⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨Z1174,Z4049,Z1174,Z1174⟩,(R u107 Z1777 107),(R Z2619 u59 59)⟩,⟨⟨Z682,Z3661,Z682,Z682⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u7 Z1962 7),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3089 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3904,Z905,Z905⟩,Z1512,Z2298⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3309,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3985,Z1057,Z1057⟩,(R Z1611 u64 64),(R u107 Z2425 107)⟩,⟨⟨(R Z578 u108 108),Z3515,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1207,Z4073,Z1207,Z1207⟩,Z1831,Z2652⟩,⟨⟨(R u71 Z726 71),Z3737,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,(R u71 Z2000 71),Z2824⟩⟩,⟨⟨⟨Z141,(R Z3183 u58 58),Z141,Z141⟩,⟨Z939,Z3924,Z939,Z939⟩,Z1534,Z2333⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1639,Z2476⟩,⟨⟨Z612,Z3569,Z612,Z612⟩,⟨Z1274,Z4096,Z1274,Z1274⟩,Z1880,Z2678⟩,⟨⟨Z769,Z3780,Z769,Z769⟩,Z1415,Z2042,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3234 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3945,Z978,Z978⟩,Z1555,Z2365⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 (R u42 Z1701 42) 50),(R u50 Z2553 50)⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,(R u6 Z1923 6),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1454,(R u44 (R u42 Z2118 42) 44),Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3882,Z873,Z873⟩,Z1493,(R u44 (R u42 Z2238 42) 44)⟩,⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3973,Z1006,Z1006⟩,Z1583,Z2411⟩,⟨⟨(R u44 Z543 44),Z3472,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1184,Z4055,Z1184,Z1184⟩,Z1784,Z2639⟩,⟨⟨(R u7 Z695 7),Z3674,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R u7 Z1971 7),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3103 u108 108) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3908,Z916,Z916⟩,Z1517,Z2304⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3313,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3989,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1616,Z2437⟩,⟨⟨Z584,Z3522,Z584,Z584⟩,⟨(R u57 Z1220 57),Z4077,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1846 u108 108),Z2656⟩,⟨⟨(R u71 Z732 71),Z3756,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,Z2005,(R u117 Z2834 117)⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨Z949,Z3932,Z949,Z949⟩,Z1538,Z2337⟩,⟨⟨Z433,Z3335,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1649 1),Z2485⟩,⟨⟨Z619,Z3575,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4101,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u117 Z1886 117),Z2682⟩,⟨⟨Z777,Z3786,Z777,Z777⟩,Z1419,Z2049,Z2859⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3245,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z3949,Z983,Z983⟩,Z1563,(R Z2377 u106 106)⟩,⟨⟨(R Z496 u43 43),Z3386,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3615,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1347 u59 59),Z4144,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1468,(R u42 Z2124 42),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z894 u114 114),Z3886,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1499,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z311 71),Z3301,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3977,Z1035,Z1035⟩,Z1587,(R u107 Z2415 107)⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1387,(R u7 Z1977 7),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3912,Z925,Z925⟩,Z1522,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3997,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,(R u44 Z2448 44)⟩,⟨⟨Z593,Z3547,Z593,Z593⟩,⟨(R u57 Z1229 57),Z4084,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1850 u108 108),(R u50 Z2660 50)⟩,⟨⟨Z745,Z3760,Z745,Z745⟩,Z1407,Z2023,Z2838⟩⟩,⟨⟨⟨Z190,Z3204,Z190,Z190⟩,⟨Z956,Z3936,Z956,Z956⟩,Z1543,Z2343⟩,⟨⟨Z442,Z3351,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4017,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4109,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u117 Z1895 117),Z2692⟩,⟨⟨Z786,Z3817,Z786,Z786⟩,Z1427,Z2060,Z2875⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3953,Z989,Z989⟩,Z1567,Z2382⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1745 u106 106) u114 114),Z2595⟩,⟨⟨(R u70 Z667 70),Z3620,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4155,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2132 42) 44),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3900,Z898,Z898⟩,Z1508,Z2283⟩,⟨⟨Z315,Z3305,Z315,Z315⟩,⟨(R u117 Z1043 117),Z3981,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1601,(R u107 Z2420 107)⟩,⟨⟨Z574,Z3508,Z574,Z574⟩,⟨Z1198,Z4065,Z1198,Z1198⟩,(R u44 Z1810 44),(R u50 Z2648 50)⟩,⟨⟨(R u71 Z717 71),Z3713,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1391,(R u71 Z1993 71),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3179 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3916,Z931,Z931⟩,Z1530,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1635,Z2465⟩,⟨⟨(R Z602 u5 5),Z3563,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4089,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,Z2664⟩,⟨⟨Z758,Z3764,Z758,Z758⟩,Z1411,Z2034,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3227,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3940,Z973,Z973⟩,Z1549,Z2357⟩,⟨⟨Z459,Z3373,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),(R u50 Z2542 50)⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1316 u89 89),Z4132,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1912 6),(R Z2696 u114 114)⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,Z1450,(R u57 (R u42 Z2072 42) 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3262 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3961,Z996,Z996⟩,Z1572,Z2390⟩,⟨⟨(R u107 Z513 107),Z3432,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1758,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨(R u50 Z849 50),Z3874,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1484,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z863 50),Z3879,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1490,(R u44 (R u42 Z2235 42) 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3294,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3968,Z1002,Z1002⟩,Z1579,(R Z2407 u43 43)⟩,⟨⟨(R u44 Z531 44),Z3456,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1176,Z4050,Z1176,Z1176⟩,Z1778,Z2626⟩,⟨⟨Z686,Z3663,Z686,Z686⟩,Z1380,(R u7 Z1965 7),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3091 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3905,Z907,Z907⟩,Z1513,Z2299⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3310,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3986,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),(R u107 Z2427 107)⟩,⟨⟨(R Z579 u108 108),Z3517,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1210,Z4074,Z1210,Z1210⟩,Z1832,Z2653⟩,⟨⟨(R u71 Z727 71),Z3739,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1398,(R u71 Z2002 71),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z161,(R (R Z3184 u58 58) u64 64),Z161,Z161⟩,⟨Z942,Z3927,Z942,Z942⟩,Z1535,(R u42 Z2334 42)⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1640,(R Z2482 u108 108)⟩,⟨⟨Z613,Z3570,Z613,Z613⟩,⟨Z1277,Z4098,Z1277,Z1277⟩,(R u117 Z1881 117),Z2679⟩,⟨⟨Z771,Z3782,Z771,Z771⟩,Z1416,Z2043,Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3235 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3946,Z979,Z979⟩,Z1558,Z2369⟩,⟨⟨Z477,Z3382,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u50 Z1705 50),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1344 u59 59),Z4139,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u44 (R u42 Z2119 42) 44),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3883,Z876,Z876⟩,Z1494,(R u44 (R u42 Z2239 42) 44)⟩,⟨⟨(R u71 Z308 71),Z3298,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3974,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1584,Z2412⟩,⟨⟨Z548,Z3488,Z548,Z548⟩,⟨Z1186,Z4057,Z1186,Z1186⟩,(R u107 Z1786 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1384,(R u7 Z1973 7),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1518,Z2306⟩,⟨⟨Z368,Z3314,Z368,Z368⟩,⟨(R u6 Z1069 6),Z3990,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,Z2439⟩,⟨⟨Z586,Z3524,Z586,Z586⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1847 u108 108),Z2657⟩,⟨⟨Z735,Z3757,Z735,Z735⟩,Z1404,Z2011,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z187,(R u122 Z3201 122),Z187,Z187⟩,⟨Z950,Z3933,Z950,Z950⟩,Z1539,Z2339⟩,⟨⟨(R u42 Z434 42),Z3337,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,(R u1 Z1653 1),(R Z2486 u108 108)⟩,⟨⟨Z622,Z3577,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4104,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,Z2683⟩,⟨⟨Z778,Z3787,Z778,Z778⟩,Z1420,Z2051,Z2863⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3246,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3950,Z984,Z984⟩,Z1564,(R Z2378 u106 106)⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u114 114),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z656,Z3616,Z656,Z656⟩,⟨(R Z1348 u59 59),Z4145,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1938 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3840,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2126 42),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u114 114),Z3897,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1500,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z312 71),Z3302,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1037 117),Z3978,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1589,Z2416⟩,⟨⟨Z564,Z3500,Z564,Z564⟩,⟨Z1191,Z4062,Z1191,Z1191⟩,Z1800,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1388,(R u7 Z1978 7),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3913,Z926,Z926⟩,Z1523,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3998,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2450⟩,⟨⟨Z596,Z3550,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4086,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1851 u108 108),(R u50 Z2661 50)⟩,⟨⟨Z749,Z3761,Z749,Z749⟩,Z1408,Z2025,Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3208 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z3937,Z958,Z958⟩,Z1544,Z2345⟩,⟨⟨Z448,Z3352,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z630 u69 69),Z3585,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z4110,Z1312,Z1312⟩,(R Z1900 u69 69),Z2693⟩,⟨⟨Z787,Z3823,Z787,Z787⟩,Z1428,Z2061,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3954,Z990,Z990⟩,Z1569,Z2384⟩,⟨⟨(R u107 Z507 107),Z3424,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2601⟩,⟨⟨(R u70 Z668 70),Z3623,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4156,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u50 Z2764 50)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1480 u89 89) u125 125),(R (R u42 Z2142 42) u58 58),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3901,Z900,Z900⟩,Z1509,Z2289⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3306,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1045 117),Z3982,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1608,(R u107 Z2421 107)⟩,⟨⟨(R Z575 u108 108),Z3509,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1200,Z4068,Z1200,Z1200⟩,Z1822,(R u50 Z2649 50)⟩,⟨⟨(R u71 Z720 71),Z3727,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,(R u71 Z1994 71),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3180 u58 58) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3921,Z933,Z933⟩,Z1531,Z2329⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1636,Z2469⟩,⟨⟨Z607,Z3564,Z607,Z607⟩,⟨Z1237,Z4090,Z1237,Z1237⟩,(R (R Z1875 u5 5) u53 53),Z2665⟩,⟨⟨Z760,Z3775,Z760,Z760⟩,Z1412,Z2035,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3231,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z974,Z3942,Z974,Z974⟩,Z1550,Z2358⟩,⟨⟨(R Z469 u106 106),Z3375,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1126 7),Z4024,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,(R u50 Z2545 50)⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,(R u6 Z1915 6),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1451,(R u57 (R u42 Z2074 42) 57),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3263 u123 123) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1573,Z2392⟩,⟨⟨(R u107 Z516 107),Z3441,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,(R Z1768 u43 43),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1376,Z4164,Z1376,Z1376⟩,(R u70 Z1951 70),Z2768⟩,⟨⟨(R u50 Z854 50),Z3875,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1485,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3880,Z866,Z866⟩,Z1491,(R u44 (R u42 Z2236 42) 44)⟩,⟨⟨(R u71 Z301 71),Z3295,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3971,Z1003,Z1003⟩,Z1581,(R u107 Z2409 107)⟩,⟨⟨(R u44 Z534 44),Z3458,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1178,Z4051,Z1178,Z1178⟩,(R u107 Z1780 107),Z2627⟩,⟨⟨(R u7 Z688 7),Z3665,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,(R u7 Z1967 7),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3906,Z911,Z911⟩,Z1514,Z2300⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3311,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3987,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),Z2432⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨Z1212,Z4075,Z1212,Z1212⟩,Z1835,Z2654⟩,⟨⟨(R u71 Z729 71),Z3752,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1400,(R u71 Z2003 71),(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z162,(R u122 Z3195 122),Z162,Z162⟩,⟨Z945,Z3928,Z945,Z945⟩,Z1536,(R u42 Z2335 42)⟩,⟨⟨(R u42 Z428 42),Z3331,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1644 1),(R Z2483 u108 108)⟩,⟨⟨Z616,Z3572,Z616,Z616⟩,⟨Z1280,Z4099,Z1280,Z1280⟩,Z1883,Z2680⟩,⟨⟨Z772,Z3783,Z772,Z772⟩,Z1417,Z2045,Z2850⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3236 u59 59) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3947,Z981,Z981⟩,Z1561,Z2371⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u50 (R u42 Z1707 42) 50),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1345 u59 59),Z4141,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R u44 (R u42 Z2121 42) 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3884,Z882,Z882⟩,Z1496,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z309 71),Z3299,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3975,Z1032,Z1032⟩,Z1585,(R u107 Z2413 107)⟩,⟨⟨Z554,Z3489,Z554,Z554⟩,⟨Z1187,Z4059,Z1187,Z1187⟩,(R u107 Z1789 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3690,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1385,(R u7 Z1974 7),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3910,Z921,Z921⟩,Z1519,Z2311⟩,⟨⟨(R u1 Z370 1),Z3315,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3991,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1624,(R u44 Z2440 44)⟩,⟨⟨Z587,Z3545,Z587,Z587⟩,⟨(R u57 Z1225 57),Z4081,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,(R u50 Z2658 50)⟩,⟨⟨Z739,Z3758,Z739,Z739⟩,Z1405,Z2017,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z188,(R u122 Z3202 122),Z188,Z188⟩,⟨Z951,Z3934,Z951,Z951⟩,Z1540,(R u42 Z2341 42)⟩,⟨⟨(R u42 Z437 42),Z3339,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R u1 Z1655 1),(R Z2487 u108 108)⟩,⟨⟨Z625,Z3579,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4105,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u117 Z1890 117),Z2690⟩,⟨⟨Z781,Z3789,Z781,Z781⟩,Z1421,Z2054,Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3247,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3951,Z986,Z986⟩,Z1565,(R Z2380 u106 106)⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R u71 Z1150 71),Z4035,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1743 u106 106) u114 114),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3617,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u70 Z1940 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3841,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1477 u89 89) u125 125),(R u44 (R u42 Z2128 42) 44),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u114 114),Z3898,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1502,(R u44 (R Z2248 u43 43) 44)⟩,⟨⟨(R u71 Z313 71),Z3303,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1039 117),Z3979,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1590,Z2418⟩,⟨⟨Z567,Z3501,Z567,Z567⟩,⟨Z1194,Z4063,Z1194,Z1194⟩,(R u44 Z1804 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3708,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,(R u71 Z1988 71),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3914,Z928,Z928⟩,Z1528,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3999,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,(R Z2459 u64 64)⟩,⟨⟨Z599,Z3557,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4087,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,(R u50 Z2662 50)⟩,⟨⟨Z751,Z3762,Z751,Z751⟩,Z1409,Z2028,Z2840⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z964,Z3938,Z964,Z964⟩,Z1546,(R u42 Z2346 42)⟩,⟨⟨Z450,Z3353,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨(R u122 Z1313 122),Z4111,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1905,(R Z2694 u114 114)⟩,⟨⟨Z789,Z3824,Z789,Z789⟩,Z1434,Z2062,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3260 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3955,Z991,Z991⟩,Z1570,Z2385⟩,⟨⟨(R u107 Z510 107),Z3425,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,Z2607⟩,⟨⟨(R u70 Z670 70),Z3642,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R u50 Z2765 50)⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,Z1481,(R u107 Z2214 107),Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u44 Z3072 44),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3902,Z902,Z902⟩,Z1510,Z2292⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3307,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1048 117),Z3983,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1609 u64 64),Z2422⟩,⟨⟨(R Z576 u108 108),Z3510,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1202,Z4069,Z1202,Z1202⟩,Z1828,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1393,(R u71 Z1997 71),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3922,Z935,Z935⟩,Z1532,(R u42 Z2330 42)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1637,Z2470⟩,⟨⟨Z609,Z3566,Z609,Z609⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,(R (R Z1876 u5 5) u53 53),Z2666⟩,⟨⟨Z761,Z3776,Z761,Z761⟩,Z1413,Z2038,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3232 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z975,Z3943,Z975,Z975⟩,Z1552,Z2359⟩,⟨⟨(R Z472 u106 106),Z3376,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1127 7),Z4026,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 Z1696 50),(R u50 Z2547 50)⟩,⟨⟨(R u6 Z642 6),Z3598,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1324,Z4136,Z1324,Z1324⟩,(R u6 Z1920 6),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1452,(R u57 Z2081 57),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3291,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3963,Z999,Z999⟩,Z1575,Z2396⟩,⟨⟨(R u107 Z519 107),Z3443,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1170,Z4047,Z1170,Z1170⟩,(R u107 Z1774 107),Z2617⟩,⟨⟨(R u70 Z677 70),Z3654,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4165,Z1377,Z1377⟩,Z1952,(R u50 Z2770 50)⟩,⟨⟨Z856,Z3876,Z856,Z856⟩,Z1486,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)

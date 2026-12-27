import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 56630687883331) (lf 129757741613220)) (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 8389501029)) (node (node (lf 101715094462613) (lf 3539313) (lf 101715094462613) (lf 101715094462613)) (lf 105565532782744) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 2214846489) (lf 16644087928) (lf 2214846489) (lf 2214846489)) (lf 106115691421881) (lf 6241820701) (lf 3195139))) (node (node (node (lf 1351813) (lf 3457325) (lf 1351813) (lf 1351813)) (node (lf 58827026554915) (lf 116559507521576) (lf 58827026554915) (lf 58827026554915)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 139653278580836) (lf 106114751766697) (lf 106114751766697)) (lf 14832738501) (lf 1135037413930598572)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 4362575917) (lf 119311441649815) (lf 8523849851)) (node (node (lf 6644080675) (lf 13422362631) (lf 6644080675) (lf 6644080675)) (lf 1597507) (lf 1135028616763637916) (lf 3227913))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 15704342582) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 1117020816129196200)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 13893198023) (lf 61030076833839)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 1117012018962530504) (lf 1711436585126035516)) (node (node (lf 125355869642884) (lf 16912449543) (lf 125355869642884) (lf 125355869642884)) (lf 55530236715075) (lf 12913288354633530064926) (lf 3522835))) (node (node (node (lf 1679493) (lf 3522881) (lf 1679493) (lf 1679493)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 131407411765419)) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 5839167571) (lf 1144045712696787118)) (node (node (lf 4228128799) (lf 12885991488) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 14765744282) (lf 141304358887615)) (node (node (lf 126455515504774) (lf 14362001425) (lf 126455515504774) (lf 126455515504774)) (lf 125908377182403) (lf 59930162520101) (lf 3244315)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 116558433779736) (lf 101716168319113) (lf 101716168319113)) (lf 98531217821735768159698950) (lf 56631493189671)) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 138552827412566) (lf 3288719405) (lf 3288719405)) (lf 7315529805) (lf 8389500973)) (node (node (lf 119309428007063) (lf 3473779) (lf 119309428007063) (lf 119309428007063)) (lf 1564861) (lf 121510599237781) (lf 25233924152)) (node (node (lf 4362346525) (lf 17046741118) (lf 4362346525) (lf 4362346525)) (lf 141300197744801) (lf 68725718556701) (lf 3260675))) (node (node (node (lf 188423) (lf 3244337) (lf 188423) (lf 188423)) (node (lf 15772000427) (lf 126455112319016) (lf 15772000427) (lf 15772000427)) (lf 1646665) (lf 128108608659657)) (node (node (lf 10109185061857406386195) (lf 3490135) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 864788446778294416) (lf 139653412798566) (lf 864788446778294416) (lf 864788446778294416)) (lf 1695823) (lf 1957999)) (node (node (lf 1270064574955216914) (lf 3342715) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 68723839311901) (lf 118761685827734) (lf 8523833435)) (node (node (lf 2751766563) (lf 14362001415) (lf 2751766563) (lf 2751766563)) (lf 6644342851) (lf 1040475) (lf 3244301))) (node (node (node (lf 237585) (lf 3195197) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 109964048269376) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 67627415085163)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 1712209) (lf 69826438291503)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 69823350956079) (lf 1117012018828214424) (lf 139104127525053)) (node (node (lf 30239724216359) (lf 10200743953) (lf 30239724216359) (lf 30239724216359)) (lf 46734412161093) (lf 6241787937) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 117658348609670) (lf 3506539) (lf 117658348609670) (lf 117658348609670)) (lf 8120705081) (lf 6107619411) (lf 7449747505)) (node (node (lf 253975) (lf 14228168788) (lf 253975) (lf 253975)) (lf 1581121) (lf 1810525) (lf 140754603065534)) (node (node (lf 26940786663433) (lf 15301640209) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 1603340847750594596) (lf 3178785)))) (node (node (node (node (lf 13020217476) (lf 3457321) (lf 13020217476) (lf 13020217476)) (node (lf 6789194545579406164104) (lf 126454038577176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 13208364209366475784230)) (node (node (lf 270353) (lf 3391821) (lf 270353) (lf 270353)) (node (lf 35737416605737) (lf 128657491050586) (lf 35737416605737) (lf 35737416605737)) (lf 100344827939109294114947140) (lf 139104127639781)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 1548443) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 106113677910173) (lf 10200743943) (lf 106113677910173) (lf 106113677910173)) (lf 141300197695649) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154308) (lf 128108608430249)) (node (node (lf 1946329107) (lf 3440987) (lf 1946329107) (lf 1946329107)) (node (lf 4093943829) (lf 138555109113976) (lf 4093943829) (lf 4093943829)) (lf 7449747535) (lf 7449960495)) (node (node (lf 14698143899) (lf 3441021) (lf 14698143899) (lf 14698143899)) (lf 12953559213) (lf 119311441764505) (lf 68727732019293)) (node (node (lf 3020234789) (lf 15301640199) (lf 3020234789) (lf 3020234789)) (lf 6644392003) (lf 712735) (lf 3162383))) (node (node (node (lf 630813) (lf 3211583) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 125357211287616) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 109412288176133265261609002)) (node (node (lf 47830836387863) (lf 3506533) (lf 47830836387863) (lf 47830836387863)) (lf 4362543159) (lf 5436448841) (lf 131407411994799)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 11732417495893667069982) (lf 8255152219) (lf 1153060608667254972)) (node (node (lf 56628003266595) (lf 442385) (lf 56628003266595) (lf 56628003266595)) (lf 97926090784102505085681668) (lf 6778806339) (lf 3375385))) (node (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 8389501035)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (lf 35737953443865) (lf 6107586579) (lf 1657385143260282928)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 35738356162593) (lf 6241869853) (lf 141304358969537)) (node (node (lf 10920724719606218145828) (lf 15704342545) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670172896167501956) (lf 130307766132933) (lf 3359011)))) (node (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 139648178307096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 131407277777095)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 126459138850916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906480331) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819194011) (lf 1761367) (lf 140754200363192)) (node (node (lf 864779649745649808) (lf 442375) (lf 864779649745649808) (lf 864779649745649808)) (lf 9445602264933595545760) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 14362001462) (lf 4094042157) (lf 4094042157)) (lf 1477224663142137864) (lf 136904835670185)) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (lf 169328549068820) (lf 909391) (lf 8523735119)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 16980091037) (lf 136903762026697) (lf 1711436586065690716)) (node (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 8523571287) (lf 3293455))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 109412288176132714901618730)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 12953575599) (lf 104576584816600607743361050) (lf 8523833455)) (node (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 6913024035) (lf 3490073))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288604825) (lf 46734814781461) (lf 1007715)) (node (node (lf 855771900802187414) (lf 15436128358) (lf 855771900802187414) (lf 855771900802187414)) (lf 11806208975238779568160) (lf 68725718605901) (lf 141304291852480)) (node (node (lf 97318121824421) (lf 16912449553) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 129757943210180) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 10200989720) (lf 128104984289447) (lf 128104984289447)) (lf 56630687948871) (lf 1892455)) (node (node (lf 1695879) (lf 3490121) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 7315693645)) (node (node (lf 119307817394327) (lf 3359091) (lf 119307817394327) (lf 119307817394327)) (lf 136352328261800) (lf 12544200348022960848916) (lf 3080313)) (node (node (lf 4362346527) (lf 16912449541) (lf 4362346527) (lf 4362346527)) (lf 141300197744829) (lf 8389369933) (lf 3219847))) (node (node (node (lf 1613957) (lf 3440943) (lf 1613957) (lf 1613957)) (node (lf 1342097980676988962) (lf 117659019165736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8486466154191170060422) (lf 127558852591782)) (node (node (lf 5570207763) (lf 3408215) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 128658296356966) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 50029725442067) (lf 3195259) (lf 50029725442067) (lf 50029725442067)) (lf 4362575901) (lf 14497276102) (lf 8389615723)) (node (node (lf 2886000675) (lf 13422878792) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 1135028616360984732) (lf 3326217))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 16643981366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668906181) (lf 1117020815994978472)) (node (node (lf 85772108734596) (lf 3490145) (lf 85772108734596) (lf 85772108734596)) (lf 11437260579666835849238) (lf 16040714443) (lf 69826438324303)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (lf 35738356211759) (lf 977398781112287384) (lf 141304224653533)) (node (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 761937) (lf 3178773))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 113813212455107) (lf 130857723322570)) (node (node (lf 86871620378758) (lf 3391851) (lf 86871620378758) (lf 86871620378758)) (lf 66524279136281) (lf 6107603027) (lf 1144045712428351662)) (node (node (lf 270367) (lf 13422362629) (lf 270367) (lf 270367)) (lf 17114325167) (lf 120960977551514) (lf 17181958382)) (node (node (lf 1384489) (lf 14362484822) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 55531981545509) (lf 3277083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (lf 113812943986883) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 3244363) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622121) (lf 139652339056726) (lf 35737416622121) (lf 35737416622121)) (lf 6241755205) (lf 68726792429645)) (node (node (lf 101715631349909) (lf 3506547) (lf 101715631349909) (lf 101715631349909)) (lf 12819341483) (lf 119311307415701) (lf 25233924152)) (node (node (lf 4362346521) (lf 1187847) (lf 4362346521) (lf 4362346521)) (lf 141300197728441) (lf 105181121517887267174711324) (lf 3293443))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 128654135607336) (lf 15772016811) (lf 15772016811)) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (node (lf 4094107685) (lf 136355146301546) (lf 4094107685) (lf 4094107685)) (lf 5436465227) (lf 7449960551)) (node (node (lf 10671595675) (lf 3375485) (lf 10671595675) (lf 10671595675)) (lf 8389107757) (lf 14430027926) (lf 8255266907)) (node (node (lf 55528088969251) (lf 14362402902) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 745503) (lf 3260685))) (node (node (node (lf 368657) (lf 3277117) (lf 368657) (lf 368657)) (node (lf 15906218155) (lf 116561118134336) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 67627280850987)) (node (node (lf 30238247673875) (lf 3391845) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 5436465225) (lf 110621361574202983892762670)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 69823350956063) (lf 1794139) (lf 140754468831452)) (node (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 55530505183301) (lf 193520221159456) (lf 3211543))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 5839151171) (lf 7315529777)) (node (node (lf 516127) (lf 14362001413) (lf 516127) (lf 516127)) (lf 35738356260913) (lf 6241869909) (lf 17114710206)) (node (node (lf 26940786647049) (lf 15302008932) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 1603336999258325028) (lf 3211553)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 1612345298024710182)) (node (node (lf 401425) (lf 3162451) (lf 401425) (lf 401425)) (node (lf 3288703017) (lf 136354072559706) (lf 3288703017) (lf 3288703017)) (lf 14027432139) (lf 130307900350669)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 12684976283) (lf 120960776315028) (lf 141303956054201)) (node (node (lf 106113677910169) (lf 10201653272) (lf 106113677910169) (lf 106113677910169)) (lf 141300197630113) (lf 139103053766861) (lf 3449251))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 12885426230) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 46731190509587) (lf 3490139) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387141674337337364) (lf 139654620758136) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 647243) (lf 8523735143)) (node (node (lf 119857371906203) (lf 3473789) (lf 119857371906203) (lf 119857371906203)) (lf 12953559197) (lf 136903762043081) (lf 68727732019261)) (node (node (lf 55528357437477) (lf 15301927012) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 1040463) (lf 3211535))) (node (node (node (lf 630829) (lf 3277119) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 126456722931776) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 109411845445267746617638954)) (node (node (lf 47832447000599) (lf 3539301) (lf 47832447000599) (lf 47832447000599)) (lf 3825655849) (lf 5436448841) (lf 140203773485263)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 11732696719620923899934) (lf 51133398278219) (lf 139104060407996)) (node (node (lf 56628540137507) (lf 1187894) (lf 56628540137507) (lf 56628540137507)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3408153))) (node (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 7315742797)) (node (node (lf 18143619751945) (lf 3342703) (lf 18143619751945) (lf 18143619751945)) (lf 66524816023593) (lf 102157552558725185994768402) (lf 1657385143260282928)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 35738222010417) (lf 51133398294605) (lf 141304224751809)) (node (node (lf 10920724715757726105608) (lf 15704662122) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630279) (lf 130307766132901) (lf 3391779)))) (node (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 11274731560) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 128108608413863)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 139104127590605)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1400987) (lf 5839151175) (lf 140754200232120)) (node (node (lf 864779649611399312) (lf 1105974) (lf 864779649611399312) (lf 864779649611399312)) (lf 9445602264933595480224) (lf 1135028616763703500) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 14630469686) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 1117020816129425608)) (node (node (lf 5704458261) (lf 3375457) (lf 5704458261) (lf 5704458261)) (lf 169328817504276) (lf 14027448523) (lf 8523735087)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 139101174472877) (lf 119311307448473) (lf 1711436586065690684)) (node (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 111063963566275) (lf 6107619359) (lf 3326223))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 84022336846697872777953286) (lf 3457383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558553) (lf 114912791199888) (lf 1144045712696983758)) (node (node (lf 8117414157133615939732) (lf 442373) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575583) (lf 121510733373595) (lf 8523833407)) (node (node (lf 127005338443943) (lf 13422960712) (lf 127005338443943) (lf 127005338443943)) (lf 125907571876035) (lf 7181459523) (lf 3522841))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 1053962173398212802) (lf 59930565189677)) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184553) (lf 51132995510293) (lf 1007699)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 68725718605853) (lf 141304157634752)) (node (node (lf 101716168335525) (lf 16912621692) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 129757943210148) (lf 3195173))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (lf 98530627489893313900199942) (lf 61029808365639)) (node (node (lf 1433759) (lf 3539273) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 7315693613)) (node (node (lf 101715094462601) (lf 3391859) (lf 101715094462601) (lf 101715094462601)) (lf 136352328261784) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 35736342732825) (lf 16912523388) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744825) (lf 8389369885) (lf 3227907))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 1342130966160048171) (lf 119858042454056) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 8486466157489772093574) (lf 130857387475110)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 136354877866086) (lf 864788446912544912) (lf 864788446912544912)) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 1270031589472165906) (lf 3219847) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8389140541) (lf 14497276054) (lf 8389615707)) (node (node (lf 10699552938607316860963) (lf 14227767303) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 5033730115) (lf 745559) (lf 3178765))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 16912449590) (lf 11879686315) (lf 11879686315)) (lf 128106595131529) (lf 1925227)) (node (node (lf 116558434312324) (lf 3514795) (lf 116558434312324) (lf 116558434312324)) (lf 1396149973103861798) (lf 16040714439) (lf 69826438324271)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (lf 35738356211743) (lf 1117012018962530456) (lf 141304224653501)) (node (node (lf 30239321546787) (lf 17046683655) (lf 30239321546787) (lf 30239321546787)) (lf 55530505150531) (lf 761889) (lf 3195157))) (node (node (node (lf 1679517) (lf 3490115) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 117657945956486) (lf 3441003) (lf 117657945956486) (lf 117657945956486)) (lf 4362543145) (lf 5704933443) (lf 7449976913)) (node (node (lf 253979) (lf 13422862408) (lf 253979) (lf 253979)) (lf 17114325151) (lf 120960977551514) (lf 140754603065534)) (node (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 125907840344261) (lf 59930162274341) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 119856968712216) (lf 128105521225897) (lf 128105521225897)) (lf 118210990497987) (lf 1612349146651181126)) (node (node (lf 1187857) (lf 3293515) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 125358956118106) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 68726792429613)) (node (node (lf 119307817394325) (lf 3539315) (lf 119307817394325) (lf 119307817394325)) (lf 12819341467) (lf 121510330671253) (lf 25233924152)) (node (node (lf 87045020344130017658339344) (lf 1105937) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197728433) (lf 121510733455565) (lf 3326211))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (node (lf 128654538801323) (lf 136350717116456) (lf 128654538801323) (lf 128654538801323)) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 1677893651) (lf 3359067) (lf 1677893651) (lf 1677893651)) (node (lf 4094107669) (lf 138554169589866) (lf 4094107669) (lf 4094107669)) (lf 5436465223) (lf 8523735147)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 8389107741) (lf 119311441764553) (lf 13946306041455445885018)) (node (node (lf 3020202019) (lf 14630469639) (lf 3020202019) (lf 3020202019)) (lf 5570617411) (lf 712783) (lf 3293453))) (node (node (node (lf 630801) (lf 3309885) (lf 630801) (lf 630801)) (node (lf 11879686309) (lf 117660629778496) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 47830433718291) (lf 3424613) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 5436465225) (lf 140203773485287)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 69823216672815) (lf 6241869907) (lf 140754468831420)) (node (node (lf 56628540153895) (lf 11274616849) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 6913040483) (lf 3227927))) (node (node (node (lf 385041) (lf 3293509) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 1941613)) (node (node (lf 18143619768341) (lf 3162479) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 5839151123) (lf 202317522370640)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 35738356260897) (lf 6241869901) (lf 141304359002361)) (node (node (lf 31339370061833) (lf 15435874321) (lf 31339370061833) (lf 31339370061833)) (lf 8412634141899923931268) (lf 13134568224772871192612) (lf 3244321)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 136349643374616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 1612349146650951718)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 4362477613) (lf 138553095848026) (lf 4362477613) (lf 4362477613)) (lf 13758980293) (lf 130307900350637)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564843) (lf 118761551593620) (lf 136904835801273)) (node (node (lf 106113677893785) (lf 11274616839) (lf 106113677893785) (lf 106113677893785)) (lf 7121298999747529801888) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 13422362678) (lf 4094009387) (lf 4094009387)) (lf 1477220814650114056) (lf 136904835899561)) (node (node (lf 5704425491) (lf 3342685) (lf 5704425491) (lf 5704425491)) (node (lf 169328817668132) (lf 139654889193596) (lf 169328817668132) (lf 169328817668132)) (lf 647239) (lf 7449927759)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 16980123837) (lf 119311441666201) (lf 68727731888189)) (node (node (lf 6778331173) (lf 15435874311) (lf 6778331173) (lf 6778331173)) (lf 13356277955) (lf 1040415) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3309887) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 109412288176133265261412394)) (node (node (lf 30238650327059) (lf 3359079) (lf 30238650327059) (lf 30238650327059)) (lf 3825655833) (lf 663629) (lf 140203773485231)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 11732696719620923834398) (lf 6107586635) (lf 1153060608667254972)) (node (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 97926681115943859833552900) (lf 7181492323) (lf 3424537))) (node (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 7315742765)) (node (node (lf 31338296188937) (lf 3375473) (lf 31338296188937) (lf 31338296188937)) (lf 66524816023577) (lf 1744981) (lf 202317522141232)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 35738221944865) (lf 68725718605909) (lf 141304291885304)) (node (node (lf 10920724719606218145800) (lf 16643981329) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 47833655337027) (lf 128108474179749) (lf 3424547)))) (node (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (lf 127008023109831) (lf 130857454854342)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 14832771277) (lf 139104127590573)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222497946) (lf 5839052823) (lf 136904768684216)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 9445602264933327044768) (lf 995415378645057692) (lf 3178761))) (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 15301640246) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 1117020816129425576)) (node (node (lf 5704491029) (lf 3408225) (lf 5704491029) (lf 5704491029)) (lf 1387141674337337364) (lf 14027448519) (lf 69826438324327)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (lf 139101174472861) (lf 136903762026649) (lf 1711436586065559612)) (node (node (lf 94569275629700) (lf 16643981319) (lf 94569275629700) (lf 94569275629700)) (lf 1613893) (lf 8523571279) (lf 3391763))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 84023517438318590189256710) (lf 3506535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524816023607) (lf 114912791167120) (lf 1144045712696983726)) (node (node (lf 1302559) (lf 1089590) (lf 1302559) (lf 1302559)) (lf 17114341567) (lf 14765744330) (lf 8523735103)) (node (node (lf 95668787273862) (lf 14227767313) (lf 95668787273862) (lf 95668787273862)) (lf 117111747289283) (lf 7181459491) (lf 3162395))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 68726792478797)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136902151184537) (lf 1531274456545771588) (lf 811091)) (node (node (lf 2214846493) (lf 15704563818) (lf 2214846493) (lf 2214846493)) (lf 11806208975238511067168) (lf 6241820749) (lf 3162371)) (node (node (lf 92919941079177) (lf 17046683665) (lf 92919941079177) (lf 92919941079177)) (lf 56630687899719) (lf 1062977070777794724) (lf 3227941))))) (node (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 109961363914776) (lf 128104984289445) (lf 128104984289445)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 8389501005)) (node (node (lf 119307280507017) (lf 3424627) (lf 119307280507017) (lf 119307280507017)) (lf 136351858360472) (lf 121510599237829) (lf 25233924152)) (node (node (lf 2214830105) (lf 17046683653) (lf 2214830105) (lf 2214830105)) (lf 141300197744817) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 73735) (lf 3211569) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 125355600674856) (lf 11745468587) (lf 11745468587)) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 5570224147) (lf 3473751) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912512144) (lf 138553901154406) (lf 864788446912512144) (lf 864788446912512144)) (lf 8707854109071898132676) (lf 1135037413527748780)) (node (node (lf 1270064574955225115) (lf 3309947) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 68723839311917) (lf 118761685827734) (lf 8523833451)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 745551) (lf 3195149))) (node (node (node (lf 7379454313395251101828) (lf 3178813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 17046683702) (lf 11611234469) (lf 11611234469)) (lf 128107668971721) (lf 61030211084387)) (node (node (lf 116558702747780) (lf 3539297) (lf 116558702747780) (lf 116558702747780)) (lf 1396149973103861782) (lf 1071971074416656582) (lf 69826438291535)) (node (node (lf 85837127663781805736280084) (lf 1105925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956087) (lf 1117012018962432152) (lf 141304224522429)) (node (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 663585) (lf 3227925))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 963857191877664902) (lf 3457387) (lf 963857191877664902) (lf 963857191877664902)) (lf 4362543129) (lf 5704933395) (lf 7449976881)) (node (node (lf 4228112407) (lf 14227767301) (lf 4228112407) (lf 4228112407)) (lf 1144019871287591070) (lf 14698496154) (lf 17181958334)) (node (node (lf 22542605918217) (lf 14630920282) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 1603340847750594628) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 125354526933016) (lf 128105521160329) (lf 128105521160329)) (lf 127007083520195) (lf 1612349146651181094)) (node (node (lf 139273) (lf 3342667) (lf 139273) (lf 139273)) (node (lf 4362477615) (lf 126458467762266) (lf 4362477615) (lf 4362477615)) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 1548459) (lf 120960776315076) (lf 141303956185305)) (node (node (lf 88521357631641) (lf 1187975) (lf 88521357631641) (lf 88521357631641)) (lf 141300197695665) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 1122439) (lf 3375413) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825508373) (lf 139653681234026) (lf 3825508373) (lf 3825508373)) (lf 663631) (lf 7449960527)) (node (node (lf 14698127515) (lf 3416479) (lf 14698127515) (lf 14698127515)) (lf 11658900736126696652828) (lf 136903762043093) (lf 2072701)) (node (node (lf 6778298403) (lf 14630838362) (lf 6778298403) (lf 6778298403)) (lf 6644359235) (lf 1040471) (lf 3326221))) (node (node (node (lf 368669) (lf 3162431) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 119859653066816) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 109412288176133265261609034)) (node (node (lf 30238650343447) (lf 3457381) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 663631) (lf 131407411994831)) (node (node (lf 14832345243) (lf 1089553) (lf 14832345243) (lf 14832345243)) (lf 69823216672799) (lf 6241869899) (lf 140754468700348)) (node (node (lf 30239724199971) (lf 11275477032) (lf 30239724199971) (lf 30239724199971)) (lf 55531042086981) (lf 7181475939) (lf 3277079))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 91277957943850287122169894) (lf 117661971955796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129206509461699) (lf 7315742821)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 8120639513) (lf 6107586627) (lf 202317522370608)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 35738356228145) (lf 8389369947) (lf 141304359002305)) (node (node (lf 89462576903014139050622984) (lf 15436226662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172895966150788) (lf 1603340847750348836) (lf 3277089)))) (node (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 138548666662936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 13208364209366475784230)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 4362477609) (lf 139652607492186) (lf 4362477609) (lf 4362477609)) (lf 14832738507) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564827) (lf 120960574849172) (lf 140754200363224)) (node (node (lf 725166411895472272) (lf 11275395112) (lf 725166411895472272) (lf 725166411895472272)) (lf 9445602264933595545776) (lf 139103053717709) (lf 3514795))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 14227767350) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154248) (lf 128108474212521)) (node (node (lf 1946361877) (lf 3318163) (lf 1946361877) (lf 1946361877)) (lf 169328817668116) (lf 7449731143) (lf 7449927727)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 16980091053) (lf 136903762043033) (lf 68726792364093)) (node (node (lf 6778363941) (lf 15436144742) (lf 6778363941) (lf 6778363941)) (lf 13624713411) (lf 6107619407) (lf 3260687))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 109412288167125515646877738)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 663625) (lf 140203773452495)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 11732696719070564040734) (lf 8255135771) (lf 2089087)) (node (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713432342723) (lf 6913024067) (lf 3473689))) (node (node (node (lf 9961593105864873607174) (lf 3293511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 10330428900450345598996) (lf 3408241) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 51132995624981) (lf 202317387923504)) (node (node (lf 12819095703) (lf 15435874309) (lf 12819095703) (lf 12819095703)) (lf 11806208975238779568176) (lf 51133398294557) (lf 141304291885248)) (node (node (lf 10920724719606218129416) (lf 16644186232) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56629748359235) (lf 130307497435301) (lf 3522851)))) (node (node (node (node (lf 1220741) (lf 3326251) (lf 1220741) (lf 1220741)) (node (lf 25841543503907) (lf 109962437656616) (lf 25841543503907) (lf 25841543503907)) (lf 7896134315035445444742) (lf 130857454854310)) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 138553766936676) (lf 106114751783081) (lf 106114751783081)) (lf 15906513101) (lf 1135037413930598604)) (node (node (lf 7969822190145161560200) (lf 3162491) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 9445602263833815416992) (lf 1135028616763703452) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 15435874358) (lf 7315234853) (lf 7315234853)) (lf 128107668906183) (lf 1049465172316979368)) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339772698647) (lf 16040730831) (lf 61030076833871)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (lf 1135012671898615964) (lf 136903761928345) (lf 14020088513050138345532)) (node (node (lf 125355601207428) (lf 16644104312) (lf 125355601207428) (lf 125355601207428)) (lf 46734143692867) (lf 8523538463) (lf 3424531))) (node (node (node (lf 1417349) (lf 3473729) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 84023517546408279781031942) (lf 3539303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 114912656949392) (lf 1076488969238724782)) (node (node (lf 2214846487) (lf 12885426181) (lf 2214846487) (lf 2214846487)) (lf 140200686117039) (lf 120960977551514) (lf 1720444884832075838)) (node (node (lf 126455112851590) (lf 14228267092) (lf 126455112851590) (lf 126455112851590)) (lf 125907840311491) (lf 1876069) (lf 3195163))) (node (node (node (lf 1302663) (lf 3424585) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 68726792478765)) (node (node (lf 88520954929301) (lf 3506545) (lf 88520954929301) (lf 88520954929301)) (lf 136901614182553) (lf 1531274456545771540) (lf 203417839222866)) (node (node (lf 35736342749209) (lf 16643981317) (lf 35736342749209) (lf 35736342749209)) (lf 11806208974138999439392) (lf 8389369941) (lf 3187075)) (node (node (lf 128104447402149) (lf 17046839422) (lf 128104447402149) (lf 128104447402149)) (lf 56630151012419) (lf 127558718357668) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc4c3876d03de260c38e8957159e18d44b94c4d925e20325e3c0f112a6006400b82fd05fe1c444ad895f12ae0ae441788310f361e4449c880d10b607bc4c38347178e1d7c0e181cd0d52187c4bb41ef8032005414b81ef05821db4626837698d725fc635896a857b0c942bf82bc98db24ec46442bd8032005c15e4c6b81e2254c29b8c4a98d3245c4524c6792762282632c6350c5e31844b98977058217343598bc3187d318e5a888c898bf317c4bb4c618c6a18bc4b98977187e1acc467875f0f2a250262fcc3f12e5317603b835118b71edc4788852909324944244c598baa315e1fe860c989b0c944c140f181e225fc1778019002e0ae44188791122603c4383897e97db006c00b8c4e96f701dc3c787ba81e32dec0784b5991aa24ec43d40f192d603245ac80f1189a2fb44af8c510a66258c167801b002a1c64175895717ae18d44bb897309ae30fc608843898a30b3c38d4c4d8a4a14bc299896712c631345f6895e989b006c00b8773130615fc26b8c2398461412623c897125e22f25f6c2db12b52d664b58c4d17da14bc4b38b59068231444af8c470ece261a5acc52f12ce2d644af8c518036005c62885690afe260c62ac3350e9d2fb6626896b102303244088795106a2dc25acc01b002e00540c580fd0fa61f543c88793112e217428283790ad215fc18f874f1305204638b852707e6006c00a8811110210d44b18bed16b2256a629c3b508413146282889d0f2e20dc5b84c4f8afe1412626c96b019231344af87731306006c00c8017168e259c2bf8ba70a0931364b580c90036005c00a8c4d0a66258c0c580fd0fae1e5444084d7173210ca626c96b189703242924c49831603f24a3c94700260042623c34712b531160f988158f322052407c917101d310e5c988c8857b0af4620cc3b0e7930fe00d8019170930f61f385f898772afc4194c39957e226261bc6b3186b17343064c338b9a184a618cbeb12cd30be607880c985b1b5c3b14c2b882a1872614c019002e005407e82b3184f30643e94c2584fe022a611c8991843172c3c988be983f0fcc3064c1d9832216a60dc847065d2fb600c80150c722fb260cc92f1061305e00d8015182b135c21c4b598a662d62609cb930ebd304643e8c0f925e232a606cadb1015302e46287d898132d4445d4c078d7a185a602c3e30a1d2ffe41d893b10b12d6638b81c316b22ffa601c79312291f7649087dc9803245448b885c97ff25dc31c81cd12ad2ff6206801097f70d041624bf989721d7a5fbc56917eb0c7c3a74bf3868e0b123efc9250fbd2fc600c801517df0a5c0fb4bed83e6255a5f5c01b002e2f9a5f4c9191636183a5f3c4e10a012f96280896697c720d40f98be18f2a20425efc6ff105e24ec4814bdd88e2159a5edc69d00d12f663b88bd78c5e2f5617d871897a71cf45e8c913179f24bc4964bcd8a5e1c725e5c52f0e352d8600d801716c12f262978716978f006400b82b9058a2f1656d882e9787232c3078bc18f22235a5dfc1f30e122e065c08810977b1aa430f4bbb88e6159a41cc79910712ee619d8068976f2e543834bb592262ece497883105712ec63cb889c975f1dcc38d4bad87e6149a5d5c5011753233c47e889a96ff1dc43b98b7e974f0ae45d2c89d1747231441b4ba190fa2e7e4978896973b2c2c41a4b9b87c2143a5ccc3f30a552e5e359870d0ebe2e564888b93927624e25c8c60d171f2d444884b8d96461c225c5c6f51713245448b88f8970f0fec3064b858b9a17aa5c1c881170323f448c4b7f930e1c844c14b7d921e201a5bdc0d312b52de63b7874a96ef10545af4b7587ce114a5b9cb6d10252dc600c801705712dbe313871696db1e5c4414b6b8d221d325b4c5390e2d2d9e20184b90c192d9620a862290eb243c43a4b6387e6188a5b0c4e30a012d7e296852696bb2c844184b5b89c6259a5acc4150c5a188a5abc2d3039a0ae45aac61316a720bc5a8c93b11a92d3e1e685ea969b17342f44b4b8d0e1a2402a4b498e56138c37f4b29892e2ca25a3c52f0a4903b649c893f0f361e4c4178859107e0adc1bc80ed058d2d1612e822296870e9423f845d07a62d06443892110cd2cfe2ff85fb09460faa598c4c516612cf636c84c501152cee2e7866f0ca12ce62e786770c9d2cde4958b3592762382599c4c316630a0c0454b2f85a21be414b81cd036a183c596c1f11657235449d880a965312643a54b2786221582592c22706392c8e4658b21925e244a58fc0d901ae2c6258ec841163723f446d4b1983a60754563cac700152c5e15a8b15834e1802589c3650ed52c461878752961f02ac15c4b0d9232179c585c795119d2c2606982c6960f1bec582c3cd09f92c0e0e682c4960312943314aff8f02002a57ec6010bf218d40de4adf801606dc56f4afb8b2601a257cc33915a52bde239801095eb16542b24af38eda1d9a578c6d50da6022a577c7b315db0154575c7830f4d2ba6355860e95cf1dfc05a8ae58efa002a571c4730cd12b860058adf80aa1df449087a495bb244456dc93b10752b663b6876495af24443814ad591aa1832569c6990d2e01a2568c4710ab92b3e3408acd864a1cea565c4150a45102e2058ac988da0eea563c0770f0224943d94ac58f062b0e3d9807695831ce455fc79312612af64818abb9276244255cc3b70cc52ade16b82e91465) (ReplayFast.packedGroup 6 0x2b92683c569077a145a682c6770e75340e0e686129a0314042c08cff89ca139c5704cfd95ba0b1a33cc5cf0cf20f3c2f347838f0633ee0da89ce99f320ec49d87d099ef262c4a6808d015e02e45704cd78eda1d2a3c1c905034e27cc2e785df1316253404d8097011a016c02c8cd713de1e0c4fb862f042a086c0e182cf0e260bec17f89d313ae272c0d781b70d4619bc67b83bd19f6278c0698cf905920e9c27084ed1076277c005879b0a721df43e889db0efe1e1c1e58cc499f714cc29789db079a277a67cc9cb013a025c28c80d305921bfc42187230e561e5c4fd89e711521d2c28f858f07e611342a14cf79196179a67ac34719e70b1441f8793127e1d7a3c1c78313e6232c6744ceb8d521872674c5cf19cb19bc2f3478399ae27cc3c189d28f0f061405b80f68f0717941de89ef03c6232c2e7898b129a1c0c48a879311f21e0c3c38ce5059e33ac4ed8cbb0782135c4ef86ed0a6233a435889cb033a0764065800b100a1e06492878099d7027404b8631082a1132674c703122a1e4c47c89110f3620ec2f284d70dda1ab44ff82c519cf0d046764ce58192069c04d80970422086c30d852a8f0f1c0c48d87970fb224543c988f912221e6c41d85e513de232c0d385cf0136025c3c38ce9043618c44ed8cbb13be14c467289ca95ff062c1bf47878bca27bc0f181a71316253404d8097011a070c0ce8215042218c416789db19760f2c26b89df0dee1bb4298823704c6272c0ec88030efe1e9402a80b7030e03da3c1c703122a1e4c47c85e513de078c0d3898b0136025c04689e30f06070c0ce82150c62276c26b86f70dda098c35781d9100e1e1c3da85b100ed1e0e16b89e3034e179438189110f3620ec67380d31396035c06c80c9122a1e4c47c88311316253404682c5068233ac17c89d7035e0d1c1a189ff19da1bb426b84cf13b601dc29d87b313be1e0c1e38afe99e30624577caef00ed33be3778ced8d521daa675c3410136026404b821b022a18c405589db09ae1bdc15b831f06d60e544eb4ce9859e0b22673c2d70591339617182c8903f034c28f478f84460e9423f85b30b52207c22e878f111d338e11e823706fd338606982c899af27cc2e7866f0d56335a66fc3350e9933765ac843099af232c0d385e719b627dc3818911122a1e6c3c988d511f2183c377819d046e335a66dc6031996276c1e689df0a5e278c66cc3fd15ab135c37688f512762b52665c09b012e01ec4c786391995335e0f188971062262c4a6809b012e02343818911122a1e6c3c9883b11aa23e4307860d0dda1bbc0e183a3090a10ac2568211059e335c3c187810f4e21a4005805507a202cc27382b7028a13fa66bc25f131602343d98805104e21cc03b81d70532101466ac34501b20b1a669c6590ca2120c22e4cd18e4e1af41b74ccf83060d141be4be781762f9a666c07b131e0782665c1e10429332658f89d2998f18c430e4cc58f4a0152661c1b5169d2b065608914998314cc29f89e3139632fe2708cbd817613fa65dc3cd0bcd2b1656287a699732eac2f34ae58efe2b9265bc341063e0e6a65ac2e313a532ce1cf89d69963246c5d884fe995f1c24656c2d713a532ae1ae839a99530c9439e4ca781760ada652c5e719472b044664ca1879a327e2f38c9d975213f264dcb9d0bd1326605d81b505d60ae2443c921110d325e1db849507dd2ee619e8bb8992b127c24d85f899272ca423a4c918ec61d9c1b08b30991f12841f54c8d89420fba645c33b0d361a7457d806919130cf43a7433b8e961d3419d8afa990f0bac01c80fc990b2a2c2978a7c95f7165457d48e18e7e24ac3cd88e11206193c2aa86fe9907104c30e4c4d989a20c2640c5310a4d2c86590870898ff1c245f28bea98fb0ba43834c7b96461c0a63cc93f18ef300c3814c7591fa2202638cc7103de0b5c4ad4c73881e0042638c1ef18d7006400b8bb498c319b42fc4c51883600425dacbb50e092fc60e182c497cb2e7c4894b7f84a601a21b7c3470ebd07be078895312fe0dbc16781ef16fd2f1e3a7874d0b2a2b4a5bfcc610e3507be4bf81ef06de2dfc5e3895e86df25fc078895306de006400b8c61057220c43c8871b101a0bf417f8be512bd0dbe4bf81ef16fe257c37c801b0032005c1b782b9106220d43c88795101a233c2f589730c6a2f965f8895686df07bc37d897f01e2254c00d8019002e0dbc15c88370f2e227438e853d17c90dbe4bf81ef16fe257c07889530032005c00a82ff12ae0ae44188791101a2fba0f7c97f03de0dbc6284c65973e1412628c0f112a63144630c01b002a14f429f853712ce258c4b58c6b17d50dbe0f7897f18e20dbc4af8771130e256c1698c6512ad0dbe17289570c6a18bc31c897312ee258c61f88cb119a1e443c988f712622b3c4c1876d130e1acc26b86f506de3182638cbc712be1dc44c38c710b5e25aa638c2cf01e2254c637c5370e3930c64088738978f0b444ad4811972624aa0f7c97f03de03c44a9881112d630c400d80150e3614fc5e3896318d7225c3c8887d182930c600c801705fa0bfc4af8957057220c43c8880d17e12f1e29e8c30902303c44a9853710210af62fc87430a1d07be4bf8c6b03de257c3b88bc683df03c44a981ef0a7a259c15e89830eda2f1e2d7898683df256c5e38019002e0ae441888330f221e4c406885b1262)) (q (ReplayFast.packedGroup 6 0x1c8c39e892d12621e443c9885b122620cc1bc82b7031602ac4e585150a7a1c1c4fb4dcd8896276a6c6c07d00f6016c02c80571b9a36343b6877113f61dac4eb85a10b46377c35286df13e619c42b4807b131e01644a8801113a608b4168831d064a156c3a089310f2620cc46682b7056a02ac6e889eb0b9e1e0c28a8de1877a179a6efc9fb0ad2263c02d805912a200444e98dd705a219b4353832507c21d04498879310660adc15a80ab034e145438785fe9bbb375c0084ddb966e19426e9cbd10e8136364fb89d305ae263c4a880110ed61aa46e6856900fa01ec03c805b00b2015c6e9876f0e86275c6ed859d02660c7411686610d9a07843828911122624543cd87910f26235441888bf1bba0f841dd86010bf2069c0de82b90c6e02ac4ed84250a2a135c2988d8d0b9537764f7809b012e01644a889eb03821734307860d039a0fcc4e783bb042a0f6431d4ddb93a60b5c4c78951002201f403d80590b1e277c38389130f22232c6eb89f30dbe08b418e855b1bb627ac67483bd079a0eec20789da9bb71c1c48a879311f222fc4898791112e24443cd883b0d5215a46e783bd07b60ed427e89db09c2135c4f185cb0dea14ac1b88dd981920b1a6ebc47315c6375618d85669ba7274c16b898f12a20044354856900b6016402b89fb0b4616846e986cd08e627bc2b38705063624444898ae30f361e4433686a711aa24b41f0873907761be460f4dd393f6274c16b898f12a200442b4807d00f6016c02c89f30dbe1a941168723063a36f42ad89eb1ba30f846e7c5f90c320eea6e6c56900fa01ec4c7805b00b2015c4a8874713f60044188876b13a60cfc3b889f70b420b5c2b38473076e27cc36f86a50e4636f44f586010bf218ac0de4dcb8d02179a6e4c6f90c25349616782fd1a4a0b1a6e3c30f0cd137160e682c896432c844964dc38f2224b439c4d23813602646914dc191ae36fe3c889050dfd36f63828dbb8d022b026dcc3e1002136de34087389b6b17346814db396a224aa6d8c079131e04040714daf926e20e415a4dad927236ae49d88f49b5327ac6af85fa9b4f1b8c3314da586820c7c1ca4da390221cf26d0cbcf1179367e31789ce9b3b27cc6cdc6ab0baa18326c8c079131e038a5d6c0c9175931b62e682cf0eda0e044e9874d039a19b46c88c6d1b11366618f8d978cda1d326a6c3f31a99362e0558d8a8f2f1e5c4614d958682363c3774d938eda1bdc37a866d0d521aac18589f29b2320ec46a82c50c1e0d046c7c6a90ec936360c589ca9b170ef428a4d89836a2d326c3c35d0ec93616636883a9b0707943774d818cda179a6bfc98f12a22ff26bec09d012e35ee20a862d0a6611426bcc5330e3935de05d82b89aeb18cc31c89eb139e17346b9c1cd0c1d2f060e686ff0c1e2f044824d71922e20fa6b7c93f1adb245c46c4d6b836a0ad45ce8b4e993b0f3464e85ee9ad32c8444b4d6792261c1a6b2c0bb196332c43844d6380b6015c2d14d61913a1e5e68f879711fd357e02c8951037935764548d5b918a210a6acc29703e9355e1f9844a9aab319c4884d538bf227aa185c7650e9a0c2c3324d3b852e1bba3cac78313e6173c3ca89fb0e4619dc2f488cd0f2624c469d89db0a72277c2bf87389a771e5438789f30b9e1e0c4fd86770bd2232c3c888f71a751e563c189f30b9e1e546824d5189c213f23cac70f00b2177c02d86a30e961e544ef858f0b4a279a3cac569119e1e5444d84e11a9f13f41e685ed9982276a1b9c5ed0a7e272c4f98d291a9e1db44fd867706e5353e2f6853913be1e0c4f985cf0bbe016c02c866f0bd2233c3ca889b0efe15a42bf89fb0d461d2a6a6c6a90c19352e633882e9a8f0fcc2264d458b1e15722f6c5ed13b5310e62185e88bdb27cc3c185ed13be173c33784d70bd2232c3c888f71a8e35126a4c0d313a5351e4f9866f0a7a272c1b986ed1a5634fa6a2cd2713fd350e2f48d419192240e3cd89029a7f1aa43b1490392061bfa2f6c5cf0bd921863c189f30b9e02ac43089cb1a7e277c6a085370a7e278c4ed85ed89c20f34280889b0f2a233c33785ec9a8327dc4f987831a7b173c69e87029a7f173c29e89f7195e34f648987911196341633785e88f4b0c7c3a9477f89c213fa1b9c9f30b9e1e0c4fd87230bd2232c46687910f261f4c47b89311a0a1ce40a2857f0b06277c29c89db1a76262c4a6808d09ae347c376826304721abc356805513fe1e943b8877f13ae1ec40c5837300ee05a407b4d3b93e6135c37686a90d5a34e63b189fe9a6f015422e88870f4934d663d85e89a672c8c2f44abd8dfe2af4384486181d634c23ccc79910c134c602b8951018534be35e860c9a571db4694c5af13fd348e1ae839c8f0727cc2e781a70f061e4446b8d1d13ee348c69489d71a3a27dc3c18791107a34aa696c18b01ed34ae38a8713059e069c04d8097036a273c10a89d303860b141a083470ece27fa694cd1d13ee34a417d8cfa9a5334744fb87830f22235c0d389f30b9e348e6918cfa9a4f19bc35686ed09ae16bc4ed853313c5349606989ca982b0f3460a4d238136025c108821b038618bc57489ee957f2afc4664d2189ae1bb268fc4d70ded34763c187911a37244c3814d1987fa184a68bc7091a2b0b744e94d1386820cd41cd4d118d7a183a687c7231a0934360f283769a170f2c2f34d0989d6) (q (ReplayFast.packedGroup 6 0x39da73ec71b05fa038a73dcc6d13ee278c02b805b0a5e168a73bc9fb1cee358a73cc7710e3539de2b4879b13a6278c29280c90a46026c04c8951131e00441dc83b50ace145418883171b6237941ca89ff13ae1c8473ac3471ce732a41688e689ce31c843408c371b661ce2737c91710fd39b62968aca9cd70d046ec4cfd99fa1c12734c9311ccf35c41634c6d98da278a732c8631089398e57b86629caf2c6c3064d9d819214aa65bc7910ec531b63cd85691b3a163c4fd8c6d1be627ca636c79b1b3a31b429689db09ae163c4fd85311396141c380809b013215a465b89ef1cc627fc3ba87210e06244c48a892f122e24b445f87390e7a172c3368681063e062c4f589d70bf2395c1cf4e63996e27bc3cd8d9d0b1e39863c88e50996f1e6c6ce8c6d0a5a276c26b858f0a62272c2b48703122624544978917125a22fc49f85cb0316275c65b835d1bc932de4fd8701013602644ff87750e421acc39e8cb70ebd3976393875e9b230d044e9809b01320d1c4eb8335072a04246c84d9d9b3a14ac06489d31ac631b404d809900f2263c07181090e06244449d883b05ae0b1c1a08de513fe0d1c4eb8335072936764a8898f18a20fcc3cd8d6313be31b42b489ef0e06246447e888111b6397420689db09ae10c41e689eb1b3a397e3488dd69cbb27bc1f989d30e02263c03e84210a6a10fc4e582e31cba1bf46b24e5d93a6026c04b86130c1a070c0e686a90d66273c4ff82190ec61dbc1824e5b8176141272cc6e906f9395e31583069cab106c729c0e30a55394636687629c7b17343408cba9c7700e44e74c6d98da38ec4f74c6d93a614940648c6d13f61e6c2b485231ca227fc16b8705122238f449d86a910761dac1a082c69c7b0fcc30189d300f2263c4898919125e23f449688db0f26183430a89f30df217340e181cd0e7227ac4e7866d01c6026c04b898f00fa394c17c8e3c9ca7086431b8dd7084139461f989d30136026439086b31c9a244c48c8915125e23f448b892d11b624fc39e86150ebe0c7c0e68341068e273c6c889d71c9f0be41ca4e4d85ae1c12636c52513a639344ff8703122224ec41d852305ae274c06482c713a6032404d809906820d1c4eb8335072a36441648951131e0be44e781cd18d939363818911127620ec29280c913a6392c4eb82dd058e0d046f24e4b8ede37ba724c34106f9390635589f29bc7135c6dcc18b0b952aee48b89151a2d1e6e4f38de3157625444c785230f3631b662889ee8f372aec4f38db913d6390463689f70b5227fc29183f3195a1734382891911fa236c30686a90ed61d8c3b7879b13ad391e0da82b89c532c6c4534deb813a025c4c7807d08a2114c1ec84268e171c2c46a4c6d9c8236e455d85691c5237ac4ff87630ece1c6c38b8e470d5231b43368e2298db27bc38b871b13d6392431c89cf1c96245c47c86ef052e31b44eb4e4b8c72273c4668d889c93276c31f84d705f60bfc37689d7139623ec0c588fd1182172a723c6a9068227ac02c805b0c5a1b344ed89f30d46135c337874d063e0e044eb8e430dda3916715885e9a27026c04c8d129c870b3c1bc837703160a5c4e582ff139d38a67208e2913cd390602b805b0b4138fe0648117139538f665489d69b73015c02d8db90b4138ee2918e39883638de4a8898f002138d6313861e9c631e444ff4e2f8c662dd26f5c5a913cd36e671889f71c5e36e455d89e71bd61dbc4eb8de31a2a1dac292870d06820324488893b107638ce16389d29bd737ac4f34e2f9b7238bc4f34b75813a025c5ba4e319b72279c7148e2f8ec637aa716c6f51c5723f447d4e298eda37aa713c3bd07ce276c712c3fd1c23135c2184db9957601ec02b8951131e01f402d8e1113ee386c71186e30c4e17e46dc859c9c471db43a68e2186121d9a70dc07b00fa1d0c3488b6f0dbd38463548abb013a025c03d805700fa016c708866d0d221b7c2ce8e1b1c3e276c31484529c3f135c70ec6ed18ee23e270dc099012e15a41de83e70a1a276c26b86ed11f223ec48b88fd10fe245446084390e1a172c07a82cf023e272a70cc70317ca13f270bc629187938563b78cde9c232aec70889ef13ce385c2fc86191c29385e02d80570b3a384e4a8898f1b71384602b805b0b3a01f43018abb13ce263c7088e1318a638562918de29c2718040d38703122624bc4188cad161e1452708c3e70bf2180431b8d5e9c1f13fc5d1c89d17460ada706c3bd09f9382e3b186a91c0e27bc704c3fd1869381e36689f30f0638163378e009c07034c05d877f058e2b6c44a4d1d93e619bc68e8e018b9e17a26ffc62b0bf137f616086149bf70b1c58f82c49bf31ed403b4ac195821c0a6fbc3fd0a3d37d65c887029be71e4c6f8cbd10e05308609b81249577279c02b805b0b3a168461085311bc51c2e55d870a984330844fb852f1bc537be1ae8766984316a44ff89cb0ad237a448a85a5122e278c45f852d13b632b426b8c210b961d9c0c58ded86ba275a6f5c5a913fd37a6177870698431dbc38689d7122a135c0c58c209bcf22fc2e54de59b1a1d9a6f1c5a513c5377e2e588c3918a230a3cdc9d305ba0d0438389110f3620ec2d289e31ba33764292479180b6015c3c885a08f271c8c33887388f2327ec6c689d306ba275c1a08569131e016c02b89510b46004418b8567064a0b4423983b713e6) (ReplayFast.packedGroup 6 0x2ec71f48cf992e229618b8566913b211469481e7110635d470d8e2283cf220c44e876d0ece079c6f64899879a10c42f6cba109f9079e441889d0eda1e6c3b38341087627bc2b488450b1e277c71384e103ce235c46c892f122e225c4528d4f13d5079e441889d0eda1d9c1a0843b13de34e44228e2703ce225c44c889b125e245c47e885b11ee229446789eb0b9a382c4ed853f139638bc18f874d0cda17a42f386ef034e0a5c66d89ce83cf1e6c441889d0eda1d9c1a0843b13de34e42b488450b1e277c71385ed122e079a2f6c8a513d6173430683fd0bd9229647c885d0eda1a443a6831f1c861c64319863513b6273c26b82971b25079e3cd8883108a15a42c789df09c213f41de879b1106211421d89ef0b1e277c44e876d1a7216b466489db0a7e272c0c588a50faa233404e80971c620fcc200851d089a18cc31c89eb139e17341e782f11a5a183c07d81c703ce33dc34285e89c631e6c44188450b1e277c2708d489993229443f84e1131602344a684d707fa10c428f8615077e3322717c18b1c860de438c82f10c72273a713c07b00fa1b7c6948d758eda1d8a6b1c7230cee1ce26a9c7210e71220e21d89ef11061acc7188d389a4f19b4659c2970ded220e422843b1ac627ec4f78d7513b6135c1fe8d5313d6220c46b88d5125e24ec46588f510f61bb47138e8c910710ec4f788451aea276c1fe8d5313d615a44fd8d631966183437c8e2f125e24b439c88831d2219b46934e2f914638ba6bac845087627bc4fd8d63196614647448deb13d617343408d531b9a0ef42f388c9127623546ba89d29aa727ec21d89ef0b9a15a43068e7111ae27fc497892d0f22354a717c98b011a25347474dcd813a025c1f983fd1b99389e1de8e2713d637962e68dca9aa715a4422843b13de27ec6b18cb31a7237946a98883931602344a687390d0227ac7178e2713b6220c44083fd118a23f446e88a71d1f183430a86fd0bae16b4703ccc90a3d37964fd879b12a2263c390872313fe27cc3b38011062e2eea6a9c7170e7219b434089eb1a4f18d46af8600996727ec6b18845087627bc04d80990ad2141c29e85391396276c26b83fd1bca1bec37e8d271a72183446b88d5125e24ec49688bb0e7a354c2e5831f0e2a062c6594d278136025c389870f1aa624c448b887f11b210dc30980390386349a6a9c7390cda1a046a94de5887627bc6b1853913b621141fe84d70a7a272c28389fb0ad2381c497892d1bca3a3c3878e910c1a1acc7184e918df2173439c8c6113d53a3e1fe8d391d1e18326f2c8d511b624ec47e88bb10f6229c6f24e8f8df217344f587391d1b19b4745c6010bf2398631a8d5e9c0f21f445188bd1bcb10dc28f80ef0b9534e635486b31a7135266a4851e9983245c1de88cd0bcd10ee3cd8e8d0b1e3984703843b108a15a466084730ace0c5c6f28d289983277c28c8951131e01f402d83ef13a6330420f8e8b0c393306270809d012e114c226853f19820fcc4e5889501a624ec450851e9d1b398421d879b12a2263c008805900b61a9c6eb4e6188761e6c4228951131e39844fd86911cc63a2e3668d289cc310ec422872f0b5e39844ff4e898a7238ba743c681079a3a1639c8e83987213f2740c917113139de37c87389c0f189c4f58e0713f61a0402c805b0d4e18b44ed843b0f3625444c7856909ae398c35486cd0dda27fc47b87211b85381e21d88451a52380e3b68e50887721143cd856913e610ec313862f0c5a27ac4e789db0b9e19bc701858f13be13846504e038cde173c2b489fb0e4606d43ca443b88761c5c21d8e07108a34ac38b4d278432273a3cace030e7110ee42287950876349c703c7911139380e55f85e89a4f10ec4f9805900b61a9444e876313f6015c02d85a30ad2141c2fc89eb0f262afc7034c6d922e233244ecd29108910ee4228d2b0ad221143cd858f13be1e5463689eb0e320b3c270851900f601f4693874d0cda39dc4e585430176330444e88c5106e39fc2ff843b0c3a1b843b383411c06274a73fc1a7057139de02c89510a7e0bf417f89db13ae273c14b8d1f11f2245c44c84fd077a06f42ff4d27859e21143cd858f13be13842b4831f0e9217e42fd83bd034e327627e889d118a20dc15a4c6d89c227cc3c183730cde02ec4e5853f193a276a3cac6270f2a27aa422c079131e278c63689f7108a14dc72983f30f36278c03d8951131e01f44e98e7d0ace0c5c18d80111bca106c1da89ef1a4e1b8c3354d2793c631b44fb88450a6e272c16a879b1cee163c4ef80bb0a66276c4f989ff0d7a175426b860d11ae2354497893b106223d415c86ed1a4e069c336860113d539f64a8898f07720042422cc6d13ee39dc3cd89e312a2263c29188450eda1d9c18b8e7f002139ee48b87d4908b27fc3cd89e318da27dc73b85230a4a163c04c809700f2015c4a8898f13a639ec4eb83471cfa1d0c42280e3018e047a73fc3b90acd21164ff89d3019201ec4a8898f00fa0b3c38882c7108a218c4a28e7f13de1b8c3598e630ebe1c9c4f94e7f87e6277c4a8805b1afa106c4ed83eb09ae210447e888108620f346a94e7d93a6278c63689f71cee14942918e7b13ae0d1c38d8e391cf9356e6ad88829cfb0b3c4e983f3019201e44c789ef01c60bfc4e781cd058e210447e88db0d66185273dc079131e1dcc73e4e779cf6)))) (q (q (ReplayFast.packedGroup 6 0x3ba631c85330e3d3b96114831c9dab091c0e04ed3881a149a767cecf146d3b466768ed09d6318e438e4bfd946e29bc0f189a713ba259c4d289df12d203245fe85df0c6e3b4c53e8d7914f23b5416b870512262464488892f11fa24ec41888fb10760b1c164834f069a070c0e98eb114123b9453d8ee9050e3bae35986ef0dea1a2425780770f6624943fdc7a70ff62d2c0dc80b705713ba61cb8213063e3b9e0d382b49d6318dc07085350082086414f808b002210447584ed58c6e35e453c8ed314fa28dc0648ed514120b5438289131232244449788fd127620c447d883b0592070c76e89a712d21acc76f8ee69dab18dc29a80410e3a29e416b870512262444497893b106220ec16481c30432085c1c981a7161e047a769c767146e18dc06489a712d21dc43b78a7914f60b5c38289131232244449788fd127620c447d883b0592070c7698edf1daa3b74773c395050e1bbc3368ee180220f6c2fc4edd863e0e347704ed5934e1aa476a4ed3934e277c070804104321dac14386a915e21bbc766c67114ed2ff651b89a714e63b3453c8ed314fa3b745fe8a0905c61c144898919125e23f449688fb1dca29ec771c6b31dc53b9619a8edf07313b8e39086810dde1cec143831f072d3b765398ecd1da62ff476e4ee1856a069c1094edf82de038a76eca7d1dba3b6c53d4edd866a269c4ef896901c605cc0b783950b520a845388afb0ac13b6e39787749db308a457d8af795ee15725feca6f0a6a2ff2726c93f122e24547264bfd934e25a45fe4ed7881a148a769c767146e3b3453c85cd08520da43b78a7b0d023b4c50482e30e0a244c48c892f11fa232c47d88db0bd2069c76b86a90dde183c143825f03863a641094ed7934e3b5658980e29da728dc0208ecf99da3b3a768c5cd1226246449788fd119623ec46d85e90dde183c0d38ed09d9f1dbc53d86810b9a3b3c2f481a705ae1c1448c88fd11f6236c377860f1da30a1c0e182109d9f232c49789131c993b365378ecb8c7235e25fecbfd0a453b061f98ec09d9305b40a481969d8f2e3c3814ec58ad21e4a759ceb30c193b0e2f386ed077a3b06264844a9d7f1bbc0d3828704213af631a87189d771bb46d5cdab11a93ae623783ba9d6f23f435488db0c293ad62748a709d671bf428f4eb187b6113a757c6ef1d5b1cec755cbcf11ed3aa61f285f89d4701dc3d8879c8d4319b437b469f8d3e019c3504af58d520d044d389df12d23a8c53e875f0e421ca453d8a711d522b4c32d812f15e93aa64d389df12d21d4c57d82291d4f2b8c0084ea585ae28da751c36515e13a863918b3a9d3f269c4ef873b0e821c94391856914e229dc2b0813115e13a7614c80770f62209274cca4b0ede29ec3548a5d13ba269474c8a210c6218dc53a8a730b9a1a042f485e70c1a1bb437783a3095a08dc14c8e9b880a2094438c92110e13a6635481cd14ea18a43668a7314ee1a042e786ef03ca17a274bc5e90bde17441e84e958b9a1acc3074e9380ca018c3514e918aba095c0a68b2900d13a3e0bb8b469d1b1c1c5ae82b49cc716642cb80688413082c10484529c87135c35586710dd938fe3828b8f0c2538ce2ea86fe967f2cfc718c0230bfd32862e68ca0993f138c64f4c2580663092717c3630ec9389e00f80230a292c162718b049c4714bc2894b49879a2d242f38b0b1211386e0da8dbb1b11382e4df808a9c0f17342e78aa29bdb30bc0f947b192421ec26ddcb9d0569364e1db84769a9f2a4c29c8a6098c7183463185e699ef007c0118516919f27bc46789ff0876079c2b48cf69a93199418a876a99ef27ec4fb8703122624bc496879313e61b34476c76b0ec60d743bd48cf887627ec39081e713ee27ac2b488979b761c0a441c92111d910ee4f5843b03ce27dc3cd88450b1e277c2708519013a025c2b487031c32220c48883bd079a272c2a2893b13b6112c45083f31a91220e4f788450f36163c4ef84e103ce27dc04e8099012e15a43818e19122624441de83cd125e24ec4ed88cb112e228427f80ab0b5e27fc467844b022e0fcc4414cdb8362263e19082b4919f1e6c0f389f712a2263c68e86cd0ec61d0c731443b908a1e6c2c789df09c214640f389f713d6262c046894d0ad2173421d854501d6233c3818e191226246448883c7125e23f449d889711b6228427f860d16ce184c28f826b163e027c664c5b100ee036c3db88f10f9d233e2b4884503ce1e6c2c789df09c227dc1f988cf13ae27ac70c83cf0e06244c497889709fe246447e88db0802100c2e685b11992183c4c5808d129a274c05a8b1899931c0c48a8917117e217448c88fd11f6244c49788cb131602344a686b700ee1ecc49287a71992172c3728b4d19b602f402a4cdb9a2a338a664c08d129a171c0c480550d0a0a5437b48cf8f36163c0f388450a3215a44fb843b0a8215144ef84e11a5227dc301809d0136026404b876f195a1c244898911125e24ec44b883b09fe13f405583bd089a18f417c839d022a0d040648e32913b13f45d485ea887727ac21d89de9107032428f443b8b9a13844c5808d129a1c0c70c891912220ef41e388fd1276373446d88a116ce381c30941e7887627bc44e81e7108a1e6c441858f0ad227ac2e689df09c2026404b89510b5e27fc3b687671a72233c6e6860d11ae236c49788fd112e229c27f851f0156) (ReplayFast.packedGroup 6 0x183403b83ad0f76101442b88789dc31a447704f25859218540648b989e471fec14c8925104d2eb6488893b1076246447e88db05922eb430a4ef986d21dbc77c8a7a9e3b18dc78e4ef98e0a246447e88db11f6244c4978831125a269c4ee8967134a277c7798ef903aa1dac74f86890ce229dc578815d0ff624943d9882700ee0a6426786f48ff71a243fd4e9f93ba259c74f4f218ade1e4a77cc705123223f446d861507e63be278dcced1e3629f26eec0e7059e0bec53c8a370e0a244449d883b123223f447d8913125e24b417c8a0903c6377406982c9058e09a47908efd06d227744b3876f0ed629ec3408e9f8dde1bb474f84d5065a0cac575c29900aa2bac4134f218d521dac3ae8a7c9deb14ac0648ef49e3f01541e887a910d7243c4354ddd94de377407382cf05f629e451b8705123223f446d88fb122624bc465842906d2078c4ee89a51e3229f478d87751d4e3a6c53a8f1d882a3be40e186229d373a540ea8e9a9db3076c3114e9b9d3630da753c5a914e2269c4ef89690cda19bc53b8ed91d4d3c6e35486b3185629d278cc2cf05f629e451b8705122224ec41d891911fa23ec489892f125a0da40f189dd12ce1dbc53d86810ed61aa474f86ef0dda0cb419584d51d8701543d38925104e0a6474cc26104be0b126eec0e7059e0bec53c8a370e0a244449d88a11076246447e88db11f6244c497890511960be45048631041e29d42e68ddd01a60b1c74c8a7d186e1d6c28d86fe9d3314642e6836913ba26943ab876f1e1629ec2a28eb30d020fcc7614ddd8c6229d407382cf05f629e451b8705123223f446d88fb122624bc465842906d2078c4d389dd134a25a474c8a7d1d2a30dc35981d50b5229c474d866d0cde377453b4e9b8b9a2d342f386ef0dda06dc1d18299099e3a6a74cc63114ea173407382cf05f629e451b8705123223f446d88fb122624bc465842906d21dac354860f03aa3a6278bc0ab056d21a649288689e2b19b43408f1399be29ea788c6390e312ff63378a7681cf039c5fe87671df93c3e29f871e9e1318e47824ed18296031a767c041022933be0bd839498e715a43a940e797fa3bf451b8bfd01ce3b3c6778a73053e3bfc53c85190e06246c46287d9122224ec450883b123223f446d88fb122624bc41882d707260a1c1b489dd12ce26943ab876f14f63c24504854501a60b24163826918e63b440c3818106aa214442a8925116e1e9c3dc8b4b00ee3c3637784b10ded31ce0e187570c6e269c4ee89a512d23c3453a8c730c453c3678586f51d6613241f984509e1705ac7764f098c6e269c4ef89690082045405582b9034e085c0f0801107b6103c063844d0c3a019425f84da99df2ff47678eff14f21c0c1438cee9e0f0fcc30e4f03808214fc08e4cef9dfa246447e88fb0ede29ec3408cee9df71c9476ec56f0e713b3e51b8bfd1d9e18dc77d831f1dfe3b7277dca371d9e18dc5fe89dd12ce277c4b4839502f63bfc53c82d70e06244c488891b125e24ec462883110761f64768821b0432069c0dd81c3056a0ae4164814101a6035c50480bf032a1f1c034890f08fa1ea402a832b14f61dbc77e4ecf946e2ff45398efb1d9e0c7c19a8a7b1e063b7653c82d70e06244c488892f127620c441d82b51dba069c0e1821b059201040698a089e0728dc53987711e0a29f450487210d02034c16a873b1262245c419883f056a0b240d381c304253b3e5398efb146e2ff41ca817b1e0e29e4381891b118a1f64768821b034e3bf4489892f11961dbc53d8ecf0d0229d478185e89e0f2ff477fc7711df93bee51b8bfd085227744b389df12d218c431c8a7514f217343818913122224bc49d88cb125a20c44508efb063e0cd4199833114f60b5c0348681056e0ad423e85e70e761d040db86fb028601543d587a911e2243c3e4886b07a2001c200881f017d3bee51b8bfd0c7229e4381891b118a1f643188a75072a05ec7688efd1d9f1dbc7678a7a9da300dc0208a0901a60b8c07d4ecf8d023b42073cecf0c6e2ff428c89a712d2039c14f82a1071a03a40b9801107b63bf43b5831d045a19742fc40e7946e3b3c31b80c917fa14644d38efb14f20b5c3828913122224bc49d883110760b240e182191dba01041ca816f01cd3bee4d385191e0d3b3e77d829f05420e344d38bfd0a3203940208a731dfe3c147678efd8b5e29f2767c9a701d205cc767876b063a29d4366822c9df729cc77f8bfd0a323bec78489a717fa14643ba83351dfa0e52784c9a71e0f0394782c53f0e393bf60b780e89df729cc77f8bfd0a32269c3b8876f14f229ec3408703122624bc4658efd14ea3c0c2f481a71df6086a781c5cf14ee3c06366876a9dfb2ff43b88a790a321c0c539876f14f61a044d38efc9d9f3b3c53c4eff9e023bfc53e4f018b5e2ff277fc63914f218c453a8bfd0a32269c3b78a7b0d021c0c77eced11df701040724bfd946e29bc5fe8a75082a18c46bc862314f2070c16b8ef98e0a244449d883b1def36741644ef58c46070c1644ef1845a0c725feca6f17fa3bc2775c2d70e0a246447e88db0d663bcc48a8917127e23ec489892f10621c843af834f069a3baa779c1d30bb2183a777c9df12d20c7c19a833306620ad453d8069034e1c841f28eee9de3269c4b48011081a14aa777c73b0cda17f2776c6b50d6e316e03b8c5b06a9)) (q (ReplayFast.packedGroup 6 0x10dc21c83a307a92eb62c28881865a1cf2403c73b0e720cb4195858300a90e2e136826b058908165628b4a84072eb41c680e714ba080c17c8a09146e0e2c1c782048f6b02dc19682b6840b1d5c53c8de9122224ec41d8915122e24fc45f891911fa220447d8913125e20c44ee8967134a277c4b4877509ae08142d486f50dda29c411d866d1d4e29cc3a9856915f6172c0dd825902c616cc0c3822914ee3974339834d15dd081626b82cf13ba269435486bb0d661ae43568a7514ee2bdc0c080770f6a243c40382050c3e18740e183f3059203bc21b420594ea0b3c0f189a5040a18ac3128a7307e610dc07780f305920ae40d781d8975b0e3453c820305f2282451b8de9122224ec41d82cf06d227744d28a7d175a29bc06982c7059209a42d885ad18b52eb60738a5d09ae080c17c838d0a921dbc53d8a79141228dc6f4891911fa236c47d8913125e20c4167836903c627744b38f1919da1bd4376876b047619c453b86cd14ea2eb477981d51e451eee0a182b684073bd453e8f0b1dea29f4101838d14f2039c52e8edb14f60cd426b87031232245447e891711f622fc3dd8f1a9e3b157453847bb934e25a435486b30f7629d2101c38d14f2039c52e8ef514fa3b6c53d833509ae1c0c48c891511fa245c47d88bf04063c6e37686f50cda0a1c1ca817b18e6172a101c33504063c2e2d78a6e9dff1bdc77cc66d0ea5080e3598a750d5a29dc354838d14f2039c52e8703122a245c45f84d7134e25a457b817b04060e5257bc9a712d2172c2d4856915ee29c23d6c055116e1eb276dc38d1dea3b6a628c6fd0bcd080e1018c510c493bd61c68a79146e039c52e876f14f61c0c48c891111fa24ec47d88db11422bc4537876b1dc7135c4ee8967134a1aa4376867114ee1b3453a83fd0c2a183475985d70b5a2c7a770c72317ab19c439d4af1946e0e3453c80e714ba1c0c48a8917117e246447e88db11f6244c497883109ae078c4d389dd12ce277c3b586a90dda1bd433886810d121a1c1438a770d9a2bc453a8ef305ae2f5418f82b5056e06e43ff88b70f5a01542c28edf8276172a5eac395032605bc2a4852495ab15bc53848d5850e086a3ecc8fb11fa23021c6c38d0fb22f521c6c96913be0bec3ec8ef514f60e3453780e714ba18d43178a7314ea0ff456a8a7d186e235c46a892f127624b447a8ee295ab0ff42e6896913be3bd453d86810eca1aa456a47d9871a3bfc53747d5922e21fc21b438d85f60e3438c89df12d2039c51b8a5d0fb20e3476f8a7d05f63bd453d8ebd14e63b84504862f14ea135c3ea4ef5866a1d343a7839707320944252815300d11f5616a85cd0e421a0437688f911ee23d448b892f127623343ea88d9125a24e42f48e950e761ce43af82b10b8a0b0407b4ee185f63ab276fc38d0ecd3ab629b871a8f673ab4376438d8fb20bec0738a5d146e1dc43b98a7d14f6135c76f85370e1e282416a87b3071a29d276fcee10e3a18bc53a438d934e277c4b480e7008a297426b8edf063e0ccc198838d00d2086c0d381c1056a20d447e801111f60f7c63086ec9dbf269c4b480e714ba135c51b8edf050e1bd447c8917107e004420d8ef49def070c777c0c905913b7e1ca80111dbe106c29547b3946e297426b89a713be25a43018ee10a6e1c3c50480450f661bd43768e43050e19b43408a770432086c53981bb15fa0784008828115711ece39089dd12ce269447c88f711ea245c497893b106620fc46c892d12721d7c1a6834f0b6601dc3d989251e4a1e9c0e18217034e0ae415a80b706562d2c02a85830e713b867708a731dd718d438e4ee18d021bb447c891711b230dc766c3f30a451f663ec86a90eca29f43598bd714e91f6635489a712d21dc453e86b314ea18bc3ddcc510c39039e3dd876714fa16bc07382cf05f629e451b8705122224ec41d8a6f0fb229d431884151de93a6e0e18ef6998f1c8439d48cb8b9a29ca3ecca6f198e078c51b842901ce0b3c17d8a7905f21eec3b38a7d0e0a244c497892d1062232c3828911127620ec48c88fd11b629bc3ec8f2491970c7c19a8a7b0e421cec3408a730c6e3bba3ecc1d506d228243b38a7d0b5229c43828913125e24b448a8917127e246447e88db1de6246c46287d911f6232c4d389dd12ce26944ef89691d3629cc6458a7b0e423bac3af828705820e6c0bd801107423b3274dc9dd12ce26942e68c371d363b847538a7a9dc31a04390873b0bce0cac436c3a310d9331e3dd876714fa1aa43598a75082a331a766c0fb01ee00fc0568ddd8f3e1e063c0800a90db1bbc3768299090a20ac1e887fb916e21b23ddc7bb1dfa039c1678a3705f629e43828911127620ec17c8a090f76034c16382c91bba29cc1b4876f14f63b843fd4e9f8ad215723fdc705122224ec41d80d3058e0b2413481c314e618dc48c88fd11f6244c497892d03c61fec53a861f0d9a3b3474f47fb8e0a244449d883b01a60b1c1648269123223f446d88fb122624bc418892d03c63bcc3ab89dd12ce16c43b583551d3e214449287fa9dc31d5c0e1863706d227744d286a91e16187c53a47bb81ce0bec53c82f9141228dc1678ddd14e618dc5378f1b03c63c7453a8ef914fa29bc5398a790e0a244449d883b123223f446d8913125e241421489a713ba26944b487751e4a07547708a770e4e38cc2ea85b50b66) (q (ReplayFast.packedGroup 6 0x1e56340879498c717346314b1f80522c7a58cc02b16313c4e1778d649cab003c72a4c91806a32423bec0190ef938fe2e68e3e8f0f0b9c3c3430b8eda0c2a788c6ab18b1301e2ea8c069e070bfc7814c6b85ae31aa77ac2dd0e0d2cf601a8b3c81bb00a406e418d8122063205fc017017d0a660498298837300640dc40df8052037a06dc02901b5076601581d883af00ac0eb4405805a1012204c02d0811101e016840687a7006c1e94b4380362d0a1e8c01b07a10f5600d83d4807b005401e403b802a00ea01fc015007d3b463908acc9d931c843af4b398e462ce2726c6331af1323e3b98cde978f026c5e34c53806a314a646c023191d2d160118c8c89bb027426e4427806a109a20fc035083d108e01a8422884b00d42124421806a1082023c02f008d137e04e84de89b7027426d40c3803e030a062c01f0189031e00f80c68547026c15142a781360a9a154c09b0551010e0178042833702640cd4045805e0112118c2311689065e04c8196966300d459840e38062038a072c03101c9077601981dc81d300c407443eb80460faa152c09b0549066604c819883bf00cc0ef41e1806607821f7c02307dd0fb601183ec87e3008c1f841c1804207020dfc021037d06f601081bc9c6702647644d93803e3b42675c4951b25325e0118c968efb17342eb85d9001606e43be89210ff12f1e12282a495eb062c173837895bb05642d18067067d21fe020811c87071ab449f8e5c8703107431240e7870629e41c0887f01cd24e663c875e87070e041c18bd6922b36b43af4905925e241471948db88e2198a1c0ca7511b629e4073835d14fa0e0c4ef834112d2245416783810b522e5c53887210e4e29ec5e38a76922b29d446d8a7901ce0d7453e86b307060d0449c8a7b066a2b745398f150e9a1d3c57a8917122a3a943824af593be25a447c893f0dde39741438a77073e054c5694add81ce0d7453e89a713be0d641ad808b146e0d04789493981ce0d7453e86b3146e0d043908e4d0ebd236e1c182fb11b63c4452e48db87060bec75e8a7301ce3c541ae8a7d0d66135c37688f5127624e41ae8a7d134e277c1ac835b01160d043af8e5d0e421ca453b8a7b14e20cd42388bdd15ea236a496c1c311f70b141c2cadd0e0d0e0e1c28a7901ce0e0c43fc35d14fa269c4ef835906b6022c1a0887f14ba135c4968703122a245c49f891911fa23ec2d486ed1cba29c43368a77166711c43678662925b039c1ae8a7d134e277c1ac835b01161ab453b86a90b523bd243fca79082618c46758c791cba16bc53b8a6f0d9e30aa1c2c38301ce0d7453e89a713be0d641ad808b068225a43b98a7b0e4221fc3af893d125e24b41c2862f134e277c30e8b330d9e29dc3c985690ade3c7243fc0e7134e277c1ac835b01160e0c317896919d60e1620c80108707039c1c18a3706ba29f44d389df06b20d6c0458341070a29e443f8a731e270b5c53a89df12d21acc3828915122e24fc3af8e5d0e421ca453b8a7b14e21a4423886690ea608a457d4ef594e2394e2388bdd11b70c6433548d988e2131a43fca75070a29e40738a3706ba29f44d389df06b20d6c04584a906d2078c4ee89a510fe297435984d70e06246447e88fb11b61bd43768e9504760754466c5b51d3921fe073835d14fa269c4ef835906b6022c43f85af14de14d42088e5290ff16bc537886d8822148a41fc2290cd10e1653a80e7070a0e1c51b835d14fa0d641a0836903c6269c4ee89670ee629ec35987210ebe24fc49e8941122e24bc47e88cd107e21fc46c892d11f621b453986350e3a3bd452e84d70dda19b42fc83bd0872078401b82189deb35e429f8a6f14123b8e16a8b0890db1c843598e950b9a1a045a68c3703aa1bb42f3873b047a135c4364edb876a188a473c8fd11cd2d8e20a852a95ef010408f4ac583862d8a471c1bb0435228617d8ebc90770c7432f856490670ad4418c91710651e9e4898751925e238a1c6cb5d0e0d080e3498663092a17e2100c0ad01ed039e1c68a7901ce29743a882f9141228dc6f48911127620ec48c88fd11f6244c4978831059e080c0f182010f4d201e11b82b4840b2b4c3a64201871a29e40738a5d0ea20be45048de9122a245c45f88a104061aa435986ad14ea29dc1028a7b100e0834100861e900f0cd41cd817b09ae2bda102c8a1071a29e43a882f9141237a4489892f125a27744b389a50e421ae435d82050b6a2b1440347b18f6201da3a8ca37071a29e40738a5d0e06244449d883b123223f447d8913125e24b4450820313ba259c4d284d705ae1d4437686f5050e3a641cb833514f616cc1024751871a29e40738a5d0e06246447e88fb09ae245448b88bf122624bc49688a1040627744b389a513be25a435486bb0d721ab453b8edb050e0a8437b866d0cc6081453d83350ea20e640a9849715f61672102c7210b6a2eb41024edb873a05ec57b4b4b849608b2450c38d14f2039c52e8a7d11420be45048a371bd2244449d883b123223f447d8913125e20c416782031b1e078c3d34af187fa3aca3d3ca0906d227744b384d70dda1bd4336823b1d320a6441389250f4e3c4c3da8b4a9143039c52e838d14f228dc1018edb066a29ec16b8705122224ec450891911fa236c47d8af114de3b8c3b24edb872e0a1c26b8703123223f447d8d8f0de93a9e11f82b498b7) (ReplayFast.packedGroup 6 0x7ca801cc8915a60cea800c53f1fad3ffe2708a8a9ffb2e8c3bf4ffb811e024c0fb4ff9879a13f437e8b4e9fef098c13581f09fe31c1c4898b9f1fe13fd61d48dbe9fe71c1c4898b9f196214147ce83cf19893fc63d88df9158633147d683c30f0a3fbe27380b519610f0e27283c309f93d3e163838b1e9e03727f6c4fd1fd70ef43004fe9816a14027f3c3cd0bdd3f962998f5a9fc71acc5294fe192ea1a44356897c9fbf1ab454d4fdd8d5a29527edc5cf15093f661e685049faf18cc38b4fd58a6e2552644c59519113f4e05d8fd192da2554756c2fd1d593f3e29f8f5a9f9b1bbc376828d1e613f2e27285db0fcd307605d8af5183a0ada7e4c18306f13f1e27087e69f8b02f415b4fc3801e00ca241c651090619627e0c6950c013efe01c84389f7b1a0c26a86ec9f771f1405f4fb98cda0ef42f74fb7836a17ba7dac0bf0f8e37e2748c74f0e963a442b04fb38bae3ec62ec8ac69f5f0ed42954fad8b0215f45764fab857213e637e84f90bd53ea60d481b119fd3e9e63a87d69f4b0fcc61b4fa3973a0ae27d0cba50a093e7e05d8ba719793e7627284e715c93e6e528862714a53e663368d1e9f2f13c43c24f95807237e421b843910ea3e4e1d184089f23135c35686ec9f1f27b44da8aee9f1b303c60c85eb1b160ae27c5c5db1f1313bc6df4f878396071c5634f858a62143a7c1c2ed0e0d3e062ff85f904aa06f27bfc2971241324e3488c931cc61d2a7bec1cd1a213dee26b8a6699271a743a6825304921804332866907c2130c6494f6d89ae3db27bcc50105723dde1de8f75834e17fa7b9c6910e961d342fc84a11ee305642ce4f6f8f121f3a7b6c6270c6629923e1c7c3017d3dae262841e9ed3189c30e4f67852e347a7b2c3e107753d8e33a8aec9ec30a3437a4f538a7a3d4a7afc7c70f513d7626b84369eb718b438b4f599ea216642cb8ad317721d327abca810b4a2a324f3c9e7001e2242203c3d3001621ba1d7c3af095a13fc27e80b5085612142034f558b9a173c54786cd15213d4e17e871a9ea31d2c3a7833d15a5101e1e9886710e22b942ec84069e9f1f346fc4f4d831a1e343f74f4b801621e27a4c57d1e8f0f3c27e4f458b9a36fa7a1ca711e8316945374f3f85d20bb450e4f3d85da0b5c50d4f3b9e6a3ce62d48f378b5e29fa79aca8b1e67169454b4f3189aa133c5774f2f950a2a0c39186ab0ca13cb67968a1b05ee280a796c2e305c22802795c2f7007207da794c56f152d3c9e01a80310a4d3c966598a009e471c943918a909a2317546884f1d8ade2a4278dc0e30a4d38c67188f19955e19dc5504f15955e2aa476ac6ab0c9d38c655789c71541218643089ea9b6b381c33b85e6978f22dc45489c78b9e179a4e1c0211c6126fe26b8039086d26ee5508a31155236d452349b79aba0b224d9c3d90895011e04b8046935f26bc50d82db140126be17882d9140526ae33886811535269e50680d31475268e4cf85a10a1d267e28a81570a1d266e1db83dd1319265e30f8625087e190a4c9c035006618924c6c66312461a9a4c2c91f0c012606662815f0f6125c629c894b8c5a1c7249dc1b5056924be1f0892988e60eea493c539124b18cc38e49238cc6092c335492183160bc41bf491f848e06f248bcbff06ed00464b68010921725a4485490992c22422483c95d120d23f64c288fc91e3260447848c59312231245bc97d116d22ce4b288b2915f255445748ad92f222b2454c9751151224e4ac8892912325c4448408b92a2022a42bc94f10ad00be00e802e804b2524012490f80423b52486c271178d011e00e8046808700740214045803a011201ec08f007900ee047803a807f023c01f403d804e00f201dc027007500fe013803e8117252c045400f801e022a008c9ab0021242e4d380109213267c00849079336004247ec9c3002123c64df8010918b271c00848b793760042459c9a3002122be4c98010915b26dc00848a993660042449c997002122464d7801090af263400840818102004203fc07f002100d601a8010806700cc008402f805e0042012c0250021020e0418010806300c4008405590ae0152005c857001520b642b882c9003215c40047a390ae1e8a03bc8b700ed1e2e45b878a911b22dc4464877916e21da3d5c8f10f551e36478878c8f1323c43c44785921e1e123fec90f0ff91f3648787cc8f8f243c3e347a1921e1e82396c9250e59222649288889033249440c47c5924a1f123fbc9210fed13ce49084f2909f248442748179242205a401c92110051f9e48b87e68f83245c3e047b7922e1eda248c92f0921069649781a4815324bc0544865925e22ba3dec93b0f79218e49d88ac8f7f218c3df47af90c61eba3edc8630fb50ece46283b2828f23140a34823918a22ca410c8c51151090e47e82428e5b248c39647f7923e1cb23fac9290e591fce493872c8dff243437f47f192161bfa3f3c9070dfd1f9648486fe89e7224c2794491912212421d9c865076509be411826e8487208412141a58fe606923e0c7f503491efe3fb81a48f7b1fc40d241478fce051a3dcc7e5028d02a63de80a88f6f1efc05447af8f8202a203bc7b900ed1eae3db807680ab1ebc02a47a98f5201523c6c7ab00a9002e3c6800a8f171e2c00547898f12002a3c2c7850015238639188e09693173c5a440ed85aa03b2776c6b31dd9))))) (q (q (q (ReplayFast.packedGroup 6 0x45ac4b0832512d215fc8c0917f12e946064b4857f001a0184010909122f219b447b8bcf0e8145fe34084e1129e252400982d1064a1d044988e8110661dfc27e917da03e06dc0d780bd22f70f3c1e38ae0a2f3008c0068061004242442ff86330cda18d44b28d1f052e224a8bbc02300420c948b98740a2d725b48b5877122eb16bc4c451738cda1a043008974a2e3240c495516f8b5e1d9c4c4516ba2d637bc4c4516d8ee631528b3d167131245ae2d7896ca2d306640b68560a2cf1db4710ce210e9d45962978e26a2c71aac3065161836e38028afc6950d2601a28aec1cd0bae0b2406b87849c53147c7148612a2b70ff401c861322b32d6421b5157839a034c1fe8039103e229c4558be10fb639940fa80fb06e20b2a843c3fd0072207c8438436a2ab10042018ac696ff1d343a585fb02b22dfa8a9c58f0e9e1d2c19b8339094601a28a8c12f0ac9453e0558512a29b0ed4213514b81a628628a4c8d70c1d451e2e68d891c360734464832516a22b6c30782c9228b0b140b38eeca2871bb48a0cb890e092f0e0e68bc2a27f09940d18222a27b0a5c37a513b864a0b940da88329cd30d1c7348ed0a27334ec89bcc0f11ed44d62e78d411c0944ce194818506fd44c61639117068a1ec2897c47f07a144ae6a085e695bf06bc56f512786561a3439d50cf8ba636fa738c7210d02173435990cf0ebe449c895860d18c639c446b8d6d0036122c6078bcf11f22d3439d90ed0dde051411e87ad06d620ac6c48298a2571c842e68681005a44ac25a912f11f223dc6368d6d179e2d342f38c3f1d2a1ce41d1913110e6101428d87e6a263122c0ce88690f020f4427387e6a25300b4894512f8e421acc86784b5225600b43af912702d6173434090ed0dda2dec43c912f0bce2c2c49985c30e7144be25a83a30b5e1012867c6b30b9a1c84340893f127a25046368d6d179e38ac5a685e7187e3a5486787390e7643b4377823d0916097c0a28aed104e3b4414c512b87fa0fcc359912b21da278447c8c6d180638f44ee870313ea44b62978522a2571acc3408d21005a1acc2e687210d0223e447b88f518da2f3c5c98b4d0bce30fc39c873b0ebe08f41e58145224e44a6576911aa24f1acc340826904c23a54892cdab0ddd448e56d8903058e0b142eb80cb019e2c62890c6d70ed5447e3b88eaca23b05cc071511b896a44660b58ac2a22f0b1c13482c887eb13ac1fa851ea22b02b415b51138c6e4446020844e95d31754574510f801e00c2886c4c518a5442e15c8b9d1709442604a808f08722762883c5b915012d7605d8de916ba0ada882c1a10371304e609892aa20702ec07c5101816a1e12812c017002a07bc5b8902512a543fe2eb87e6a1fb1a0437650fb97621fc2653c2e7194d43e621e83b507d943de1dc84c1083d38160da8e04a1eb2e9428050f39c561bb2878c027005626c4877c1b503e543b604a80930de943ae35d875e97b71a6c5ed50e99ff606d44f450e7879210c2872c8f70dd9438e4b689e3191629fa870c02d0052147a86fc7b121bb1e7401e50db879e1a0c7db50d98ae613f286bc2ed05ca295a86ac5830d0e1ce2869c2930ded4346344873aa19f3a543408d83169943361de8d50a19715a43d250c985e2431e0c5837ca18b17640e3860ea0d741ac33250c3876e12541f650c1a0b6145a85fcda10b9542f631983e70bfd42ee1fe8430a1731a0c34290b78f421ea285ac37f21671e6446350b1a10e10c2857c1630b9542b626a848d0dd93fae0d38feaa157138c27e50a98bb61e12853c3e7214542960558516a14714b428750a1813e037284fc5cd15512c3e0d38b0ea13b14c4289509b84c207d284cc58f0a25425e41882b6924b14fc49250958d0e1bb2849c4d7143d42462fd86010c660faa847c2eb194d423661d82b6a1170a4c34486eea1130254798508798ce21ea842c11b023a05440cc508389d236fa840c1c31d2941fe26b86b30dd941f63168c2aa0f721cc202494b8a7e252a83cc7430ab941de2998acaa0eb12f426d5073898211da838c7c7017d41be300906d923e19a2835c91f0bf541a626b8fbea0cf19b47f550659556173c54e506389a619cc3765061a0b6159282fc18d0f561fba82ec3bd1f7d416e0a580c2a0b312dc21850578296145a82ac0391f2710dc7c984389ebb00b40138f5d1341414e3148c2aa0a31a443a9504f9f5a2b0a826c48f15d9412e1f98436a09306a415c50478d221802822c1c312322c6c30a50438d763d82820c53b20452b562bf8ad4a07f0f9c28a503d8d6629d281dc16702c203ea81cc16b206f16b45615035906a31d42184c6b98d6256a7afcf5f017d40ce57690318b662b0a817c6bd154940b60558e22a05714bc29e8a0aa0531fbc0c640f1802e005407880f8a04f0f9c2fe5025906e302c07c502387ce143a810c1a915c1407e27380b509fd40663d89019158502e605c80fca03b1d3c3a6869d15f502ce3d88ac31f5a404465884fd079e0f1c66280b30f01406e1e68434815f1ec45618fad015e404465840af817202bc80cccc507861e0280bc5d30ba21e0280ac169058d404e7d68cbd2023139427387809ff320dc6058bb1106a31d458580bb00720f347fc8c870b9210e2807c3bd0bfd40367b4841b167d402e3d88ac31bf21e146628fad0785402641e8dd0a00f20340f85005807a) (ReplayFast.packedGroup 6 0x25727e8cbf7001a24ec47e8b5522ce45944b4877312c2062c05d82e70eda26240308021079a135c4ba8fd1212223fc3368fe10dd92fde006893b11fa2d548b3916512d21dcc4b0818b01760b9c3b68989004601840108bf712ca135c7e98975212217fc3368fe10e1e1bb47e888fe9fa7459c8b28969001a24ec47e8b550ee6258417380bb17ee25947e987130e1e3f5444990bf836a3fe67fc82b89fab017c00e8021042e086c13982a49fa7459c8b28969001a24ec47e8b5501761dcc4b0818b05ce2fdc4b284d7184615f42c0876d1312253c4a480131fa223447e981af036e33147ce895d0a020d1c5cf90089fa3302c62580f697ef003429991910c6618e43168975112622b40da910a96ab459c5aa8717001a14dc457871922ca25a44e189750a660b3c05d893b11fa25941e68bf719be256417d89610316257426b8fd118461aa42b4874f063e0c2460e8765068e26227e8c4d7184615a43a5874f0cda0c7c37682b71072240266fc965193b06d47e94b55801a32744ba863511262d544b091670c4e22b449d88fd004201848b290910d2225f435585d50cda241c632c297039a44943074b55a2ce14640068c9d12ea18d44498cdf0c4e22b449d88fd004201848b290910d2225f435585d516aa25944b48fd118ca0f2405d894f1292004c4ae8335039a1d3c307856911ae23745cf8c19181613fc15b82b9190e04f47d44c65a2ce45944b485191fa202ec0068c9d12ea189c456893b11fa008403090910d2225f435585d50c6a224c4ae8335039a1d3c307856918ca235a66fc00d05ca0bac7e88908993b00348b38519193a3f448ca8b5512ca459c8b289690a3232747e880bb079a003449d88fd17ee3f4c0da89590c5e22b42e685e70cda337a7e9c3cd169e0ae437e90f4993b258464e9167059e0b9c7ea871a993b2d544b2916722ca25a41e6800d127623f464e862f115a17347cc88af01762fdc2f3866d0e961d342b4831f174614125fbc8d111a62ec441c82b717ee14127ccc5371b770bfc38d4c9d92c22d544b2916722ca25a4006893b11fa224c0da8297193a234c607883911ee0ad418f8f990e9932760da83cd1f6e2d3c33686fd0e961d342b4831f19392d56006893b11fa459c29986330c7218b438d8975112622b416781b516aa234c6c4866d0e9a0c7c15a895d066a20d40e6896117c2313e14b81f096ab0b3c8b3916512d2146440a8839057202ec7e8896112ba0a5c0e681f09277459c8b289690a32003449d8b55189e22cc31986390c5a25d444988ad036a39c43408b4d1312386c46983251072242415c87711fa5313e8bb8b551276459c8b2896900ba007c00e916b12ea36ec388857f189e02ec4aa811f023605ec0b781990ee22624390868109ae42fc39c4dbba2ce45944b4916b12ea0f348bb8b5512761464006871b1b760c944848fd105f602ec4498c4f036a1cdc7d185ee9b77459c8b2896922d625d41e68b5512760034340919d0c5e224c0da8dbb1f6d4676006916722ca25a48b58975079a10a449d88ad0c7e38f417f88d1115e2ec405d91a0a333038c8cbc087084145e639086b31d5d45ae006893b0c4e22b4010806122ce4594848866d09ae465c8bc86ed22d6242435987711311465e006916722ca25a42bf802100c2424433688f7179e1d0439c83250e4224248c28988a2ef2d5449d916722ca25a40068061004214cc387853712ca22bc05d857f189e25d484886270cda22b426b916b11f223dc7408bcf230613fa8b5c00d004201848b39165212219b437686a90d6645aa627c00d079a141444d889f161620e415c81b512b218bc71e88ac96ab2d54167893b22ce003438d8c4f12aa257416882d31212256488f86350c5e46644c44c4f85d6313c4ac863512e9313e00682e705d624244ac87710c5e465c4c44b55a2ce00345aa493ba2ce003449d82cf0e3a2d5629b9195115d24ee4e1897522ce45944b48023003a003449d8533089e1c741f98415115a173462780bb12aa0bfc17e889312c225740da8325039a2d5415a4c4f8b9a00346278893036a2d5c4834c4fa2ce45944b482fb12c20c9415b8831126215fc8bb493b938625d48b3916512d225941e6893b106e2ec48ce8c4ea343459c8b28c4f12d1467e13c81dca33b259449d8831126220d458589c312ea459c8b28969079a253c4a4800d002602ec05a80bd12aa14dc38e82fd05fe2584449832522ee3edc6b585870d1a466e2e88d618ba62b8249dc9c312ea459c8b28969001a358405d89550a6e1c7417e82ff12c2224c192893a9ac3270c4ba916722ca25a41e6801d001a008415b82b9064a06d4484895905f6086c143857f0a0a1a046b04dc9839a37228ccc975232f39c4456519585aa241a8c9c1b5052e45fe419885d06ed459e4b6800d22ce45fc47e519180460074030844f20ea114a8c7c3cd036a22728c6c6cd0ec9462e0e68892a2ff00342d785a5131222443b68d750ece0a0c1b283170116130c2b35167a2ce15a44b6805d001a018439785a31c4e14e429e8965115e45fc4ba85af13121a0426b918512c246260c59187864a172c6d08740a30b0d743b88766a3071bec39c518184da2bba8bfc023001a00842ff86010c4e18d4387866d115a224c1fe803909ae10dc73788f90dda16bc354916b8ec626228b3ccf7001a459c47e896d12ba)) (q (ReplayFast.packedGroup 6 0x2464715894f1292008c00980210dea1bdc1c584b90cda2b0c4b6c60115da1a0c4ba4961907646847ea891d0f320a541908376803f022c011801f001a389c28b858f0ad222442e5818b0b4a46a241dc00d23423f540458341107626243b3876b0ede1aa44b0896d1fc245bc2b4917692db022c0068023003e135c459897d1216389c28b858f0a5a22442d2896c92fb20ec4c4808b06821d9c3b789610686253c4a48345001a133c561897d0df61dac354805d11e246847ea89191c56244c60c8023002600848b586ef0cda18044ba86851e623eb405e8cb0a2d7253c4a48013052a0dac7e28f3092fb003441d898901160d043b3876f12c20d141a1876b0d5246847ea89191c56244c60c8c0f1222008c010897d12d245bc26784d722d622cc4ba85ff0c0218dc3368d3b112545be41d898901160d043b3876f12c21dac35491a11faa3f842b491aca2d7253c4a48ac30f6245ba7f0c91b1186246471586f506e2172a4bec83b1312022c1a087670ede25841a1876b001a46847ea891b11862444011801f1c4e145c8d3856912ea25f4481916b002214b429889651bc622ba4bec00d0b9e173445b86cd12f120ee006808b069a0d1c1a789090eb620ec8d08fd51226306460789110116253c4a48023004225f435c8ac30f6245bc4ba8fe10c0145be030894f1292004c8b790170d0a1a0c4818cc5202202f467bc1af057125f667b856923423f5448889191c56244c60c8b9f181e253c4a48023002600844be860112ea16cc7de8ac30f6245bc342910b017a33124bed1a11faa244467b808b066a246458d8e2b1226303c4a789490046008433687430dda12bc561916f12ea17fc5b5897d22e6135c4b25173801a45ca67bc08b066a46847ea89111226303c4a7894919ee1d4c4b4866d231645bc818518b81161d4c336800d23423f5448c8b1b1c56008c01089751fc217fc82886ed12fa135c4599173a31618a468888aca2df01844a48013202e240c2f481af20212576147838b0ddd022e006805d11e223f48b9895d05ae3f544898bcf232245bc3a08721064a2624484835d0ed6003447e916f0e42262402e88f112ba0b5c7ea8913179e46443c988b722e61d04195832d12222b6c48c8e2b1292004c35486d50da61bbc376808b1d32057484451a5853e0a128b7d173001a01744789191158101860068061120d080626b85ca80c3003402e88f105ae003410080d7019600444aa8061121614c47134061801a017447882010196255406b8011013e029c064802300c200847ea8913173e32c428085690ad615fc44888fd0a4a14ac2ae8535098211dc4b283cd208e25d2100c00d04023f544888adb058e0b241a091af236222cc8d2890b1c4e14b48b7896ca34b003402e88f104023f544888adb058e3fbc0068fd5123238ac4898c190ad215fc47e874f0e960cd48d251b19faa244c5cf91b112d2139c1e68fe8a34b19b48d28960a3630d04006805d11e2008c00f85170ad21d9c4c4893b0eb636f447e51af86823f5448c8e2b004600844ba85ff0c0219b48c5896509ae1bb435487650eba26228c5c00d0c5218dc8c588aca34b0d041a389890eca1aa437780b506d60ada1c8c0b5056d0806006805d11e23f544888adb058e08048d28969072226247f791ad86821dac354800d00ba23c42b5857f0b86224447e91430cda46ae5938752a34b25a4006805d11e215a47f74201801a3f544888adb222e0b1c48d8c0b07222624011801f1c4e145c2b491a712ea469447e876f0b1e258444885a5002214c4457818b040146a64aa8531002146967ea8913179e303c8b987390e821be42f4823d2349469e011801f0a2e15a47ea8913179e003401086010cda1d0c47e8741065646961968341001a01744788949002605ac3b590890d52450a8d1caed02d22b0a8b9c023004245ca8d0c00d00ba0b5c4784391801a017447882d700ba1d5c3ba800d072220ee49d890a8723003402e88f11faa244456d8913173e24743ab87750ef20cd427380b50a0232c42b4856b11221d4c1c8866d1fc2170c8a143918bbe018402f875700ba1dd43bc83350ad21d4c35184e7001a0f3427d88b307221ebc1638121068220ea1c8c01f003a003406480d7019600444aa8535022e0e4408d498f836e263a8cec34d07161d7a8cac22b0cc9464600685690afe45de67b890aa2d7008c00f800d09d21384448890b22cf163c28b51659f3a240c2f18500a24b13ec15c510b8572179428250f5830e172a7eac00d00ba1c1c4784fd18e4232a2699c27903c1337e16b890697ef10544bc4b55836a270e69987049277008c00f800d0a2e163c2d4889080bb459c006893b11fa2d543b98bf712aa14dc02e87112322270c4b2405d80ba007c00e811f023603840cc49c3a2ce45944b4800d127623f45aa84d708522fdc4aa85370eda26243b989610a32253c4a489c30e3a25d416782ff112625740da8297068e337c05a80bd1fa20ad41908fd51192234c6078adb0f3223dc163837d0dea057c35c8f4e9fab06d44a789490026436c8cd8b4e9fa717442e98ae49fa330648044cdf836a3e8c66f4bf796aa459c8b2896917ee3f44299870f12ca270c1e689749fa300347e888b32322459c8b289690176003449d88fd16aa1dcc4b082e70c6618e43168975112622b40da8297057220d45f081f1039a) (q (ReplayFast.packedGroup 6 0xbc71b85130a1e0ef425183ed246a2b4c92388b70e9e48f4228924d11e231ec674524d801a01fc018802f0ee61c440cc811d018548d600691ab247e143c251889107da0ef428988a90cda00d401780c102aa22bc3a7923d08a249344698b0b0f32246438188f10ee61db431c8909118a224c14b9235219149362f38fb70b9a224c31888aca47b003404184da9123003491f91ab01061a4434d8477112223c491c80110aba48f2924c6ab1a412246006923f23561a6c041869108ee22dc71b8bdb006600c401a852b0aba004444884e90e564924459870312322c6c78888ad0c4617c49265249801a00d4017808307ce136c22687030c52244c48288ac978f003401880350a56004491f91ab0cda020c71b85df178e13a444885610aba126423b8ad30296145c28983ed18f646b25e3c00d0bbe48fc8d58e37178e1c0c489924915a61a5c1f6924d8a2e143c0068031006a14ac380924b8182151a924c00d010622dc2e78dbf0e5622442ae849908ed2f1e2ef923f235619b49248e930e06244c6078bc7077a4912924c00d006a48fc8d5866d006638dc56992490a26143c06083bd115e37a44898c0f0bce3edc2e68893115a18c43115249801a38dc8d58ad3006200d42958011247e19b43818913181e46b428b814b0ac248f28d6c00d006600d41de84430bce188c8d6524784ae1a8c74983e3248b143c28b92438a76030a41dc83b0e0548fe2c7923ea35700340188035235614ac00852418a76045a91cc00d247146ae8d5858f247946ae8d5923fa466004491ec5a5112148ee24a8474849f093c15252398a5e3c9a91bc2f5031646d291ac347120d48ce0068031006a14aa918c681169948be0ab859d0a1a14242255225801a4892916c153032d48ae16b8e8ca23312bc88c522980ee207411852278d9a1892912c6a90d66264c4565223864a1d0256fc3cf078e2b7a910c4b50a3d487e0e58ff70c1d4876068816301ed486e06980f697cb2f94280521981762eaa90bc6d12329485639d86f90bd1484e1958e8c97570f345d58c9ca4230c840db82b2a41f10842954291852206cc0f8520580724812906c3410ecd482e3ba8398a4130f042e885eaa40f104422647318df61cc470c520587ee10d2901c31f15e9480619091ff851e42228fec57f1aa147ee3b98718a3f3138428f51f78bae17643c251f58da61daa8f9c297064a3aba8f8cbcf10b547be391873ca3db05ac62e51eb900a075a8f3c26923cd47a60ce82b4a3cf097c1bb51e589ce36fa8f1c09f15c147861e68cbb0dfa14028efc5cb23bb1bac1bf51db8aea1c9439e51d989c615d427f51d7852e475626b86f4a3a703248d951d186420ad48e7c23706ed473605a87ae84030c8c15b81430401472e2bf8fd0a39342dc01d51c78ffa06e28e2c4b50c1934361688931126e20c46b88799056a343416151c390b647065e78ca8a37f08ac33551bd85060d9a8ddc325068e0b4449f8945237320c46b88799056a0b140f291b7864a0dda66ac2d119a940860d890209f8b0c8c7e251b58e0e30041bc51b382f6045a8d8c6ad1cb946be2e88784a35b173445651a98c5e1c728d3c781223546861a38b96a3231cac2ea87f0a3170c9405d857f056e20dc4188bb1126213fc37d8ca8974702ec5d18cbea2ef1c6c38b8635060145d63408740a17f02ec85f5173836a1e528b7c0f919f20b228b5cadb11754346846873a9fab077430f4e2783ba1892361c6c30f6135561a7901499231a2c7db848b0e710496050812497ef0cac8684be9869e033c1634bc58e0e26266aa851e92f3172c07e84d7007d25b6197878d1095259631585fe92ab161c39c4951978a0ada4a7c3a508b9252673282c892772b6c164483b92062442045c1cd05c22fa438240618d5617545e0405d84ee0a8a009c3410ed500360068907001a46847ea891115b620ec16389510116004c48480c912da0044295806100ba2622030c76f192101768d08fd512222b6c41d82c700ba16cc0b4806080bb03ac006805d23423f544888adb10760b1c064896d00221494295808b12921acc4bc8415127615224a4c00d00ba46847ea891115b620ec16380c912da004429583f30a4a2e4c48c8b1b01161d7c37c893b0c1a2fdc2a44061801a46847ea891115b620ec16380c912da004429289191c5601844a7894912aa03747a785350f9e25943d5897d89ae25d674c86f492db0034009890922ea392c045496186fa04f41bb4959851e0e2c37a4487890a121c6a84023803a0de409f801f82761dfa00ec14502821dfa009c96106d200348d08fd512222b6c41d82c701920b144a48013003e135c459801d0046422406c80cf0022255402fc5350a49008e41d91a11faa24743cc802183120c8c1bc401d8386017c00e802104b607240ea82a512b225e43188214803f20ec8d08fd5123a1e6448c8e2b0116008c2b4801f0dee0ddc4b4c66d0f49007e8d08fd512222b6c74c80230ad2003402e88f123423f5448d88c3003e25a44a7801312c23eb44888adb10760b1c48e8799011625240b485c515860de425c831f1df2450a011c00d00ba23c48d08fd51236230c00f896912c2244456d883b058e0b144898c19173e01844a789490046004c01085cb02c6062c0c489751d320dd415a819d203212e42d6914301ba19b44b687ca92eb46847ea891115b6) (ReplayFast.packedGroup 6 0x1a142c08aeca6430f34046894d0ba20eb49048cbb09fa08fc7d653138bbe4c4c98c932113960bfc29b92fca6434c642ef931313be274c1a3898b011a25340c582db0b6616d4990885d117e0de41be8239051e2b0c7d685cb06463cc2990c9d305b603ac03c8e6f2642135c1e6843107e64c8e071852aa64320c473d8e8103c648fa98fce390c394c767d6879ea6371aec37a5313a6264c5c98cc5af13c54c5e0f3809b012e01ec02c805b250614bc71183ed076a149c6d8871d03824c5631781e104214c4e0f380570a7218e438e82ff0b5e278c0618e22a6230b444e9530f864a0ada986c26b15854c2e92e89e693370f844cd53099316023462e53078dc61992982cb9f1a354c0e2708e18a603162439e52ff8b0e0f2427e52fd8132025c02b80c7023d4bee31589cea5f3262c046894d24bf0a3c92f52f78d120a5437752f59222319c4898b9f0132025c6e6877f0a3e02ac0648116a5e717e4300820b0c814bc63138718a5df18cc4ed52ed85b602ec192895125b54bae35d92e9869a3b225f7c03905e22fba973c66d0cc54b9649f893d1d022f3c27e92e38e7231861de8c60a5c330e48ec52df834e07ca96ec4af09721bb296dc34716114b66239855ca5af00fc07e4d959b2a0dda96ac29706fd4b4e0618516a5a302ec4e552cf879a4b225aec2ef16b94b3611d8376a5970d1c4ff52c98e062c8c2f552c78b1e1e6a962c4d713b54b0e2e4837ea58335444ef52bf8cee17a295ec94d011a1ea44c592bd038e1e1295ec98b011a25343d48cc50f0a205c11287be994b1a046524e858ce23a1295dc5a525394ae63898218a56f335c4fd4d058e261c3c10d478393e61e0c68252b5863e0aca959d1f106f14ac62bf8792a55f1db44ff52ad9c8615fc955c8f725532f3c3c952a789ae0f3437691370bcd4a962bf8ca3879a32842f386fb19454a8e05580fc9957026c04c8caaa3571aa436691ab0ddd4a863808519253e4a841b48302a54316bc4ff8519253e0be44eb82cf25420c944fd832306420c7c382891115b6335448c8e2b25464a9c954866d25494aa630188cf0ea54a9e18f82cf254a19b42fd875303f636343b0861ea54b1c144888adb123238ac4c5894d12ba42248a186f70d520dac5f8861ea547262c4a6874d0cda1d8c4ae86a921121bb2950c70512222b6c4898c190136026404b922b056e069c05582151dee045a94fc099012e01e494c529d8aba279a94dc3d91c6d4a66074811ca52f11448a68452a52b1a4c1ef8663098a0eea949c33d15a54a46337864e91e72dec479528f86c64a3636a876aa5170984875528989f60ada943c2970e0a2e2437752858cde32ea941c52f0a1d4a06252815900d13e5e2778f96a4ff0cdc3a6527d83b6187a93dc68b1a1549e63b78c2d24ee49cc1b08766a4ef1dbc36c835f0ec949d601c8e05182210da939c9d3001e241a938c75f17f2058c1318ac2a4df006c00c85eea4db1c145918ce8a4d7272c00788aea4d30b44162526788863232932c33513ad498e04d809724c3085438a8210a4bf0a545775213836e484a92ec55d24b711cc71b52598cda1b9c3a99255863e0dfa929c2cf0e1a246c605891318322e7c0f18429247e272c29a89e324a6274a57fc5df059e026c04b805915fe49544f78e3f0386495e0e08214a4ab0b3c38289131222303c56d8d1d0d9a187c0e189d300260b1257fc2cf07e62bfc4f787051226303c68e91538d9a187257fc097013a0fcc22683bd0bbe10ec167809b00b617343818913123224746078b1b0f32179c2f5866d034e1e0c10a81c30c1e1aa43738ab907de1d4c29d831f15fe272a006c00d22a5443e006910e97b700345ed515f801a457a102c00d04093d660068f5896ff00345bf4e91801a3a4280ec00d2039400e00690028677003419d4fc3801a3f0a7a8c00d1ea1324e0068c9281030034040407f801a01fa018c00d0061020e0068082806700340194f27801a3c9a01ac00d0069264e00689929cc700347314c8b801a322a5dcc00d17712bee0068afa95fb003457e4069801a01a2569c00d15a52be60068af8a4a731f44888adb19aa246458d8913181e13844c5808d129a18c44f785cd16ce3474481864524a610046fd83431586169439652538b9a31f448c8b1b09c224446338b6715b6335448e8799122630645cf898b011a2534306851f1c7e1adc16081d323a202ca91fc98b011a253491ec0bb031633dc90880fd202648d63cf803ea35b244c60c8bf597ea0ada8d5c67113e545f60ac814f0639451e7a980c299030b4c8a34bc7a2fa1dfa448cbcf1b7e1ce45d683a70b0615fc78f438f801a22444548035178e48d41c7853911e246ac336802f0e06244c60791ad089a127c91e438fa47e32043a7838f11e248e43b69251802216bc462438f801a48fc640874f235622440198035178e188c45688a90cda020401787031226303c5a681a724a2018c6c48893042a085c1c782a4a4a300340198035178e188c4568703123238ac45991ab0cda38dc5699249116d3206006923f235622449268517116600cc01a8bc70c4622b491a80311c6e055456980c3116e320429e801111e23b1e7638f10978f48d4448923f23562f1c29c853d0e1e49343a78517249f0554061524d89460fb2923d0f312312f1e4788891178e22a291ac00d112222a491f91ab006a)))) (q (q (ReplayFast.packedGroup 6 0x278c20a86230c4a18c435486cd139e27cc0f2866f0ddd2e160ce898b011a253427092210b6237e40578b7d036607625afc9df09f227fc2ef8603119e016402d8d7d0c5a278c30f862309c21b341f989f30d46147c2e788a31b7e1c8c95b4b5389f227fc163834116a6069c5af89f71e021c144898c0f013a025c4f98d1d24da0ef4229863119f52d7e27c89ff013a026c04b85390c5a1c5c229861f042a1db43b883bd0d9a273c4fd89d713e60a5c34085cf0bce44dc8d54b5389f227fc2ef8603119e027404b807b00f201f402d897913ee35f429c862d13c6114c30f83d90d9a11dc95d497989f227fc69e8f0113e5245606480d316ee278a27cd147122630645a989f709f2272c1778979139e06d448a86fd16aa0ad418f8b5f0d0227ea48ac94d011a2d4c4fb84f913960bbc8a38913179e24544fd92130e422eb46078979139e32443d490cf036a30644c582b91b7e02b48d749158bbe2e144678b5313ee25e44e781b509f2272c177914712263064607891513ae0cd415c8d770156277c3a98fb90a2d2e164bc89cf228e244c607891513ae177c6c4866d170a27ec21d8e9d866a1d4a5c2cb85228e244c2e687211b7d2e168a38913181e25e44e78d89036a2d4c4fb8b85091a24645f08b1b09f2272c17785cd243e306448e83a7056a0ae418f8241016e02b495e8b5f0cee27ea4bcc5b316a627dc27c89cb05de451c4898bcf12f227ec9098721175a244456d8b93011a2534974868b15da3a744e9533f8d923b2413493129d3b0bbc4c5808d1d394ba63908bad05de262c046894d1aa6160c57689d31d3b2fa4561838b25d125e60f18b5313ee13e44e582ef228e244456d89191c56244c60c891513ae177c21d833513a62fa44bc80ab017602b44ef8b5f253e4cfc3778e9d268306dc11c82b4a67f451c4888adb16a627dc27c89cb05de2fa44898c0f131602344a6838b1586145c80b8de092f3451c4888adb16a627dc27c89cb05de2fa448d88c3181624647158913183224544c5808d129a0ae415b81b716be4a7c74e86ef0dee0e2c7988df9027a05143d089789d3b262c0468e991d394a7e26786b9228536960e0821089f324544eb84f9139e0be494f89d289f32d4c4fb84f9122a1c8465686f91b4a277c8a38913183202344a681b516aa0ad415c92c9048202f4818c48d12d913e648a89d71b4a16bc4ef80eb228e244456d89131832303c5a989f7131602344a689d305ae16d494f82f9139e06d415c80b509f236fc80b87cb01ba445c818529f96a627dc16b891513ae451c4888adb1226306404d8099012e4a7c0d381b5139e08440e182c505920d040648395022a0c7c78b529f8136026404b922b05720c7c05583951cd604526d2cda50a624c626d2d14712222b6c4898c1916a627dc48a89d70b5e211465689d31b4a0be44e781b5229e0ae26d2c09b0132025c08e811f01923c5c6d282c6a28f2d4c77cccaf13ed1fee3fd882a9a4b303c2f34b5f8bbe10ec77c4b5396be2d4c4ef81e7122a275c02b8d250a26451c3b989fb01861a0499f851905fa4a7a99fc5df03ce278c711928301560ef44e99317139e06d47db82d31f454c961648c0d03e534965a989df0a5e4c62689d1470a252d7e5a989df03ce24544eb8539267e27bc73889fb0ee64c645e48e2325061c6c6d8843d16bd2d4e5a989ef1a2627ec340857f1aa624c46368e811a4a4c9299fcd7d263134961e68c5198a213f2689cb5313de24544eb877317ae273c689809b01324cf40da82cf05fa274c4e590bf1aee276c4178d7d15b634944f14b53922a275c359933f059e0bec17e89d3139e272c0e681b516a54cfe48a89d71ce227ec3b9809b01324cf619a839e96a735dc5a993129b47368c3af533b8afe354a99cc451076a0fba92dc07b00f201f42d4925b13cd4cde11d824106fd4cd624784890b9541662659058a6670514576533195da4cbe3cf803ca62717343074dd185ce462a588c57f195124564e98dd1139e0b64588932b13de24544fb870512222e4c989532d8d0a3312995c2d90b9a0734307932991be39945f94915962237444e78297122a217c71586f509ae4c962d789db1afa278a48acdd1139e0a5c58885df264a10ec4e982d9068e0ddc18f87530cda1bbc48a88f90df231b40da85e89623177c992843b00f601e403e85a913ce2c442e7925d13e52c4635989ef0d524ca435689f3264a177c21d8dd1139e06d49958b110cc94cae4e7829700f619b42f481dd181e187c47b862d1a3e276a994c9f713a637444e782d9264a177c21d81b516aa25a4915532593f61a044fd8dd1139e4c944e953278d5a245648a8d3aa64b0b640da83251b5e3b4292bc09b012e016492b532187721082989c9d3068e01ec03c85df00fa1d7c7648e5d0e5227ec4f989e7087649726e8c1e313a60d1c1b487570bbe262c046894d262627dc3bc82dd0e0a244448e8b9315b61e642d98dd1031616d41bc837d063e0a3c6fc8ac316fa4c8435986e7058e2fcc06581d9202e067469a532193a60d1c76489fb08761d3a6e8c9f705ba1c144888adb068e272c6e889df058e03242d789e30a6214926e8c9f72632272c382891115b6078c28c932113b614d46e853218e0a16cc48c8c751c56244c5cf8c0f011a253426b83cd087210c401d879d0f3e21c499084090d662e5c8a18fbd160e) (ReplayFast.packedGroup 6 0x275c0c5925886e70dcc18589ef0b9a179c1de85df087603ac213c05725a5037e1b984f5061627bc381891b1816246458d8e2b0b9a262c046894d262618347de80df1b122d342f386ed0dde4adc0db83a309ae133c12f83d110ce21bc4018ae50f6220b402a81d701aa1e1c14c40df861627bc38189191c563ef458d85cd0c1a4c4c48e87991236302c4898c1909f227fc2ef843b131602344a6866d0d0a1d4c3a5831f0ede44548f489d723ce2bd425a816b225237e48aa87870f9a0b0406f437393be0dcc35487830cda109a3c1c30b13de1c0c48c8b1b262638ac2e68cbb0dda1bbc267825f015d109e2ef843b0f4a2d721b9c9df061627bc381891318322e7c2e6898b011a253405d8cf706e6276c65d83cd1fb21a0c3428d0086e70c2c4f78703122630644ef83731236302c5cf84f913fe10a42138d89247e275c3b78762884f10a44ef830b0e06246c605891318322e7c38084f913fe177c21d809d012e19b433789f30cc6325c226863d03c648fc5bc89d686e7277c18589ef0e06246458d85df087617341f9860d0d5627cc1b98d7f084d02be18589ef0e06244c60c80bb19ee246c6058b9f131602344a68d89169a06dc80980af0f3e060496b442793de173403e89db26424b9c65d437380f601e403e89e3084e0ee495d430b8f06277c18589db100a13e44ff83730d9a24544fb8d7d0c5a278c30e84e113a60b5406982c91aba2d7a48ac4f913fe0dcc366878313be02ec18589db01d6177c38082ef122a18c44e78b53836a2ed248ac09d012e016c30e8c2b081e15141f7845286e71e0c4ef80bb0616276c04e809713e6173c1b989f705de24544e786310e0a19bc4898c0f0bce34745a943738bbe027404b805b1afa18b44f1837312434ce422949158f06277c70288d310723262430c3d925a51e0e3c189f70616276c40289d305aa24541c2c38505911e0e18589db0c5a14e404e80972536114a185c8050bbe180c46784f913fe016402d842909ae2e144fb8cb513ae062c49089cf0c5e274c16a830b19f627ec3538d8313e6173c3918d8713be4c5c4f180d310c2187435486ed11f231b473d8783229e03da430c07d083e0ed428788610a2d361e1e6857f1949360e36686631cfa187267dcb8513ee177c30188cf09f227fc02c805b0eda1d2c72886a2861713e44ff866d0d0219bc4fd89f30d9a0c2a490c18b09ae02344a682f100720a5c0fa881317c2203c6058b6d10be23e407e8fbf086e248486486f70dea05041e5824104da44a265acb8513ee201427c89ff13a60b5465a89cf00720d7465a89cf09f227fc3b8918d13e606d46f68e04996b13e45ec89fe970b135c27c89ff170a32d44eb8cad0ede1c3448c8e2b19f61bb43548d8699f713e44ff85df0c06233c3b7866d066a1d5265ac4f913fe2e142ef8603119e062c17a870d123a1e6465a866d0cde27cc366876b06821e941bc4cb589ae0bd4386891115b6246471584f913fe201437686a90ed60d0493489d2970b1c0426b84f913fe27ec3408b8513ae1dec17a870d123238ac69f86ec970b274c65a89f306d2177c3808429170a190c0f189fb0d02135c16a870724da450c489891907961ac45e78e2b19f61bda65ac9fb0d02135c4e982d50e0e246471591430dee098c3228681100a180c27c82d50e0e244456d914705912e164fd86810bbe016402d86a709ae32d4386891312322f3c7158c750dda1bdc35482630c3a0fcc21b843100720f2c5c2836919f64af44f94cfb811a253469e8d63046e16145754b85996a1c3426b891918ea13e44fd86811c561bb4354861d07e610c41e689df07960ef437b8263123a1e6448d88c31226303c2ef8603119e275c7dc8d1d0a1d25e64c5808d129a033c0658ac6900b070c5c2862507e6187c4e982d512f2276c30185df011a253426b8cfb117e23e46c189f70c861c140f189131232303c60c8c7508620f2c92b89f30cde34f48a186f7256e08dc13581d9100a200c5768825030e080414c525783862e1431292570cda4af673e8662a56f174c0ce85e8a4eb262c04688f2a4af13e44bc89db13a6135c67d88bf11f2360c4fb81c313fe2e1431283f305aa1c1448c8c75228609ac42e843107963ee48d7c9d723570d743b551479316023406792dd11e723cc3654fb98dee27fc3228603011a25340c582950b964b743b586cb068223bc99983789b0733ec47c897913b6070c5c2862507e6187c31789cf1b063ee427c89ff0cda1a0418589fa9f7313e44ff81c30c3e18bc4e789db09ae32cc4eb8d9f8ee21d8a6c1c4d724ea27ca67dc97913b6135c0e18b850c4a0fcc30f89d305aa39bc60184370e0a00e46cf89f6970b13e44ff89d305aa25e44ed81c30bbe180c46786a90d9a27cc26b866f0dda23e46018b850e0a273c4fb862f24ad2e1601c85cf09ae31b473d8e6f18064a147df870513be0ef44fb928313c6034c85280f892f3274c27c89ff0386177c30188cf00f601e403e805b05aa2e144bc8e65123a1c144fb8d7d0c5a278c30f86230b4a1b3420789e708ee15725c2c4f913fe0b540e180d313c610546be86230c4a27dc31886a90d9a1c144e789f3123219bc69e8e2b1b0525e616a897896bf0fcc20a851f13c52d4e1de845292f313e44ff81c30c06445c1638b530682277c5af89f712f21c14489891912222e7c7158c67170a)) (q (ReplayFast.packedGroup 6 0x27bc2e683ff196a179c64c83bd0d562bfe60f844a87ff173427c89ff0f06233c3b789d713ee345c4898c191f8a244456d891916362e7c39780af1396262c04c8097011a253433786830d0a32643d48cc5015602d408b80c9059244c40e986b50f0a0ffc3064921813a025c02d8920922b246463a8913173e303c057808d129a0f3426b8439122a42e401d495989f227fc3c188cf0ede275c4fb8d17122630641678fc50606078c48c8c75173e303c488872f015e02344a68d1d0c8a326465a86830d0a2bb43cf803b12b230544ed495989f227fc3c188cf0ede275c39789f724a62bfa1fcc4f913fe1e0c467876f0606078c16789f713ae345c4888adb123231d471589131832303c2ef843b015e272c4c5808d16be0c7c9158f170a263474298853b13c6276c66a84d712b22e342f2843108720fe4640cea300752d7e46784f913fe1e0c3b782cf13ee275c68b891115b624647158913181e177c21d805900b61d4c33686a312ba2d7c5c6c645119e244456d891918ea38ac4898c0f09f227fc3c1876f13ae177c21d80af139614c429d811313c6276c66a84d70dda145c1de85e720b2173493a4b5f80b21e0c27c89ff119e016c2ef843b0ea61a8c5af87610a1e0c541c783b70cd52d7e2ef88cf08761d4c02c84f913fe233c02d85df0d4619b421d850f077a179c2e68f0113dd233e3c189f7015e272c27c89ff0bbe262c046807b13f61a043bd8b5f059e0be44e789d3036a3be45aa8c8103ba244c37c85cf13de233c6078c191b7a27cc3668fb7057215fc4cb83bd015614444ef4b5f8f061dec4fd868113ee02bc27c89ff0136026404b808d129a0d741ca831f1df2244c4888c0f179e306456d8741242a15fc2c18585034e06d40db878d139e1f2410881c313a60b5c16482b7013e02fa3c1c9f716be27ec34080af1396262c046894d195a1e0c4eb83251a2e244c4888c0f179e306456d8c67242a2b3491181b70df21bec2b4857f0b061614662878d0bce0adc4ef87c9077a02ac05f8511013e14c44f192212262274a5c2c325036a44ec4988b8d24291e0e27c89ff195a27ec05789cb1a460be44e78d67179e303c34084f913fe06d43c1921496bf27dc5af89db170a273c0da85df08761d3c5fac31f01bd2e1665685df087602bc4e58b8505f2274c382891318322fd466689df19f714ec2894ccd89f232b438289131832275c2ef843b0e5e262c046894d1f8a33343aa831f24560adc0db81af016a32d456f866f0d0617846628f9d1c3236fc2b587f6999b1c144898c191f8a2e7c48885df00b2016c33686a30c8a326465acc0f131602344a680b5196a31441e783c715be48ac69a83211ac131465cf8c0f18a132d605a898b011a25342be84fb0bde179c0db81af0ba22b8264ccfc509f2262c046894d19ee484415c8ff30afa15ac3d68cc50fe645925faccad0bbe10ec0558bf4970b32b42ef843b170a02ac8d68704970b01e405789cb0132025c767811f0a6a03a25afc5df087627dc3a7831f00b2016c3a586a30cda2d7c4ef8cad0e0a244c6078c19170a27bc2e685e7077a3c5c28b4b8589f227fc2ef843b0e9e0c248c64b5f8bbe10ec3a5866d079a135c6568705122624646078b9f18ea10e448ac3cd015e262c4a68cbb1f6e47842e985d1007602d46ee4805995a0ada213c18306170d141bc40af861613e44ff80af100a27ec21388d30f3232ac4eb8325067f483457a430b89f227fc18589ef015e2c2c48c880513f61c0c4fb84271316026c04c808d00b2015c19f835d13a60e7417d89cf105b1a046404805884e13e44ff80af11a61e6440289d70316177c21d874f06e60c7c9068378900b109c2ef843b18a9109e0578b0b123213e44ff84270eda3be2213c0af161624644698839061627bc27c89ff13f61c0c4fb81e70ee2275c34082e7064a386c8c582b5056e273c4ef81a70156201428940dfa456274a057c30b13de173406f89fb0d02179c1de9231034e027404b80af084e1dec0f381b5139e201428789df254a276c31c8452900b026c04b8d04884f02bc06f89fb09f227fc03d807900fa1dc44fb870312262f3c21388971ac61c944f989e706ba363492e4427861627bc2e680df13f61a042f383bd01d615a42bf842713bd02be40289f7061627bc06f89fb0e06244c60c8bcf0b9a1a042f3923105de484c0d789152446160c05783c11059245606f89fb061627bc3818913179e306417787b50d02362490989191c5617342f384f913fe275c48a80af09161d043c1c31f195502be06f89fb061627bc381891318320bbc3da921312322c6c2e686810bce02344a6805510de02bc3c1860d07460f42057c0df13f61a0418589ef1b121c0c4898c1905de1ed44a6808d24262bb43cf803f00aa21bc6628803246206bc48d8c0b12322c6c2e685e713161adc35a87b1015e06041e880fb0746033c0eb8612922b1a042e6808d129a49ec26b8d1f15da450c41386b70531201618589ef0b9a037c4fd86810bce48c40d380eb03ce362440289ce905b262c046894d05ce0c9488a87b515c1037e27c89ff0bbe10ec06f89f70eda1d2c336830b13de17340758d89169a179c4e781a7100b201404d809700ae0854931863913b60f344ef80c30a2520161858ccc86e70b544e940df995a1c0c48e879909f227fc2ef843b01be0dcc336874b0ede) (q (ReplayFast.packedGroup 6 0xfe621d89df0afe0fe44eb922312623a044188d0c87f30bf41fc4d0d8876015c06389791abe273c4ef857f00b61cbc2d180af13d6026404b89d305a60fe417e89d7064a488c15a82b7035202d468681170a6e1c544f190cd0bfd34364e9898b011a01e44a680c9021203a46868343068a38dc1d08781158601ec03c807d0b4e148c4f38d01877215721fcc057018e026404b807907f125e621d89df0afe016c02b872f0b4602bc4f5809b012e18d471b89791a02275c17d821b034e1ce449888311a0a32644e54d0586e635da680c0af13d618d421d89df064a2b3449888311a020b3c17f918b1395340604d80970436069c98882b49933015c0638099012e01e417f83f9a5fa0fe408a497980fa01ec03c87230e4a1e464f992d913cd10ee05789eb0f2227dc0f38c990f2227dc21d8d31015e27ac497c63517191e4671b80af13d6015c1f087910a3221146804791815e27ac1f087910a2e143c4f1897913de01ec03c805700fa030c29d89db084a1c0c48c8b1b1e2227cc4978cb58b4a279a3c8c0af13d625e421d8cb50c6e37ac29d89cb0f2232de4988c031bd11e462b4872f1aa6488c3a089ff13ae0c7c3c88caa996b1e6c2b48979015e27ac03e8425125e1c0c4f989130e46370a4bcc43b015e27ac3978cb51c6e0f8460a89f71a0a274c4bc8cb69a0b27dc05789eb0c5617fc0d385170156274c16b8bb49a03143c28b8531018533361928dae92f30b5c4bc4cb5815e27ac4ff843b1c6e0f846668311062e32d421d809b0132015c7688d5313ae15a41ca851705f2030a666c9ff00fa01ec03c843b196a354c2b4856f0ac2279a65ac93118063be460ac0af13d6079c60a8c999c26145a60ac057182a307e29e80c2982b02bc4f58057122a0bfc0614b8d8a7a2d7e17f871c9293079c2d789e31c4614bc38e8db1168d1f561a39268887710ec4fb87d513de273c4e982e10e0a244456d89191636244c5e781cd00f601e403e89490e7215a42b789e7058a0d045af89f30baa34443078ced13fd2d7e05789eb00b238dc0de83e1125e17fc287843f0c81252605789eb00f601e403e87230e4a37244f989e707e624bc71b47d5887627dc4e7872f13a60b843828913179e1f544ff897912921d048d5832513ad2526397843b13ee274c4e782e10faa27fc4bc8705123231d471580af13d601ec0ee861f0c4a252431483f30e6a276c26b8d1f086e07ac9154979815e27ac02c805b0d521b343528e17258a450a4a4c07b015e27ac0ee843b13ee273c4e982e10e0a244456d891918ea38ac30f86250c520fcc4ed894909ae347c21b81e912b30b240b382c4929310ec4fb89cf13a60b843828913179e16144888adb123238ac4c5808d129a2fdc7e6838b139e10ec4fb89d305c21c1448c8e2b011a16144c5894d1f9a1aa43ea89ff1e6232cc8d747d5887627dc4e789d305c21c144888b93123238ac4898bcf131602344a68d530b6a160c2c2929f25d62b0c57682930a43170c37b443b815e27ac4e785210faa27bc313843b07e6188c03d81dc8877273c29087d513de02bc4f586271d12276c21d89cb007201ec26b84371cde23e437686a91fa91f5629789e3015e27ac74489db0876272c01c83fd09ae1f5446749219292237a290c0af13d6273c290891513de02bc4f58e8913b610ec4e5803903ce135c4678e6f1f7e10dc1de8dcd2506278a467c4d711f232cc37688cf13ad2456313871c919f1aa43598d9f13fd14864e7843b139602bc4f58e8913b60b3c29086270e2227bc26b89d30f0623e469c86ec8f07073426b8039101e35c473781f503e60b247df8437051a06a41d183fb12f1148616780af13d63a244ed89cf0876272c01c808d129a135c29089d703160a5c65988f911fe24044078e6f11861e640fa81f71f7e10dc2e5837f06fa44cc134823d091644a2290c5210ee21c5a290c07b139e27fc29086a90d663f544f74521815e27ac74489db09ae10ec4e581e70dda16bc47c89e31cde4174941443b8a7a02bc4f58e8913b6079c04c809709ae10ec4eb84f905fa27fc08e80c90e3a189c4f786b30dda23e44e98d7105a6371227cc7711ea510ee19282e5196623e44188f170a250ffe2e692a487f314dc07440af89f227fc1fc81e7015e1db43a79265015e0fe40f384f913fe1db43a7831f0e9619b44e985df00b2016c168830903820ffc4e78e1b13de463435140af87f213e44ff89fb015e1dc44eb8681087502be4fd83f9015e272c27c89ff0d0210ec4eb82fd1a4510ee4e985df00b20b4419281c107fe273c0da82b5106a20c4585893124290ffe1fc80af1396026c04b807b05fe4c5410d43f993a613e44ff8783119e1dbc4eb83ff139e0a5c4fb82dd07f2345c48c8be11226306460780af1396026404b8079036a38140f882b913e6070c0e680ab13de045408f86cd0c4a148407443ff89f227fc3c188cf0ede275c4fb82dd1a2e244456d83ff03860b1427c89ff0f06233c3b789d7068a0d0c1ff81c313ee0b741fc8d1712222b6c48c8e2b122630642ef843b015e272c4c58099012e02344a682c9019204540559211056e0c7c191836b1e623bfa1ffc3f90bbe026c04b80591b490fe64e982cf13ee13e44ff8783119e1dbc4eb8d1712322c6c4898c19173e303c488872f0bbe027404b830303c60fe44ef8fc512b224544ed89210c62) (ReplayFast.packedGroup 6 0x27bc26b81cd0baa456a402c9f7100a27ec6d889ff1b8616bc68689fa9a6334c498c4dc38cda17cc4f984d70e061ab49234db1815e27ac0f683bd195a36c45bc85f11b061aa426b870d123231d421883f30be627cc355861d13dd36c62b48845258e1c1c4ef8913173e35426d2c845258e277c270856903da36361de8e189b0719b46b0c4d7228520164fb8d6107f219b40f6867113e620143548d4a900b0fe433889f30d121a1c26b8369195e244c48c8911123630647158c7516362b6c46186f51b060cb42c285cb027620126c1c4d703da0ef421884b50872262c046894d0f5a331457687ff10561e7c6c187b122360a640b482ed03d20b2c4e94d8387e602bc4f5828d04be273c01d82ef1b0627bc31591529b0702bc4c5894d07ee183c2ec81b915ca35fe05682b89ac327dc1fc898b011a25344ff8721195e244c48c8911179e38ac5c98bad09ae1a1c34485b3198a16d43d88d5da5164c6a6a5cab91c6d326617483251d191e0e92d866283db1e0c4f18d4b13de02bc4f581ed0bf232644fb84d70cda1c0c48c8e2b0dda1aa498f4d4b815e27ac0f685f9193227dc26b85f313e619b43558e1c993302bc4f581ed0bf2135c02c805b0be61a944f9866d0f0601ec03e8c9913de1b7c4228d390eda1d3c18487649a731754355807b00f201f44ff87270dda23dc3a8864f08aa16a494e4c998f06278c02c805b015e27ac0f685f90be61a942ff8c991c72357264cc0af1f0227aa60ac03905e207da3c1c1ed0f0627bc05789eb0bfe34e402c805b0bf217cc35281a71f02274c6ae83f3182a277c64c84e1139602ec16a881f1a960ae26aec0af13d601ec03e86231ed207ec370876d1d7934e605789eb03da17e426b878313de10a44fb805900b617cc352866d0a3201ec03c807d0e0616bc48c89ff1c561bb4354861d083e0ee42d2876320f2279a3c1c1ed015e27ac2fc866d0be627cc2a0c4d70d563aec78841ed8a8227dc3c189e3015e27ac31a89cf0c4e27bc2d789ff07fa135c03d805900fa016c69c86010cda17cc4f986a50dbe1aac788876d11ba237c6b6876516da399447c8341086e1bc44e981e903da0b1269cc0af1cc227aa3cdc715022d150605789eb0a8218ac6af879a95af247c332479b8a8202bc4f5862b139e016402d86010cda17cc4f986a509ae0bb47c1914312321ab471589ff196610ec4eb45418f06278c05789eb13de150456b8b511e2227cc30085f3815e27ac33686911a711506656878313c627bc1fe84d7015e27ac38084290c821c0c48c8c75086e3b1c4f9820b0be6069c2d789ff13a61c0c48d88c312263064380809b013248ac18f82b90a8227ec19289d706ba0e522a0c0af13d641442b4879b0b1e172c2a080f31395341658785168f0702bc4f58d0513ee189c3c188f913de135c05789eb1aba19b41fc89fb0d2227cc35586ec9abb02bc74589ea97c700e45f18d769a8f1adc82747838a32211468289f7250602bc4f586270c6a35c44f789cf0132025c02b8d4713a607343c182c91396032429b80c7022d351e16989d29a0b31dc6824d3987f227ea682c7010a322114682866d1a8e35744ff87790e9627ec3388d3913e53576682866d0a32211405789eb1aba1d4c3008bf5834e2fd26aec4d71a0a351c4eb88f9117e1c044fd877b0ce21a1c4f98519108a01ec03c807d0ec61aa437a930b0ade169c2d585cb03124be26a3cd050cda34c44fd867113e610a405789eb013602643008d3913fe351c332835d061e0e54105891e9a8f02bc4f58601034e1c0404d80990d9a4bcc691876117ea0e5269cc519108a01ec03c807d0b524c2a698c5191a1b211474e4d0591f2135c28c884507f21bb437b89fb1a0a34344f986ad087627fa686c0af13d60cd48284d05815e27ac3548519108a275c14b89cf0c5627bc35589f30d221994187905092f314d422947918b5e27fc1fc89fb12262e7c65f89cb0efe02f46a883bd0a32407c48c8b1b09ea1c0447c80af13d6262c04e8097011a253421d89d71a6215046828691075227cc3c885d512f2177419089ef0f0a1ea41e48e371a1a276a698c3f913f602bc4f5807b139e0a5c68f86ef13b61aa4698869113e61aac4f786291fa934c635480af13d617e43008629123e27bc3328e409a3b24645f08913173e02344a682971966347c0fb8487266134164898b9f1aa20ef465f89cb0a3213d438080af13d615043488d0513e5150605789eb0bf2180431b820b0a824bf2682c913173e35441de851912322c6c27a8701013a025c4bc8d0513de274c71b92a10a823436207844c9a0b244c5cf8d51077a138428c8919163613d4380809d012e4bd48b18d470a8125e6057897913d51e464898b9f0efe02f46a883bd12322c6c60c80af13d60fe44fd82b5034e17fc300869113e61e444e789798c6e18ac4ed8f1113dd1e4647c885d131602344a681b1052e32cc1bb86ef090e133c2d8918088771dbc19a8caa87f310ec4ef857f00b6015c39785a300f601e403e83f913ee38dc4e982d70e0e244c5e787391df61c8c3c848cf81760b5415b43f992f2357c05789eb139e0fe44e5843b13be01ec6828d0d0bfe38dc0ee83db076a276c31188ce9a1b02bc4f586330c4e276c467c8cf13dd341617580bb0afe02bc4f5898b011a25347408831197a141468287b51f520ef41e492ef0bfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec4498805b8e7a1bec27e405980b2016c1b989ca80b7016416780af13d6015c4ed805b124a27da02cc0af13d6015c4ed805b13ee3a244ef863313ae016417e89cb017610ec4fd83f90afe19b42fd85f9034e0ef47d08d768877016c4fb89d703ce45b202cc43b00b627dc4eb809b013201644fd87732679016605789eb00ae276c319805907f219b40de85fa887702bc4f5805713b6016c4fb8e8913be275c17d8e4d13c6138404d8633012e086c0d38cf117ae1dcc49289fb139615fc7cf405b93ae015c4ed80af13d6016402d843b139e18dc65689df07ce2dd45fa853b108a17fc4f189cb0be6069c17786a51bd24b1c4898c190b5e27fc28b876f01564ad43a74cad995a275c05789eb00ae276c21d89cf0c6e32bc4fd809b012e02344a68d0d0ad215f42c087071226244460c8b931a26069c10d82f913962d7411e896c9a2702bc4f5805713b613d404c82b9056a35dc055831f13961d3c82882f925fa1dbc4f98ecf13fe1ab46c88e5c9a1b274c05789eb00ae276c31b809b012e1c1c4898911173e2b6c68681a7043617fc17c83bd1cb6272a686cc1900ae276c04d80991a1a0ae415a89cb01560c7c17c8ecf1cd60e52657c0af13d6015c4ed86370136026404b83f90afe19b4657891312222e7c60c8adb195a274c68989cb05f2086c10c81a703860ae40558eef1d9d344e05789eb017635dc28281a7077a17f2678c0af13d6015c4ed86370136025c03d878383c2086221dc783087633c44fd4d0d983235da678c3f90cda078c0578da8908b015c4ed80af187a27aa21dc9d7087627fc19a80af13d61e0c03e807b05da015c4ed870512262e7c67888450dc216bc82989e2908b02bc4f5805713b617cc82885f91c2e15a442283bd258133c64ff878303c602bc4f5807b00fa27bc3718cf113e617cc8354cf18d660bb438289111726246458d85d51cba344404585b30b6a072c984478380fa01ec17689d700ae276c05789eb131602344a6862913de1c1448989190ea238ac58d8cf113fe1b8c359878313f60cd42d789e3108a2fd4828875313be27cc33689490baa1c9c6889143253e193c14685b51a1a0a4c7984d0d973e262c046894d017a1604655901f074a3e1a3c1c3f91a1a19b43c189f299e3275c678843b13f533c605789eb00ae276c176862913de1c144888adb13a6073416482c502ce1d5c48c8b1b12262f3c4c5808d129a0fe434486871dda431404586150df2175c5d680550f522bb443c915d10a2101403a835499af0f9c28b4cab98322e7c4c5808d129a1404282857d0b023ea415c4bf58a32211402b89db015e429c4f549498cda17cc72086ee900b0c943d2c2d105691cc676d83ea83db0d1c06fc1cd24d101e63d282b480af02bc4f581ed1c2607b402d842907d60edc06f89ff100a015c03d807900fa16a44f3873113e634344fd89490622159a4a4c7530e9a079c3bc473180f201ec03e81ed01be27fc402805b08520fac1db85a913ce375433440df900a015c4eb81ed077a10a403d807900fa016c06f89f30e6227dc0f38abb13f62fd44ef83eb0afe0edc334831b0aca279c19284e31d06476a398cbf5100a037c4f9873103da10a402d83eb076e371a398c80501be27cc4a489ef00ae275c26b81ed077a10a402d8bf513be0fac3818ab9122624643548bcf1c5631d4376843107fa21143a989fb0afe1cc46544bf583da02bc70989ea929307b43668d4a81bf201468689fb157627dc06f8da50ea5037e4028d0d13f62aec4fb89490ce619d405789eb00ae275c26b831f17ea27bc65589cf0c5617ec0d380de9957262c046894d052e0bcc3868919123a38ac3cc913d06fe1ac4357818319e12fd605789eb00ae275c26b81ed077a1aac2ea8d17123238ac63a8b1b227a10e430781c31c26273c02b89d71a2e244c60c831f0136025c046894d13be2fd410882cf16ba3f148e44abb83ce335a4a4c05713ae135c4a489ef0d561bb455d88f8929334344fd88051b4a1d4c26b8057015e27ac4eb8d1712322fd471585fb19664bea402c05713ae135c0f683bd015e27ac2f985f113e620144fb8d171a2a24646c18c750d521aac2188f0713dd20162f989f300b2016c352866d09ae07b421480af13d601ec03e81e7100a1db43708cab00b2016c2f986a5100a1db44ff80af13d607b42f88948900b079c02c805b0be61a9471081e70be627cc02d866d09ae07b421480af13d601ec03e86e1100a32ae1f583b51a25201605789eb03da17c45e48d2913c5015e71b8057015e27ac40281ed0136026403d805900fa0edc6918cab0ee627ec1fc867113e62ae433486e3061e189c18a85fb037a0bec1ca4d2383da0ed402b880503ce02bc4f5807b00fa19b42f989f30dc2135c689cf691a7227ba655c057015e27ac40281ed00f6016403e8cab15721b8c31385fb17ae06f2655c80509ae02bc4f581ed076a015c1de807b00fa1b847b489ef195610c421c83fd13c63ab44508e3b139532ae02b89ff13e639bc47c8d311c8627ea02bc80503da015c1db877100b2016c6558d130be610ec3524d1383ce2de433489fb13e6343633883f899570c3c6554057900a02bc4f587711142273c4e981e703da10a403d805700b60fac27c89cb03ba357c6868d230e2a344a686c1ed00b610a41f580af13d601f45e485fb13c6107c2f9862313e6) (ReplayFast.packedGroup 6 0x2fca02bc0572525417e02b9280801b015c0064bdb80ae2f6a82cc05722bd081602b82049eb3015c7ac4b7f80ae2dfa748c0571d21407602b901ca007015c801433b80ae0cea7a8c0571ea1324e02b8c92801f015c0074e6380ae398a645c05719152ee602b8bb895f7015c57d4b3d80ae2cf2021c0570085011602b80449663015c598406980ae01a2569c05715a52be602b8af8a06f138455e500d89ca139c58c48fb839a23ea7f9c1b7169a090415a462180ae309400780350c413f0e02b85910b1a01a27dcc5310a293ea62e792be9f43094c0e04f8f85ce4452705c0571c153e2e4a68aec957719dc55d4f8780ae398c3524f839b362c741634f3180ae2b4c33245638a4614ac29a80e2861b015c19c8337061a01a457d846b0ac53c1e02b800f11253bfe33887931df33aac37644cb87f6132c21b4c1b85a607342e681b50bd623244698b5115b6205441c93130c260b14164921f03e20ad415c84b702ce08e41b581410f62306a76dc6230c3a3a2e14081dc9d1342c428f4e859ade4c4a741c58d0ac939f673e8ab50e4a2a5a73ec7210e522a52735c6f9138539a616e8dfa8f8b1f143e54e6180ae0f9c81185f90bfe267c252825500d1396e26083b908e93906237822c96cb18c45b24e3b8db21daa71cc5751aa538de314861e9c43133c3764e1390061fe2708c5d50c9d37b6193829506ed37ae26983cb08611516662895d0f6105960208544824b15640b281249bbb13847434dd5830642226e6c533015d371e1e68c629b8715fc6b1893311ce3a84715893118da19dc2e785e90dda1bbc0cf84cf04ba48a26dac6bd265536c6628887c9b530f346d2c3fd18c5364624b84769b0713846bed1710e71357e16882e51435352e03185a299b7015c3b38cdb0ec534e61e68e109a63015c8874d2f96ea29d2696c5cd0bcd34ae73784309a5316c44ef44938976124c26d4d23992e159c2ae814f0942168a68ec72b1a2f37046cd4d1581760b9c6964d138da61d8a686c6d50ec9341614186de99f30b4406980bb03162c2467c80f692a325445844cf180ae003c47e4cdb82ee2cc2665c1b51f3d32be6e88a00995b2a045268a23064a1a041728e1a9957010410d4ca385023092641ca331ba2280a612c0571f852fd656a873896eb28446e88a52875f1bf41d74b5585d642fa56fc2db25b5273e31389ce8dbb19146da467b8cf6458236dc057029601a22cfc6db01121b722cdc59b00ca167a55dc5cd194527fe172919293f71a0475749f78e463a124f9c01915bd27be16c915693d700b48aa49e380323ea24efc02b1f0d118e231929493b70b4473449d785da2d524e9c09120bd273e829900c939725dc7c7498b8b9e4a424a6c2e519b525263958f8a908b175469747918b9e4a122f9c6bd1cb90fe604a911886e700b488d41e7874a44ba057c4c12641027622784bd08a5026e02b800f115902667438a34812f015c0078908811b320c03ec057001e264a03cc0571849016e2bf870d12262e7c5e7805a80b32ad42d78a8880af01641b4805713b602bc4f580790c6618dc31489f7139e3cfc4f782970e0a24647158be11292274c0e681f1034e18041de83e7088601f203dc1bd0c0101e61b989fb00b2015c4ed80af13d6274c168807b13ee02643838913122224745cf8c1915b61e640f389df1f8a0274075853513c6138466a83f9077a14046a885690afa01e42fd866d011a0ac42e280590b5a4be41bf408d80b20b44383891115b633544898c191f8a2464715898b0136025c046894d056a0c8468e8fad139e08540e19269068640da03cc0af13d6069c2fb807887f3274c02c82d100f627dc04c870712222b6c02b89db03ce277c04e853513c633544898c191f8a24743cc8c03015e27ac4c5808d129a17fc2fc81a70cda0ad43c883210afa3eb42d685c525f22b0c1a1837c83cf01644e982d100f627dc383891318320dcc4fd805713b602bc4f583e7258e34142ff409d80b20da403d83051396274c16889f70e0e244c60c80af13d6026c04b80bb1aee069c2ff821b077a32ac4e74099815e27ac02b89db013a025c0f3407d80b2274c16889f713be1c1c4898369139e0c0c65592fd25a101ee4e9805900ae276c05789eb013a025c7448099034e17ec2f989f307f2272c29f92fd08a20bfc1f989cf052e01ec4f789491b56366a03dc3f9139602bc4f5805713b63a2429f92fd05fe274c04c81a70bf617cc1b989fb00fa01ec5b7876d0dc23f521fcc0af13d6274c04c81a70bfe0ef402b89db1d12277c02c82d10176062c1fc853313c61384069850101ee10ee3ed889e87f302bc4f589d30132069c2ff837313f6015c4ed807d013a025c22883f913c645342d792af16dd0fe607580af13d6274c04c81a700b2015c4ed83691c9a35f466583008133016405789eb06e627ec02b89db1d12277c168809d012e02644e580bb031635dc41b8c0b01ee034c4f1853303cf114c1ed8e368133026447c80af13d6015c4ed8e8907f1026605789eb00ae276c74489df03ce01641688099012e20c46b887a5057235dc18f80ab139614fc08b874f01921db496582c687f314fc97e82ff139e0fe44f78d7d16de34ac4f143f980b20a5c16881cd129207c455d880b13fe2b6c5f9437380b202bc4f583f9064a19b442285fb0bf2277c0d383bd0afe274c3d288371062)) (q (ReplayFast.packedGroup 6 0x1ce465493af2765462e57d8337203923ee9d58b45191a18dc31484450bea499c25083bd26ce23ec1b1835d054e4fe4181918aa7f32bec186822904b1462e1b2835d06c615a41a085a3025e054c2b3929908e2382c8e7890b09c2462a9fbcaab145a2a9452b93f58e4619c49f9c6ab23e54f9618a830904b123ee1b1835d054e0d942508341077a23ec57d8337062a096247dc3030ad2168c47d8153253123ee9f2936f262e1c0c4898bcf0f2634bc51588fb1481499e2839266a46f48dc93553f185c223ea9b3cc8d24ce4d9a645c77319154fbe52f8a85255a2a0a9f6ca7714fa17cc53a53eb9d56390a9f4caad14d62a247888aa6a7cf1dbc6454d699ad235428c5ce191442282452582f523154f9679f89af14ad4f869f08d1b27b34e149ec53e3810e05d46758566a7c32a746528ab0a7bf1dcc75653dd94e64c0c54e53db91a22c2c5d889190e0629e46a88a86a6b34d0c39c8931125631b45c98e310bce4d643af53d9981e2f3c39c8ce4a7af1b8c9e953d58e062e5476453d3862a19929e8c2dd11f54f3e31686e2a79b2a745598ab11ce22a929e5c907118a22dc449938111594f266b785f2a2a747a48a953c795664f169d28704a7871cf42bf8bd514ed4f065578ab514fa29b49568aa8a77f14ac291853722394ede53c8aab276e2ac29dec6e100f94eee24a83b707d54ee66988c530a554ede53492ad15494ed60788952a76719c455753b1949a29247888a5298f331e49be53af94aa17cc52953ada75215729d5c3170ac14ea667583b701054d4e9a98ab4a74f298c7c88a9a982330447df53a585ae291a9d1c3b5083d4e8655686bd154d389e3178e26a73f0734574539d956e290c1688a56a73735c46018705058e290a67ecab319fa291a9cccaa114fa2abc5368ab50b9e361a9cbcaa119d22aba9cad38915654c5e53c8ab1150e138498b4ce5953e33945564e319c622ad29c9c32514a14e465508a4714622aa452d8f1905a60c9470d538f927e300c94f538d94d62ab45538ec715114e2e14b8a50a7132a845578a47270f0b5c936538593562a7c3378aaca2af455c3825383944e2a6454d8a3d270317cc6b78f7ca6ff29dc51b8a4b14e629d46da8a20a6bf4cf49af537d8ebe1acc9a2427b850609ec332537b94622acc1768a3115522acc47d8a46a6bf4d7c55a537980c2291a68cca8b155234645365377953e33a455653759e2236ac7214be597ca1c0a9b9c5d50c1d4dc653b85d514e94dbe5588aad145e2914553936d8d561754045536b97721d4a9b4c44326cf10f429153658afe29ca9b1c93b11914d860da8a2aa6bf1c843938aaca6bb2ab42f98aa6a18f29548638a12a6b72acc55a8703164638c2817d02f15554d6654d86bd15314d5e79f870ca6ab1c0c55251b5864a46d29a9ca6d155e2aa471891371c854d4654f89c113f22a9c5178c1b14894d3e9a28e71269b16bc540534b93fa27145188aa1155220b4523534987fa2a129a3caa9268b16bc54153439c0e2a6c2ea8a98a67b1c843918aaea62f2aac98b8a78a67315fc70c53338b5e2a1a998c2a104b14c863a9874b066a1de298fce0514414c6e5408ce915094c66864879911a54c5e2bf89f6a62b28d45208e43147d4c4639185e715354c2e56687390afe292a984ca59155a2a7c174926ca247448c481834d1f654bf658c82c4a5f739c445452f982e603a297acaa70aea2a3a977c11f1dd6011a974c1b505ca07ca385c70b26254b9e0c0816901f54b6e0e586c10c1d345e2ea8d16a5a31a0469a52cd8a2e02ac1c6c38d056d4b2e2c7901d0e962f6c0a68560a58f354427e84e314fd3bfe26b8efea58b1b3461552c185e60a5c8a052bf9c5631d43768c6108614af636b92bb8c4a187431581dca56b148c292841d01c234c28e4c18903164722957c79f00754a964128298a54321541ab529f9e7a1c326eacdd506f945068a08d1ea53b18ac30f529b84fe077294acc9708994a4e33891f2a52318a47305285922624645e78e2b175a2fdc7e652819c0a19bc89c5275937e285a938c93315994996191837ea4c72de43a7833d17b549762b58cbca4b714b44365259835e2b9292bc515133e030a929c00f082e14aa923c32506f148fe6518622a453106c3124185801e231205cc1850171478e3fe87a8a3c3106c01a51cf801e00428d7c7b10f3a00fa8d6c77b0ecd462e8c590c8a327086410b824d05492efe17b8039177d462e600870c9c27067413282331c254606252877323020e6c1cb815305fa01a41258e3306394606252825100d245c68be827105451b1617d839707320a840a980688d871b1436150e7890e439a4c4c4e113121c0a8b2c70522c70b5c51e51619c464a0c0aa84a300d1457e2b0855d025e11ac0345153864a479c1bb82b523a20794709c1d91c2606e2826c721068e181c2eb9152827f0c94390885d126224fc8db83791da232a411d9271027e41328adcd710fce175c6fd5157a2aa281416e8a02a2ab0bd41718a32a2a70c94168875f127e24f44a288311ae22f3c3cc82c5058e32a456691d1056e47a40a1848f23c545366679088a28f1dcc7ac50c9852e43227b5c61f1ed6188a899c5d5157944be199833100d1446e314808ca2330ce4887c33700d143363a7874b06722f6a85fc45715dd42e606a9130a16309049665079847a473a835c2d9038a) (q (ReplayFast.packedGroup 6 0x4ce431b8b2704b20a1c150829b277223c445688fd1166241c9ce890900221c1419283fd1232244448e8b1b18ce1e6430a8af105820dda99cd3ad22be08a433286a90bea51a42b081310aba11c4a3083bd164e096413b88f1115a224c483864101160f9c37e9338892b15742b08495025e01a2a35ca41068e2952a34d15f28cf0cdc3a95465863619a2a30d3ad28c200d401888c50a56518e2d78010a8c30464780545f9c0a286aa2ec9fd138a2a845188c1b148d33760e68cdca8b72aa45188a6d1516291c52d89ef14314de69bc8a309bb71c8c3388ddb17a92d66a178b5927d151660ff8284a8af06d451754558d524a02a29c081010601fc9de50a9a15237e2a28c6ad156931fe63f8966a89f294c1a38a3ea89b1d44328544b8e46294ca24c32517a94b5652a92d514554e0e51e8a51068e4e0aa23c6ab1a75343e2bf8a768dbb1b7455f8d0ea88b23c4040808300fe31ea6daca83144629345428db51471510e04194418cc64d643715405a80a290aa1fc0ff07294d4e9a9934f00b13796040808300fe3792a1ecaa7153e28bc52c8a4526931acc99550bb9cde35b49a488451a2235b473790bb287207341fe8a22a87736cc3c94da7a6b22b446d3543994ce4e7c50f54378ed638c436a8661054e0962a1ad43314e94f2e9e58a88a86715fc55354318a461dac2628420a85f2a9c5448e2514d550b649d8894a85729ec9818a88a85316bc5265427955a2a148fe8a76a84b2e0c7df54238ce21bba9b6cab3155e2aa4518936d148d50865b688fea83f31d47df541da6662aca7ffcfff14f90836905820d0735506e0608512a8330a7412c541785d2296aa0ac5c30de9504e5258a5923fa29329a4caa314ce3dec9a48430a8230fdc58c540f808a0c14108540d80c2280211dc6f504761bb2a05ca0914423dfc525540994a64b54514540794d22a9454384d707fa337666e8614a80b28d451f8a411d8e28e285dca351472135c85d53fb8606045285dca35217628fa99cce0b19e24ce448553e594ea28dc6e28a20a7bb02ec5f253cb8afe29ba9d5c39707360be4719538ba716289a9acc66304fa19a297dc2d705de280a84fd39d0e09372e550909f1b953796678809b25f6061263dcc7b19e2026c6f288a8a633021437152419ce228f2718c4c319d52d165508aaf156a38c455f8d6291f7430c1f684a10ab911162c78b4487df1acc3568aa2823323ec08c93ab09424d641f785f50c4e18d48488fc327f209ea1f7d3592756128408c83bd21f20fbc1f685910a1a163c7e18445088218e4316827b06820d8c1ae836511b2066404d8d3119e2025c78388a924821a042e685e7263249aa9acd3ab094204641a093590bea189c31a90911f864fe49e55359a756128408c8569077a0fbc1f6858f1f8618e431693dd270a0d049af935926a14f761b1835d054e06fc9f253db825e159a9cac56726bb053c2d1519795f60cdc3bc874c9ad34f6c6b48a7319d229da6b4d3db26364f749818ce91555046608c88fb876e22921b3c5e7181e23dc377420f94fa35a45454119a75615a41a0926711f6163c7e1811906ce465c2fa83e70c5609ec63c8081041e0a849f24c79a6be4ffc63c9236a32f4eac47d811909420d9c1de83ed0c623f0c2c78569068209ec9af938526864e549ec9359127a4d726e5caa11b962ad21b3d3ab11f6163c08c92670ad20d041b3835906b6465c1f386411e4e4fec5999403a39e50062d78184a7f74d7c91b9333253e24445c9875f26cf1ab49adc5af150948de5578ab31be62ad28cbc11906ce4eac47d835b06b2163c2508569077a0fb431e8e6d232e2ccc0c28cf1115223c48dac721112d465e9af935b27c2419494f89130b5e303c98d436782324eac47d8fc3232e17d41f3864106ce485c9b3436781024f8c1b35197a756128447d81190ad2163c1de83ed0c7a39b4863921700fe0d9a863d35f26b64f842d78fdb9fb62a02107c20f232e0d9a107c36702ee14a208cd3ab11f6163c286859124ce12842b4834106c60d741b28199236a17d41f393fb0c56137c3bd93fd0846046446c80971a6233c4478802f246d04669ff8703123224448638e2b16362b6c022820f27d2046498a939d1bb14ffe5558a69154a2a1c55887931b663c42863c9131232244448e8bcf1c562c6c56d879927d24c549ce82c7058a03240e18117060a08441438793218d4ff62918b310ec54fee47d91b50bea0d741b193ab26ce3f0a984c0e30a4946d69d588fb06ba16441b2819906c63f0c2c7850d24ce12842b48341077a43e41f6844508824fec0df863104164c2408f88d924d6025c678927305aa062c8da88f091b31b4c46c53fb86ca0d741b1834127f218c498482290cca1b4c04b8d3119e223c491bc325022e48da984d39d26864f849848aab0e462ac2984d38526121c1439189131a4a2a6a9fcc35d06c64d9e15393e491f74eac9338b45191a17d422286290c6e23ec9b3427b84f608a4332866908e21b8a9b3cb4509424d9a9ebd30312154d9e9b393d708e219a418c8566a7af09ec9eb5367a6ce2bec19b901d0ef20e1c9f2536786824e0479e856926be168c3ba936f00c6055c0a9815926ce4fe41ac80c90546045c183839ea7032acc5558a2d154a4e0452153f9a53e244c4888bcf15b61ce416393f78ce229029b3d3f7253e244c4888bcf1726) (ReplayFast.packedGroup 6 0x31ec2208afb066e08bc2c785950e5e108c2508569077a152c2ef85f50c5218ac80e84df27760fac3bc8567076a0da4a3d8131001e12a426386a9063609641438db5283a4a7c79e820f123238ac37a85af09ae297a6dac3a10a56395406480eb1b6a26f453c8a2d14d22acc52184d705a61bd447c88ff1d0235c49cd88c30a0a445c1a785cb017a274a6dad3b91b6942ee8ea8a6c9b6b4a7c48c8c7522123cf44898c1916e2244456d8e2b0ea22e7c37786f526a6236437e850509ae28d416480bd0912499a220cc7b0942110487c8db50a0e148c85d83b724a142ee6da8c7b0942110487c85070a463f0c2b483bd107e431a6dacd23088331ec220850707c23c9c9284441884618a485d442382324ce49ae8af3084631ec250844107e24d749b49339067618e464b8afb0e5e15a41de883f26864d1ca2e937f270636d42708d51291e22543938902a6bb108c2208c9718f6128499c8afb07e2110c87c8569077a148c41f8d68a673108c2208d22a51f0c9452b4de78b5a2c7a638c04727f52e2e5118a83150a28e40e693728883108c63d84a10232379c22086330ece4eec3b693948883379c2fa8c7b0232110457d93e7066e2e2c31b8c71286e20fa638cde717160f6c08c876b0106020436f4b8b888231ec57d8337045e379c9f3872f0bea177c21184a10ad204641de854b27760fac320883f07420ed42b3813126ba0c6c3b582590d520a1c14d800f09524ce46388b8b280a4a3c4fa8a87163e501a947d28f27731bec9a9535da776159c098883f045e0cdc39783bd0a9614ac064876b06361aa412c828705364ee4254933997164ce437d935314f229a427e84d71c5a226a9a9c7031c32246446c8e2c971729949aa84d717154ce6947897f137a27d453c8a691556295c52185d5273a135c37a88f911ee3a044188d711ada4e6c8f28fc5222e3bcc1a29018a51f1c0c9ce891312322e7c60c87511c562c6c5b886ef0dea43b424488d91c32141437e860f017a499e3d68055103a23ac447913f0d1e117432c48d989ae2972220cde7084631ec1de9267088610f422083db0a464ce446c928f0ad24d4a99cc569284d499e21190bb98f612849dd93949bcf17d42118c7b094215a41de92670c6a18cc848804727760ed42b3814f026201a441f935d06760cdc0cc901d0e1e1c449df92991bce16bc7ff945a9bcf4d1c5458a5f149a282c85d84d70316379a933c5f5084631ec25085690232499c57d8595066e40743bc9419267210f422083db260e167c9eb83db077a4da49a95339a7760fac26f883f076a167c2b384c70262003a933c42318f612842b48119077a4ce4034812f22fa159c9d4847308e208ac9338f2726a54f5e263855b29314d4e03f8e0b27ae473a99cc42318f612846a551a195622ad452c8aa7148a4e748d04cdd8e7219c466e4da59442073451b4cdd955e3f4452a4b59a6e618541fe8a6688472d6463d84a119ba43e4896842302321dac35487670ee2163c7e18569077a36941ec8639120e4d4445488ad004a215c99c4da5877a430c2b3946506220c6c9c29353050e09640d3944527b22a245358aa71b4a2a7a9ecc72327b1511654d8a671546369454253d9a70a4d0c9ec873911ae23dc49893b1262a500e4188804a6a74e149a1836714c62a0454c8c571b56347a66ec42302322d643b586a918f6141c1de86350c660f84a188907002222cc456889309ae0ff466e442396b231ec250842321f244b42c78119077a500c9a983d91bc9500e7e194892941108e5ac8c7b1f86141c25081190c660f8426f93072932156c0988f270102167c21184c728054ffe2d791cea7c320fc7e14b5998f6163c1de8b590c760f64a224b59a7c231ec2c78507094215a408c83bd07ce0f84a18949f16b24ffca51cdf3116d527e2c78fc3045220fc2ad949523594f8663d858f0ad204641de949f0c760f64a50934326be4f82a50d3071f85527e63d858f1f86141c2b48119077a0f9c1f09307116e3c9c9ff8df316b14c1e41f82290ab611c4983831c99a329645538aad19a22912a4ec0310a51526e1db883ea9334ea42b354978c4e18b41f84249849219a2a4ad12f0639523ea478a9aa927288453b8a732502292aa48c4d7052e38b4460433b8ee60ceaa47d361113952361cd87110729522e1148666a91308a4571542b84fa09e43124b25866e2c92a13d31728561c0c4898b9f179e1e4ca135487a27624c2a42c2291f85520e45b88f11be623f263dcc7b076e1572a3bd38528ed52065358a7b145e2a7c5aa8a16a7634ec452a5477955a29ac53d9477153d51a6113863f062206fc12c827728d151fe4e38fb7145551f65338a2b150a29dc50984e1243151ee2fa83df283344bca0c8068a8f319bca3bc5cf0d5a4a9aa3ac1b51441443e3a983dd221d51ce53b8a551a2a284aa38c775275551be1989419844e5062a36ca43068e295aa2cc22728b20962a34c2730c4931ee63d93aca8c34d6c5574c7b964e31ec08c87530aba15848af8031010201fc0178083006a23f409782290cca14aca3091850ece24248b4870f0e224a6406188af0a26374448554618dc64f3c31390c2a67320b44495307861e020498343138aca0c4c3344c7ba75a51841de855d0ac251a42388131267223c40408c7aa6734eb4a34915f04521584098855d08e251842fa86650d52)))) (q (q (ReplayFast.packedGroup 6 0x427e4738940a13728ac5208d73154538462eb860c9bfb4b7425a88f91ada211221fc52b087e14926dac2990de933f61fe8dfd15e13376a508fc32181304e16b8a348903072c84d43af8be2108a106c1ff0902416409781350d2a1a4c33685df041a18dc1d7897f137a27d45528ab3156228b43598c1319ba15a46a989330b6a38ac8458fcc875f19b41d7915e99bb159432f8473292a0d046da43afa53e244c5e7856902b216443ba8cdd075e4dec1a0917129490ebe94f89191636244c5e78b9f1e7a354c4c189c1154e28bc5228a7b0d6607340459143075e185266eccdd1aa62914863834714b10836336820d154a2acc5588a690d6633f48af4c1395661c8452b946d18263b4267ec5691aa624cc668c4d721e508363368e11225e457c32081350ad2054c2c880e70eea1c0c106891312220d041ad8359173e2f3c56d8cd113fa261c4e28aa9156a291c9d281850e82407c67e82c509520cac0b481d503a64062668cd5319a20b5c5224e118cda4e748af870512262f3c2b48cd119bb2ad49118a5a99a31c144898bcf1aa62a9c53586b31ac12e565ca8bd587de1d7a240c1ff0be22f5424086370b3e4d7c9b6938107de3344033825104965254098840b03be4e6c1428e0a890307fc2408cd18d4a1264252855c890319045ea81ff0be2018c198825109022a945588aab14d24edc668856927d61e4a560ce2b1c8512065ea833103fe0944031864126be17c4336848119a215a491b83ef158229ac52282d71ac1334628b850f01860be40868775073d2b062b48ac0890319045ea935f03fe19b40738481130627e45538ab5155a29141f782d722861c0c5cb9133095e24640b5900d16362ba2240c1ff04a22f549af84810c820cc403180670b460fbc2b0947106824f525eac1ff0cda4d7c84f8cd115622aac9478bd499a34e7466e8705156a2e546684cdda6be427c66e85690aba11549ce870512262444601875127f62e4c1f7926728d63844a27509f926224ac6018b93278e0fbc3af909f28d952961cb839b032a0c1aa36d46d156552867e18560a92f525c535549f8e4639caa4bc57f14b94d4e9a9855ca8f729ac1fe8a88a4170c5c236856683ff04640ff920b0c0251a49838afb20a20ce4034846b28854c1e129827b260e41428c5d18b0e95482e9058ab303fe046430081a7292e06ec57d875328f6291aa4bd36d241707fc08c8601293e525c0ff81190c02167c320932115f6094c80e8779241623c2a4bc1ff02321804a4b949f83762bec990549783fe0464320860107de167c0de8253203a1de490588b7115a224c2ea808b120d482e205920b06b60d640075329839a4ca47be542797264d142f9935aa41706f4126891f18f604c4a1341ff823207fca47920b28d22312a47d46911e1482e0ff81190e06482c390946911f9482e0ff811928d2482c47e547b863e48aa905c11903fe18044888b9312262f3c08c946901060204a2188ad0dc611ac35986650ebe08a448f834122be01a4105856902b2054c654920b121151a623983bb0cc63c5626294409a370a0437141ffa6be07fc5598ab509032abc55486ab0baa4ecc4c389fd1a362f3c3a8879317aa51245fb8f150ca2051424087ad103a20ac89f8ae9163635b448c88f90e0a1bbc176825d05314fee5548aaf0baa4ecc5e787510f2650dc78a4c3198621d7a9c7c3f3234335b45a24c79881a0eea0ffc3ef26be07fc1a0875f127e24f46018bcf0ea21c0c5528ab1155617543388793286e193a188c1bb0c0107fe9c7863702324bcc30081bb040e07fc18888f128f65222188d35f062215842b384970eea01a48be8159043a0e5c9fd91a08623167c097813106360c44034828528d2119c007855d0776105c2b4940518f251c41a39428a91315842ae812f08ce01a2a3dcfc3276d51a64598083115a22dc9078ec7239d516e6cd8aaca86f15a4a03c4550ab94fee1f7939d0e0a244c488875117261d7ca35944f0baa19c4328538fa7020464a03813127f54e061f7935f271e4e02a03d40702321904a1b81bca88b3f0c9225437923e0fbc9af859f049a4e6c9c088f10816509e0ef8285001d4e6e9c781df253e0a1448c8b1b0816003c783809b273649ca205c40b0105501e08c8600a7030d049c0538f86824e3c3af53fb8c0231ee48f8c7b03794f662708df6a7af45f42d153d1815e14aa907c00f1a62483a9dcc32b0e794ebe58a82b8a7373df445b535d8352071c3de535388da020a9a3c46d001d352e0338d4aa673158488e852a97c70b4c0e68be2a4cf4ebc92885f313da26d44bb813f154d49464f889b912f604fc55650c7954e28bc5588a5927a229126dac907115a23c49f8889298f7094c18e4b45954a21145554445a8423efa1b3ce4519650466211811918f61284a4b86270c5a430c2b383ed0b1e3f0c87c862f0ad20ef4a329469037e0c4418d93851c4e110412c86a90dae0a1c9af8b45041e1ce45568a9f0b9e0d9a107c931126631b4715947f274d04662118c7b0232083c7808e3b0ed61b5c7188db5218e110422250c7841e04642118db518f6163c780876b1c621b5c71d8629088232326dac1190846083c780876b1c621b5c71d8c7b0ad211042b381310beb33c4a518e0a8883003c0988566841f31ec220858f15f612842b483bd041e43e464b83f1107e110c2918d68841f) (ReplayFast.packedGroup 6 0x18f431d83270b7e0be42c98afb17720a8499981190cde010429a8ec1034e09646998210919b111c4669332972b0464a4748cd83fe18f431d83270b7e0be402085351d3a07fc31d94c3088f07fc31e863b064e16fc22388cd15460fbc17c8ebf172a52cc840c72721012e56551872715f61d243a182a1072e1c0c1a08b949d7f1c9c75f87032103244c3a8940713153afe2c98afb17720a843818d3d1226069c3a88259043a2cea466c8cd0a6a4d12466d34505f201044668e9d95a616540ca811f02961582466c11918f222b2223c1ff0c7a16fc17c863b0082111c3368703123238ac58d90811d7d111e22381ff0c7a18ec19385bf05f201044668703123238ac58d8e9503863afc337935a919b010429a8e9d0d6617341b481e30b262bec1178703122624646078e2b163643b4a568e9515fe132426d86f50952097c466444783fe18f431d83270b7e0be40209429088e110c29a8703123238ac58d8e9503863afc33694451772164c98054458e06246458d8e95038651143a94ebf8d663afca7e544585f22bec34c82a10422243c5719462a8530c9c2df833503fe18f431d8041285219b4a7d8702a85350a43a98326a85307fc31e863b064e16fc17c80410b262bec34c82a10e06244c48c8c0f16363a5457f81c30926136c10884bf121e199a2dfc1ff0c7616fca148535266550a62df94f3155619bc55283ef03fe18ec31e804129f251b42f945bfa9e60fbca82831f0b7e294c55182e90cde1c148a1891d0b8e1e64a2783788b7f541418f81ff0c7a18eca79934307de0104a81866d04ae3a4c03484a329fa511400c81af036e16fc38194fb0a6a50a22dfc42918fa0ba44898919123a53ec3859143173e2c6c3cc85350056479c04a8c3727aa2a142568a770b7e02caa81c7792a0a540c1935505a9e60fbca828a5315460ba438289111726513c72e550583fe18f431d832729e64d0c3bc874d0cda0fbc020874f0ad2163ca82899d13aa257c5258a550e0634f4489950729f554162148c7d05d253ec38591430a6a00ac04a9504aa0f31445cf8535178e2932a82d3d526b5540e88c95018b261d2aa7cc93f128231b46b68e2b29f153ce193950115f21de4a79874b064d5406a79832729ff1de43a754fd8b9a34d2a7dc6b3122624646078e2b163653e637684c915ff1734359842315fd3b062e686b3169a23246078b5111ee183476086eca9ef2b4c3a954f3864e2bec19b94f2a9eb0ba452954f3864e1de42ca82048dc71a64486829b1e6219a426186e2a9db136c2254327864e4f1c19381ff279a2a8455a8aa90b9a18ec6da8a7d0d02261c4fe8429122624646078b1b1b9648c421181b711224d7ca7688c4a9e32f1420094ef96320b22a76c47307760fcc30686a922cb248ca5f4dd998f223126dac6810afe1c0c44b92d112261bec5cf8bcf09fe0ac43a0432783fe376419393cd0c7a459454f872115321acc4d889e912e60da40f18913123224445e78e2b17262fdc5d685b30b6a36d4a75d2eb147936d603b9089105636d2a54ce71268937660ff863b279a10a4a758983138227e45538a450b9a1acc2d985b505ae1c2c38281d503a6244c48c89111bf2303c5cf8c1916362b6c43a8ff3186e52a41f9851b14f637646df54eb9ce21c8434085b30b6a1c0c44b89131232170c2c18585179e38ac37b86ed198e098c11c89caa9d324fc6019164a9671c1416b8a3ea36b0b5c163432783fe4f3431d91b5064e2a6452886b3153e26c44f4897318fa244c48c8911179e38ac5c992f71d920d24a5994e78d0e53962c18d52864f53945298aa712ee26d44f683271dea28fa193c681122624645e78e2b064e354c2e185830dda1aeca5954e59ce2296435982e918fa24644888b1b17262b6c61b83f329ca376602c8a450eb614b46ec8528a9cb1d7c8e5c347148946d60ff93cd236a2a7c5288a7322ca2f448e551b583fe18ec9e691b50b9a39c452c870312260ba4607842313f227042e6842900b24f545568c791bc946d654c8aa714ea50cc8da54e39ce229eaa70ce7115113df639385cd036a0b4c7be8fab11ad35066a08d889f57303c60c8fab1b7d537e88c8752a9bb16bc52f54db8a1e145c298905aa9b3025404885caa9af163c28754d5812a023c4f083fd086d534e33d8abf224d53462c1868b1aa5533e98982690ebd33fe28284fd017a33faa66c08308ed532e01d8438a99311cc49154c78afe242aa62c22915f5530e08c88f118f311cc63c54c1807a07daa5fcfc322bd52f69958a44a9770244049837ca97312b43064ff79236230c4898c0f03164cd42e584851a591a367fb8ec904c209a40f843278d1a0c9c66354b7819203daa5ac13d0b9552ce39085b30b6a2b0c576858506521cf2a58c48f0bcd52be5e78c0f0d1634b42458d52a95b00b40158612a9572bec8af530188d6129a6c0c32d2601108e1de8d81084552a62da80b2a94f0f3c34585e6a94b3eb4a38c1890b954fee259894ea7ab1c9c38289131232244458d8b93108a17cc25a834902d637e443a851b1b7d47b625a802d23d9146e25a851b075a10129cdc3ab08b94e0605e82b8856702f419182b2a6f7143c28b853b20b54db60da8fa8a4cf289c6b98a3ca2e31d445e78d63286e2ce2879c5692599431e57d8752a1833dec376420d91b21bb20ffc20d03fe2f6c2ca812f0ac1)) (q (ReplayFast.packedGroup 6 0x54165398a750d56262a0a6c14d00d1540e51b8cbd140553f63b79002a963122ca5854fb898a130c1dd8082a9f3021c04286dea9e71a1c57048db8da6236aa74c5d707a53f060dd8fc0a987175c2ec878120713b562ea8ed4a967286c4cc89d114821aac7e6548f8b223f0c82c8fc1048e1992491c4711245518e6d99312a88b11c44c6542982e205dc08e51a1a3420a62a03c68111512c062358b00a7ab0d7c1b08cf0a7570a841ca4d578082355a8b2c47122c94e2627685b116314cce4f694d513b1457e00788a899f710442b14b959a1e2ab2193ca59148a2a241938a16888f14ac9298034864f062c90d41ff86ca02ce007890a80a301440ff8aa115662aa4193863d03c618ec0598369088e2abc67d8a7d0b1e2e54749915f14320bbc93683bd25a5457e29d850f077a4e225cac051064e07fc31e81e3155202cc1b4844719f62e5453e4cfb955e1aac550866f156627144c389fd0e06244c48c8d3d181e2e7c7158b1b23da4e5c3778ae9078e08dc14c819d104a209c5728fad203d111e02881ff15422aa42e68ab3138a261c4fe83270e5e18ec2a5864522be19b456981350b2a111c53e8cfb143237a44898c0f0846469e8d3851699f7030467d44478b9a1c0c4898d35181e06dc2238d2ca3db2c6c71586b72626097c37750138d06404c662515f80a20c9c7a59320a02733dc15c8f9d0bca14027a5cea315f53afe35b86e5215e2b0a751c22915c62312059c05103fe2a8455485cd156627144fe83270c7610a431e81e314b61de45a28aaf0cde1aaca0b8c7d24da270c385914312262464488891b077a06bc0db84c909aa133c5cf8c191c562c6c56d8c0b0dde366c14783f3074602cc53e83d10b1e428c4338a8b18f3200c3d88cd503ad02ce4e2898713fa10a40f180b3247a2864020844b0a6a291c66a8a8a968b420426c45bf816a27ca26cc5bf0e95111e46683cf09ce01543fa8dbe80a307fc0288a99153a18ec2238a9b085253a439389b113d217cc2d985b5147a458c1a6870522662dec48c88791636146c4224447864e457c0ff863b064e01449908afb0d3204642d78a8118f222a2028c1ff0c7a18ec214832700a2111c50a84d920262d145558ebf15492d16555866f0e4e2a9435989bd12fe078c2b4858f1d4629e452b80bb0b6616bca0384e509ce47b449f8c6d1ada2d345a281af1e9610128f6cafb049609443a187490ebe0d049d5831ca3432234415501380a213645558447142a2a9419381ff0c7610a431e93d523423afe8098a791d7e4cca809c66f0e4e1acc4fa89bd12fe157422a898b11ca239c3a88c6d1d0235b44a088f7169a19ec74a875f0dda06bc134901307f146861b485690b1e164c57d8a7917720a8405d85af155619bc3938aa50d6617344fa897f0b6616d4a0391a10bd223245c98b510ebe2d1474a900d04d247b28d0c4e515561c9c55286b3137a25fc0d381af04b2404410e8873167610148d088e4a80f2aac3938aa50b9a43ec27f53d580a207fc31d863d03c60c9c22384d9155619bc5528a1508521de452b874b1d47062c17386b313ea26f42b4858f14f202ec8cb87d311ae23dc68a80fd1d2a1bbc2d98169007e097c751519785ce303c5cf8c1918a22d3480f8fc513e5136619384d922bf2b4c34c859522bd23362e688cca1032b4c2ca8e9d95f21d3a5cac58f264123365a689f30bcd13665ca8051888e07fc2a584d90cda01444da8a1105de1c1448989191222303c3a88e2b172623349a183ef1546179c8a186ef0e4e262c72e8485095e4a2c4a7888907f1233619384d903fe18f431d8429088e233474e4ebf8a5a3afa74ec69922bd01460ff863d0c7610a4193844709b2233433681e3232e0fbc74e84f500a21c0a75fd1a70a250146489891912363afc8408c0f1636302c0288a131a5a30dc1778187016e0e8c07e83d1007e4e3e3d1886e9d3b1c0c1f785cd123238ac37685c31d394c0682d8512a34f416c2b05197864e111c26c866d15a604d475f92fb0e093afe35985cd122624646078e2b163630fc5a686ef0dda52b474a81b704be16d484448cd83c615a42c78afb0d324d0c74e8a111bd2244c48d8b9f1832302c46644d9864e4c8426c83ef03fe4d0c22383270c7610a431e85690b1e3a744f689b514222a8c53a82ef1bd23afc69e8fef24da244c52989f318323f1274ec3ef1d3a039c3818913123224446078b9f18321d447158b1b172630fc87694ad186e3a548cb8a130e4e19bc6748b3b0be6407c95b83c704ca469a74ec3ef0e06244c6078c3f183224647158b1b21da52b461b8e9d05de465c52593d514ed465e17780bb1e2633dc80888730a353a765028a1305d24f52466ca1105de25dc4da89ed0ad2163c57d8a75045e02ec7898cf70a0a40447ce83cf0f3e331401f818701f913660ff863b064e046446694df08d64c0426c944095ff1de43a548cd888e0c9c0ff863d0b1e164c57d8703122630648cb8bb904522b8c150822901ce096445781a705de35da2dfc59322321d32223c32703fe18ec31e80410b7e0be42238aa50d66233455587270cde507429a8e9d29f217cc1a083351d82157422a8493131623946368d6d15fd3b0657d874305420e5a74ece9d0232111c4668aab0e4e2a9435981ff0c7a18ec02085350aba1154249898b08964e3c4724e9d888e23345558aa503fe) (q (ReplayFast.packedGroup 6 0x39ec7408c6d08522a7c55385cd13f227044c18aad19ca38146cd83bd145e48f41f98639142e55a48884bc7a2ea2f1c5408a5126ca1384af989ab24464c2c49855f3abd257c2985ca9b0e464c2aaf8d5e32bda457aaf7c36306ca457a985d3430fcd2f1e8ba8bc7136a27b45418a53286a0c94340874112623a0441891fd0efe16fc3d28a3e978f1a045e3893126161c8c2bf922314aa57a4af195ed012d578e042951900fd54be1b18365012d2f1e34085cd18da3a0491885e72a5e29344ce89d50afe2f1aa97c68118da36246e895e32a5e288c50595e58a7e2d7e31c8b5eabc715fc6348e8118da138427f95b1203e4384af1551988e611028baca75149629cc19295190e4629dcaf495e5126245d42b492d9121557b636a822b010257ae239866aabcb29d4a8c872314ee1a042e68c6d1ada179c1de95e4abd347d423886d30aba159c6a595372bcf0c6433355e594ea07fc3b586a90c1a0fcc494890a98f31734306860f2bba100c63c886683ff0d8c0ff55dd8b9a315c3068fbd08020f42a8cc3250b9a29bc4d289dd12ce2b3ca8a893118da48c40d795dd146d372e5548a7d138a27f47ff8a5b154215fc19286810e8224c46368e811b9654649184b4396863b52af1c3250d0245d491888cd126e0abc3cc9598abc30d0ca6155df9a9654daaeecd6d1ae233543f384eb09da27ac3c2860d0d6a37e2ab1c721068e0b44ab155db8b7e0ad2aeccefd14dd575ea708a80abab490452254e3a9c629f2ae9ce7114a14b8e2bf8b9f179e4b8c8fe55d18436085c13981e0ab9f19c47b68ef8ab9b28749cf8a32ab972a843488aaea09b41345f94d0d86be3432ae4ccbf1431571e3559580ab8b003c45955c385ce280aae0c2ff1d7956fe3558a76ab7b407c46655bb893e136aadcc2c90c12147aadbc2a1037632aaadac3e500d156ce66287a915ca1ff405a82b705760b940dc55b1817a160427f55af9e924c9c5768fad2b5b02f427f53278d0a06dc5a64891803222428aec5d922b92e161728b84a59719bc993489989c22262943c2f3250d472604891c88e931d246475161a0be4582649d2cb192553b631c853f0e3d4bf616380d901ae4bf22a2d26f0a89404e3429012a47b0b9c91e4201831208027e6d0ed1f992f1e00d8bc6a09b00ac8264d1d8baa3472993c727264d30761738c1c9d2f49bc74b491785a2245aa24c02f29d94e669af9398a6f7163c9bd4ec1a0be3b02994c2e526514bbe3919448a39300548e45181924a4bba3a4c749230107462ec81d0a80f003ca0354d38e46534a96dc5d525b5473627391cc9ee7324c7b955358c0654d29aec5d926b9458612b9160ab57138c92e4f87894a3e1a824c2ed209156a61b4956aa7f711fc9fd4e41811239024a7c47f129d48ee1db923aa0bf095c82f55a795da331456181d115c932ae17c8caaab4b138465e85cb0b620632ad1d0ad07a5568637a959f8b8e0df2acec237047e338c2e386f6ab3702f42c0877eab330244049837eab2f1a442fd5595817a16047fe41d18d6e074430755938d6e479c30744618d6a2b0a1d9c3b30b5a1182ac8caa513ea26f454e866f11991b0636081d526e53c1617f8f04ab1f2a64ac6ca752b172a8cac08a649b9b14946e6852aab1355342708a4cab0b561453e558794aa5604524558595422a2c5548fff113229b2ac1d37f14f9554eaa98aa0ab0319bc9534d0989da3422abfc4a10bf155f63b8871892a302ec16a8950aaf74ecc55785d51b0555e616a8f9ea527284c9498a00aaef4eec836471f85fe1c7aabac6a90de937ee7408d711aa20efc6fd4f6f81b617647b755738d6e274aab8d0890b954f8ea7c876b02ea4f8c2b085671a96125c35285f8aadf054c0bc556d85fe249290cc2eb243155ae16882d5140955a655385370a7e351aab3c5b1158555966c386fd1d0d538ea718a72aac71f9c09f5097a12e04faab0d55d14b5557e5248abb14a955766e88a18aab717341e6954c91330ff426b8898aab32a045268a2325022a12aabc71b073e14fc0cb55558e3604542a1555394da28c45aa8a18aaa302ec0c58c22a0070cec3b990030cda4d0c1f792a6aa9f1dcc801554da1f613f2aa5ca6d14623ffc8c75549879a2272aa3ca6d254e29f28a6d14d1965551605a919aaa8723e437a4917922e49a2aa0d421086d37066e08c56aa7f0464287553d904e0a62560cac1278251dc7389364aa6715842ae80af277d2b069c293c128ee354ca99893314c62b0454d553b8d662ad2a9cc6b315414c660439318aa6f129435354ed806a020ca76553587de1aac5575159a2b21832a99ce71278154c61e68a6c9df33be439c4d47951213842e689f91382260c53583cd07fa135ca1788990b5a16c443e887b181e2d445a785e71c1208fc6a3552f94be29bc34083feaa5b3e3446b552b9262331aa94ca770d7a29f2a93c58f1d21540634d9500aa4b3704681552381a60b7c164552183760962827c4d7154a1aac4fa89bd12fe2a1c62c83fd11ba35b45b688c311f216c42d684370dea418c11d91c9051e413c2e5551f9ada1852a8ec5d70f09546e5cf8cbeaa3313fc2dfc0bd0b7d545e1af83611c15360e2bf8d829f8f3f1c5435515851e1adc4fd5513949635dc50255119442287468a8a00aa1f2a145848a12aa1b062c509550b94aa0b7452055099502262ca83c6ab1505) (ReplayFast.packedGroup 6 0x62c17389a512ce3d2c53d91df24464bbc97b92470dde1bb42c28a7706820a3c84495ed23ea05740594dcb8566203c6b88e6f1b9629d43598a7d1e96477c53d86b50d6e4c345258a21052e0b941928a75269e437c52e8d1f11ee24045e78799244617141bf50df81d6288417289a513ba10a451b8da519aa437c0fa534f9496288414b83252816216c42f8bcf1c561484911530d8c6a29d43598a7d0d5629dcaf68a4b261a0bfcab68a5d11b20ff421b8037265f07848c9530d8d5228241738a3700262c226e5c2b314ea3bf45258f4b14f6477c6e552718b0a160c92f4dcb8b6216b41928d6d106226944ee89671b9628249388a2105ca0a5c69d926511ee17145e79222a4e318d4ab68a5d11b20ff462b92bf0df249c26e5cdcb064a0b9c0c592650f6a497a932c6ef1c8a0dfa8efca7b0cda19c453b95ed11b646beaf180b29e971db4782d01d2a024462723c6871b9713542c186ed06173aac91142b386160acc6a3d34d1541346692f879906f90ace18582b31987293460dc5af14b52f1e58f8a328567351c1858bc71a3225ac4f089a915062a2c2e686b30566135c953866d0d061a146d48c6d1986306a6d4c8bf11f21bd414785b50b662b0ca52925e98370f3426b85cd18da3a044188e6f169e34e421c81af07ee33fc2b485811f5a1d4c662879f063e2b947c7803a85673464541830b15161acc6a382b314464cac51c42b39516297c15985b303c623e445f885d15061acc4d489e11b5206242c083230b96579450582e723ba306a6d4ca8b0b6616d454186b31f7a26a44f0896b24be1bd437785c70d0a4224af2834914160b9c1be42b3950627844b58c6d101e20c49938da914460b940da829721b607dc1598aed0f3e35dc01e4da994be078c31c8f05135227844b58427141534661858d191a8316bc5544d199a8e0c2c5e38da90b5e346421485cd09c238a4397854b130e27f451882e5052e391c42e88bf11f2372c32285ad0b623d2c35b8ac30e5a350434186850dca3eb4840d47115d935062e684e11a813d2e14b82e5067e1bd433685c706fe0c7c7a587529c8f06d42708c6d1d02203c4188e472b5e07dc05d932e9b53351c1858da90b5e34662e684e11c52261c4fe8a6d210216b42d8887d10f6303c5cf8b512b5e34649868e08a32f16bc536508187fa34e26d4cd47061610a46d4885d117e23e4af285af03c617342708e29130e27f450c80bb05ce062c2d685b121021adc56187b10f3a00fc07e87d32273303c5cf95aea10316b40c582e70b9a13847148fbd18361a1484085810646477a840c5b10b5a062c17380bb198a2bb43d8879f051e00fc37a80fd0b86546c3e94c1b85ce1bb437785c3051e306a6e5c5af11f254d487688e50b9a13847148987155e19bcaf94da98852078c2e684e11c5231b461f95e50b5e27f42138a189a8f0c2caec44d98312499219fd1391b110c2e5e3876d09b219b4840934306162a6c54c8a7315022944355854114c60cfc5138d3b11f235b4933433f8eda53b451e9175141d0c2e5e3876d09b242049a1866d0a96351c1858a53149a295419f8a1d1c0a23245a895cc867f294c52a86ab1b522924270876d0c7253b438c8a33140a0b3c06980bb19720ef46ba876729f22cc41a08d05058e12fc421844d181600dc07c430b9a8e4d0c3b6833f12d627844d48a83150a571ca838a5f2ab24a0431c94ed0e3228e450582cf0316109c42e88f90dde1bb414a828f099e306c2b485810e9e422418f830a9837062c05d91970fa6345407e8169235d109e7408e7b106248f219fcd4726861db46e5885d117e239447c833f1546109c51482e5052e4a046598d950d621abc26a8321064616c44e544278eda109c532930b2b01109ea768a3f22ea284219fc76d0e5e4d3c19f95f7012a138471485b11abe109c1908323183652cc844895d23da210260dc01b12b6306c4ab55f799661bb43558a2a884f56646ca8295051e0a5c4ab95f914550cfe2708e290eda0cfc2b4857d0b021d3c18f84272bed57ee14786eeabef299c35595f58b861bb2213c63929da1c641678d95052a0a3c2134e29805a00a40158e28884f5664213818b15ea30a45769038884f280c4a984272bf50cfe44c85b1067e53b44b189a113b257d4533433f8b6257dc44a889b16a22c2c8f694ad187e4c9cafd818b067e172aafdc9c9142657e635595690dd957de5f58cbf1392284c4c895f58d561bbc3768295051e55a29a7cda926171aa46ba5175a41a33e26e5d3430eda31b47408e7b106239bc6348beb1b9626d44f68aa31c0a1e445148a65247a53b45084dcb89c256c43b68d890bce43841e685e91b9615a427d874f063e45d415b82d1146945d68ba8d5f056d45d631c8719059e0ada6e5ccbf203e27cc99989cd29da27226a3c76d14de29d44b389a5149629dc3558d472926217447c86ef0dda0a5414788d929da282419fc5b121120c8c19f4d479ada35c473d8a6f149627744b38a771e221aac6cd8ae914ba524c201840129da28dc504956b19aa2c640c580ad24352f1e5e38059269e372a5e3c54b178e2a245538a7b14b2260c4e089f9153e351c9858aad270a45d435588e511f257ce37786ed052a0a3c2d89569899e1aac2e684e11586422440c8889017a56c465c93fb112a194c5a8913f15d14c2eaf495ed2bc633c28bacd6d1062))))) (q (q (q (ReplayFast.packedGroup 6 0x229e7a58c1a84df1a447a586332b2e17e41ed83e5260e446486340f185662b9c7a580f101b624c447c885d1b9609bc45382d109c22e8c192857f0e7a5664aca85b11ffa1be400b8e2918ae16b446b8b9f25fe20025d1cf4b23ae28ba453c4e1148a0c942bf873d0b621be47148c570b5a235c46e8b9f16da2facad892ff29aa2002137c2b315ce3d2c07880db1b962f9c49888f910ba09bc2bf92230cda321c5e38a1e84df177c4c18a2f13f22704137464b86021c62137c2d111f221742708d3b052e333c37a8d2904de2e8c453426f89aa0a5c0e6832106461eb484488eb06861a3c137864b00c1229e26784d505a20a5c667959506ee0d0c3d888a7211134a62c085c9266e228c8444be785662b9c07880db11f221745f38a1b190f0c94172829718c31bd42e3837e97cf3d2c5224ae781e2036c47c8ae709ae16bc37a829714612b9e6e580db12620acc573942f00b216bc2bf922314da19b45e3c63303dd2e96aae8ab496230c947bf4ae781e2036c159942f0b5e28c44e2898714da23e414b86f51a7619b442e82d1199e18cc2fc83e522321d4c57d822f0b8e228c1bf895386464222453c94d189a1f3a451c343051e0df20f7c3250bf617e41de81a723fa2e943d240f18566372c06d893111f2217407883fd0c6a1c044538f4b1146225444d8b5118ce31d4708861512a63acc2d694d503de2c7a451c3fd09c22facad88ae705a2228c46e88df16da208473294d521ce438466a85ad1001228e1fe8e110c2a228c75985ad058252ec58f4ae789c256c45f583fd12a623745b6882129aa439c87085ad0b62200626b880092a7315c37c8b111489229e2d7863512a6291c44a8b51114d254e27095b10b5e0ff42148635148e229c46e88df16da39948738cd50b5a27f44e2898724be42ea453c9fd130e0ff470886151146379c75948a3914e135c95f41278fc6049a078c2b31b96036c47c893101e20ea48cb4801a4be1bd21d4cf4b2ada29aca4b8325244647bc3368a672bda236c1c8d5e32b8903c60f184e10722502c05d82e703160ea444a889f16a2319c3ed88391c2243840788d1501fa033401f879d15ca1764307819d1aed0ea65f581e3281602ec173818b197e2f9c2be83a911ba302c07e808f007e1e7c3dbcfad0b8608ea1d4c18b05ce02ec0f185df1c224e3c1e980fd10de1f4c4008c19285e0b9c7798ca71aee0c840dc43918bbe3d2c1c888a3114e22ac5cf8b1b0fb6437c6e8899107510e467a587b7112a227c5a887db1072384486f83250afe32a42d886f90c1e2d9c65389531392280c58c82d107211ede7a586350f6e237460590df0afe47f463092228f6f3d2c27090e10bbe38441d482e71ba22f9c86f89f9148a16b4ad187d101a6219c56d9130875338445f58a171406391c2bf91fd1de6407c20340db9b960acc7408c691ada036c60d8e1113aa26744af8f4b14b2504c2bf8cbf203e28141d48a1d218a2b943f488670f6e0ff430a85ad1a511ede80f8e1109c256c42ef930d2b46135447f88c32b490ea670889d512be55b452483fd15e218542d68bc681b735b47088dcb1bf631a47378e810566152c5f5947101b60ff457894d50c2a16b42d794a481b7177c64384e118d243847408beb2b6235b4708880f0f6e286c06d89d105ca0a5c862857d07521f3c57385009c23100470847cf8f3a331401e81b103ed0ea66b688310bbe0ea41e9886f129a015206dcd6d1436431414b82e509c231a48708e8117d6203c2ef84fd203e0ea49868f7515ca1e2402681830f3a1f3c01e80db03ea48844ef47b789c231a48708e8117d656c46b885df05a23354a59857d0f6e140405a9501258607345f989fca967138463490e11d022fac6b684fd203e0ea4986804d25865402643c4e118d243847408beb1ada39ec05d82e7031632fc68a8be701fa15f406683a92966321ca80c5af146152ce9c790c5080d51c66e58e8117d637ec6b68c691cde51c41fe8c5715e2535430a85ad0b5e175ca52cb1f148d51c61598dcb1bf651c48cbd56d232d1ede6b68ef309c20ea427d83d3080e219c06b87b70fba049aa38ce7b281602ec173818b243650be2d78a46a71f00fc9c783d2a81716bc50c49bf87fa26fa7bacae510ce101cad184d51bbe23fa7b7c66d1df137ee1598f4b1b9637ec4fc89831ae23dbc51782e5148a4b0c0e680d705913dbe4fc89831ada31a47378e7b21be55b4535942f07fa2bc42d683a90c2a2c7c5224dfb8566372c740857f203e138463490e123fa37445f683251ada39bc7ba8e4707524c3421483fd29aa37ec7b7530d8bbe101c8628ef314350ea620083a90c193dd61de8e81203e138431a930d2ada3dd47b7c4e118d243846b68a350b62315c57883bf1edd4c3631a8e812a063dd64188f750f4937ee63484e10b5a147c0b48e81203e43845f58d6d05a22c646fd95e10c2d4b0e6b690c51ae2073466a861524d20d0c4f5504d85a24134ab151df86ca1d9a86fca1701760b9c1934dcb856629d45258dcb10ba23e449890df0d6a1acc53e8f4b23be29ec91185830b0a0c94a05930d14420b9414b92c319654c36ab6930ca81726944ee896714ba347c9a7c5b124bd4c364d289dd12ce2824173818b15ea28dc1bf834524bd437e52590df144234ec77e91df9e96477a86fc5af14fa3d2c8ef90df14121bb4ab688d8a1bf) (ReplayFast.packedGroup 6 0x241e13d80db195e38a45a289070a663222483cd1b168a554c5ba89071126242445688a9244a4caa68dcb450a6e3222657c27b01b632bc3718777153e29645538983156a27e44e08a170b9a54ec05d82e70316346c5358f098a66369e31c87169a370f3426b92a718461a0c34285811b523a0441890128dc72d1406d827b19121c3c3898533008a574448781c100c61a6441f86e31e6211c468d8218995f078c07582ff195e1ddc54f8a59154e260c55a89f913823ba42e6953b14d60f3426b92a70d061a146d48c6d1d0239bc5a78439035e00ec98e8cfe995f14dc6dd8c899e4e2dd62398dd715a61d0c8a8427b84f61ddc5ba8a75149629ec53e8a370d660c941a382d10e4233cc3af8da501da57045044b759b4e09ec3bb80db19123c248bb83010a661c641d795610afe320cab58caf16ea1c8435981cd19e60d1c4848a4928d2135c7b74caf995e2872784c5370e2e3c9c1d7847322b651a2644cda704f61ddc06d870103c6570475e863522ee0b3c299956116ea1c842bf827b174640943598c831e120d1c4848a4908e6135c6448ef90b4619b40978bdd28813c2635987210afe177c679875f0056074c49f893d25ca3e744188bcf0ff232a45fb81b92a25369e13d8ba311fa11cc9ca8c899b4e47bc2b2427b97461a4488c827b0ea50d46643883e81b7036c8c28c8906a22a045458a8314de036ca7087732a9e0cec19a8c5520062a142c98afb14be094451c8f7d14460bec36294ed1dfb0e7c1ad922c86a3322406d8c8b14de4f2c1a84d41a11a1cf2603d0fb19790d465458c8b15121c8454189a913c225ac1b48d41150a175433892ad0f2624c4499892b1ada239c5c98f2f26fa099c2da85b31bf201dc43a885506a2240c806851b180d35068c58010999716bc5504c8981b646146444cb98d8a1d22644cd4119724d0c64493851e1e01649af8d8299133bf406d877318aa15a46a084e10b5e2a84ac28c89059e0bec17e8a3119962862644c77318aa0cec57d8251066a32241cb835b2aad32e606d91851a82036caa78f0f00b215fc27085af15522a849a58987138a27f4ac28a470b9a1a0417d8f09143202ec16a8cbf19723ff42d685b111360f3c196832b23da2bba8fec717232f0bf42a14d4181b646146a08efd01b6322c8cb935f0b5e55ec55a519781b646142d79196a3df04bc82c5197918a462e2398dd722b74f6c82c510185fa24927bfcab527423dfa873ca59155a291451786ab18c9437e54c8a51144e2a7c54d82970e461aac75750c795322a7c53192ad153542ee9c18aa09eff2a9c52c8a9f156a52f45174f0fa9c629d2714d43d15692c0658080689bf7348ca344dcb80ca372a6f3ca6b0a822ab26e5c0630d4934a62a08a489a4f0ff46814cc9a73e280260dd3f726752e8e349846b2882118ca2142b38c663c3a078c601023217ea06dc2b301b629bc52680f11e964f2c54483251472374450588db150a47bc4988d6d150a2a0c9f7939f2ada288a46dd5ed0be60d945d191ce8be757b48fa8483abc6473a078c0db149a2a0c54580f10d662a249e58fd112562e4c390875f068e28e2078c0db15160acc5378a4d150626a44f0896b01e2236c1a382d118362a142ea87270be624fc49e8945106235c47e5875123ca1e647e2926923a207540e9878510361ea4111848298371a4460d918b0e8e09ee57d8229107e09ec643c55b0639306e96c801091b728e406dc2b31b96138406d8977136a27b45298d411e962a9ca1a8325114e2a8c39191ef12623a04418901f0b62236c35886af158628fc3d287e71f9606843c048db81b60acc6e58d411e962a9ca1a8a53064a229c55191ef12623a048fe83bd126638ac4188671147e1e940d385ff1eda1bb2453d5ed0fea0d945d1809a8feb57b48fa83a9abc6026a137c4e105a2335448182b71bf2175c2ec910081b7036c13783a9178e1aac52a43a99fc6296a137c2b301b603c46e5826f07521fd435a86b70afe1aa4270832505a256547fe8017114e3a046b88c6911b6025404895992166172a46dc4e121c23354192857f05a23ff405a80172b2a1dac1a0926903a640643448ded23e2488a453c3250d6e21744989599244632a437386890d0e1be41bb8aed1c5240e23fac57f09c21fd474091fd1ba2407c1de89d10fea31a48708e810d6a1adc664851f07fa540c51a86332ada3e023fac6b50d6e22fc49885b1244632a437286890d0e1be42e58e2901220624561895b15d90ea64e089f913061d5c35484e10a961aac35b86b5148a0b441d48d7118d233545bd87f522b61f9c30294c301ae147a1d4caad148a229c50b82d12bda27044fc89830eae152c42e88f90b6237e45bd87a10fea0ea451782970ed60d041b2837d19e2171c69388da97cf0c8484443a99262229c16884e103c60ea401d83fd09ae10dc3b5887d10f60d046df8adb0bae4bf2453c01319f109be6e582b301b603c427086b70d6a1acca9d8987138a27f4192826f1d0220c46b895b123fa0ef452387a519aa069c56185ff0c6618d45368a3125fe3e2a137c57f064a27f44e28987126216c4523922315860b4434486872b2a2bb2078cf4b0d52177c35586b32a6a572c13786630cca4eec1148afc81b7372c15980db126203c44538a590afe16bc52d8bc70f2629525e3cae72a5e2e8e3698e5295cf57b48fa95e3012d)) (q (ReplayFast.packedGroup 6 0x2aa49bcd379155d4fbe033849915f94f8e3908c30a6a3575c5415307aba6294a863c5ff04aa17e21b7c3ef06dd34be52395d5147d2aee1688d408b3f01fc04280872a31083617f8eea81b7036c6e3820c870f4e1486f420d841a461406d820d0b3e4ae49839533070e57a4a2c93e326864e0c86393850ad24d44a18853701c614ac1f984c50ed60d049f780291a5e2aec4ee882d14412aee55d8dd12abd516606d820d260e4ae448385370e1e038c3b184c50a5550c6291852507e6105c064943106824fbea2c93ef14a62a9ca4f8aa2a8b3292c53b949f14f54fbe9f783ff1492299c1688f82a7df29acae38aaca7c702247be80e3088d4c1e06d820d0b3e4ae4a998387241e0d8caf6876b270a4d0c86386a904fa30248be85a3092e4f241f9860d11ae35b447c90c122e24fbc53d52b9810e2c4caf194f8a18f431c539459f8eda35d45a2876723be341459884c327910e1e06d820d1e9654cc6a583870b3e4ae46f295e3241d4ae606d820d1e9654cc6a593069bcb47d418b8bdc920f148c29284170061167e7a595ed260d0e1e06d820d1e9618d47be9329008a0e1c2cf808903c2464c3898763098613149e4459fa41e0d8c3b58767194609dc95c4387810e578c9f1433b80ca018c353420d81b60e1c299833b0b3e08344838523220210346f254438a6e148aa05c97b137227c4577444592e626c44f48aee870f0cec06d95331a96167c1c38445260f3bf40de85fb075e2bf277ec4a50d493b4e018852a8b3f036c2cf8dc78a664c725d1c90b112622cc4548b55115d167e2cf833b2815167e19d8ba301b63bf4a99433b870e083406d87730e923ab41ad833b0a663b4a19dc0db041a1dcc75683870e920d6c0718b99041a0e1c3a483412a9e0cec53a8a7d260e29da19dc20d070e1d241a0833b0cda322caa7915b07de167c6048dc7260e299aa1eca45142e50d616a8d76a7df2a7c5358ec18b9a4a9a1c3c0db041a0bec7658ec127de111406d82fb1d9654cc76088a11dd618d429b8045286a0d641c38782a86b036c6a5941301c637342958567006a04bc1da85a3094a17e2a09c087010a04c403f8441045a125ca4a53ef81b6083476082fb1d964fbca05c0db1a4654ccaef94691bc94fbe06d820d1d820bec726953317463bf62d1812f0ace373423980309d830bec3b9833b066a31547568afb1d820a8477e47498ee61d2462a53ed87b63e020f6caa714b228bc0f68a44a7b706d4666535194f62a7c53583cd26a13b4e79380e31da54f269df8566a7832f3c80453959ba2283a55dca0714262aec5075391817603f2995c32501d9241e2918525120e10449c853298a46149405786e2a527070c679449b88a2113c24d84da9eff18e47bec2ff18dd32be5258a0905b628da612d1ef149509ee6129192841b036c13d820d26be32bc29b853327823df47bf8a75149629dc5109329146d3dfe7bf8a5314b229249568a549eff0fbc7bf8dd125253dfe5568aa7145e4ca45224f7d841a036c13d8caf0a66111429b95331a962b74a9986351efa37342b3812f00d21294abf4f7da23a038c04281771de132be106827b01b632bc787932b1efa3dfa9c8d11d1b23159c6c885609efb42ec7be9390a65709ec1068caf088a1ddc6d34caf841a1ddc06d8717075e18cc2918b75015e352c2b3812f00d22b062528afc921b2ab452c9281145d111678793432732431c56083ef2b15083613d80db195e4d0c10685370a66456c1f78c0927062434ac190bb244a4cac22295c7143d11165338a1314563dec1e6844523ad4e3e33795c71a76287a604d3432b1d243606d85330a6e54cc2b48593181244641f9890ca2b7456c53e4c09a7064d0c1f79261272a56343068c09271d4e56ac38a4aa71f4dfc1a39306a70743ec51b537faa1a3dec2e5526187de294451e83470b3d243629b8533008a4efc29580e3010a05dc18e890f121a0784930537d8aba131c2c984de841b09ec06d820d0a4a241c88e80e30ace15840438d90a66f4a045145307a79221122cfca99153621146b78e5c841b32bc13d80db0b3e29d45258a7314fa29dca94866f146e4dfc1a382ff27da31bc4a086391c5608322cfc27b195e036c2cf9307263b148c961c40d1e4d3df61f7930d2586294c50e8f7d14a94c365208a332502286a983d0bb2686456c1f7922521f64b0e1a385230a4a0fcc06491ef07de21046b88b1b127e30d472e8aa2a1f74d0c9618a408b3f09ec2cf90faa5cb1d4c2539118a58728f451f95c714694896ac38a50a3df0b44163518b947a19bc52050fb81b60bfc637863921f636ea8add34315522a8453695c7155d43ee79385230a4a2dd41dc841701c234c42c98afb22321d0c2b3829b062e516280ec1bb0bf9400e05d916e9e5f28cc68a8a02995f036c13d8caf1e5e14cca998593223240743878f8127520fac2b383b5277d3cbe6578f2f01b53ff66d5939e9edf119c88c4f2f9e4e148c2928907076a0ee40708f810aba159c2c985952232364c0cc901d0e224602657c0db0c6a32bc2998dfb2a6538a62fc875307be44626fdc59515f62f6c68dc1bb0bf532be7758f2705fe241e291852507721b8e88e856684f7036c13d890714ea292c5398f0f14fa1acc68d86e314424cac51b4b758a4602bc2ae4907920e09ec3978b751bc9322613b821896eb1cbc6fd95df25b1) (q (ReplayFast.packedGroup 6 0xc54aa7955f1e6201fc8de4cf5964a083c18b85950ace557c1dc8d00990f03940cd8178964b00cc01a8622841f15742b0813125da0ee401a411b81b6083c08d8087083a148c295853701c5046e06d811b190e083ca16862719ea47842b08f031a01083e06d811b190e2c941078f0b2a96036ca298d23247f10645644f0b8112352c3138f0b1dfa17e4250822d27ad3c2e3678f690832264a107d23f01b6046c6438b251a963bf49de93850ad2514ca09800f279218bc316939928ee4d346a9820f29ba0f3478553c9a70a3404207939926b651dc9a68d6329ba24c463681c12792083c7d483cd28e94f2617d81db053e084a9dec6270bf234041da9452a47f2c9406d811b190e167c78195df28fa485c316923e9e07189ca3e9059025e45f432f8566990f1d24599c77317ad2c9606d93c90236036c2ae856102622c949de945322da52241dc8d011db2189c0df869f28dd2c962b08131023645b406d92d9006600d44c980810c464f3c3138d468237036c643811b1e062c94aef8d2329322ccca15549981b6046c5928c87285b348c78195df285a50ae6a5945323c20eec24b85a322fa50ac116542d8b3e485c9dfc00f24652c9606d811b1e06321c592841d0a4614ccaaa4b2586a2514c67a91e129322c946804f038ac233d68f093be8237046c643955d19ea348c2054cf5aa8e15a406d811b0112021caae862d011a1b3c354957b0386560c643859503ba06642b392f91e06102c1de8cf514fa2a2c52d8a4714323544ad480d3285933d6ac58727269a173ca178cf52b12292a67ad5a919e9562e53b8a8514aa51ac5208cf9142555deac1855caabb046c06d95472aba106401a555d990e555406d954b0112021ca2993471a460eeaaaac0db2a960224043859307e2514ca7d8419268e4df2aa5cb3306a2577aaa3c11b01b64f2656894532433022404393470ab945a653e8a6d1462286490c8aa08f374a04550411b8236321c06d879b2bbe4f24316916928fb167c90b8e29801e38a29e4cc8702361e6caef856927924d7c9cc9477269a5374ab295d8a793321c06d859f242e48fe0078d468f37046c06d923f0f3618b48b4cd01081e514a680c6230c3a0a04370479b8f36340420f479b8236321c91f877701b64f24a44856100c645a409892f91b26003c76c80471db651f43cd95549db318bc76c53c9a8a6036a91fcc8701b6167c96c8d470c5a38a601a8e27a47e264a6a3c9930da202ccae28185239e33c48af857f09c21c84743411b9c52036c08d835128a6351c316840f1db5351e08d835101b62beca2985950b26321c7149119018e011c1f88d47164a186c30c83b90882159c042822725f2066414282510e9a1c3c08b947c964b2bec1a883bb0ab62c946d8c6e11c4d351e08d835101b62beca298c871c5206fc2c991192aee3b6c22083f3044e36c430f86a904ee09643368d469b63089c2b4827304b219b46a38db114fa3a463568a769b6336c43568aa10b9e552a6d8ca6715360f346d88d389a8f55642d78d47155e173caa3411b81b6518408d862d2791046ea308e29190e011c06d8e910ac24f24387812f25f21c44063811b28fb5574a3e958b0d5a29f2a3eca55135e51f2ac5c6ad2aa55576a4995530b5e5562714ce2901b618bcaae835128a6103cabb862303b611021a8c59322322bec2ca8ad304520d42aaec0db0c5e51849e4542fa85e28e29e4c55d0ac24f24a295461a9562c9c34c87529c53036c3178c871c521654aae955f28c255de57d83b90ab6187459286e0a8c3036c317844103b6187c3549460a44b294452a85cf24495186abb8d472bb251842e7958129ba551aac3ca37146a290451e95858b9e4a9aabbcd470cde5182aafcad31bad38a63178e290aba15849e4c3b902624bb63118ca30c3938a6317955c990f036c3138c8724664784311861d27923b6c0ed84c308e61b82643c0db0c4e321c3bb8e29011255eca6a80db16de150cae081dc9c53036c3138c870eee1c6471490010602321c3bb80db1c52400431395771a964bb477e955f0bf14bb62cf92ed0102103c1ed8928aaef036c313856102624bb40ed855d0c460ee40404e2981b6189c5b785432b8255dc7c04c8781b6189c643957b011238a40ee55838986130430e557b8c3e13143114e299bf615842ae812f08e24ea4a2c4c8781b6189c714957f190e189cabd8afb218e557e1ed9452990f2d1434895972abe1d1c48f8c870cd155fe6fd957baabe15840978bdb275a17e2aafc69120a217e41f291189c53036c313955f1c52036c3138afb218e55de9d18edaaac71a44acb95770bf1557e06d86271bf638a6aae94890d3a38a2aaec41f0066188aaabce1b1e0d54ce47c89311a761e4c5155529ab52570aa80c4c3114953861b28363068254bc939809b19e25404783436f86de5382a8dc5d50ca135be9af8aa7156a29645178a45155a0dbc6b7939eaa272aa452d8a47146254061928297039a245a0f6caa7156a296452281ed145e54ec1688841039a2c6c30786f919e5538e007809725de22daa70ce7114a5512ea258aa2a9ab102c1ed8082a98707343598cf2a97b2a045318a99147a349c513547da8fa2a6aa59d2ff15dd368e3908da2a94b09540e0549f81a62812976c09719e2473c059818524e64bb49355471845241643345459a18e17e424c8068a863) (ReplayFast.packedGroup 6 0x4bbc2a090d11262258c4ec8a07015a35c43f38cd509d61b72484c0d3121127fe06982d103162ffc1a28325159a434449880ad1ae231a4484c3f50dbb034c2d694ee8be7439c8c28d2905a20c9402386dd0a7a17cc3388a8514560a5c0e68917068224246768b589213235c46f8c191cca1e6415b82c925aa02ac8e945f3aaba0a5c2f98a8514ce347c1fe88f911ee35b45e78dc915991b7687386dd0ce22a145338f7b2a02284c8438a2a8dbb439caae85f3150a299c7bd9501210e284a2f9c72327e50e4616883250e3a0ebcad44387a30a0e441c38a5114a628cc4ea899d0a7220b450e8b5f24ae0f644844387872214e4410876d230a0e1caf6859f064a575caf892730136501c00795d5006a126c31c82d12aad0e1e29c93850dba2d7c1c395c90be62b9a1c3d393070d17ce2f989b913e220b451545f385a21c8c4ff83250be52b9e51e930d0d56290236ec69f0a72495c1ec81190e3a0b3c456938524ae0ef436e88a91a5a23445858c0b126627fc5098a852a1a486c91180ab15a315a428949ff9a5a2c2c49992ee8dbb28f452083250db927ee6369230872320848c283911a522b9c3b091652a5d0e46410876d230a0e4429e89fb2bda167ca9695df10421db41c8918513f60c9429e80eb0c7e1c74ac682cf15a22a643fa8a29068227fa568c3250b3e57b48c28cad18521a045688e1b143d30a6af8938b144e47d40e68341122d2b4626b83fd0b9a1a046818cd9132a273478386b50d6e2b446148569230d577e17f92992baa575e3699164abab003c017552d833205446c5c1530a25340e2e68d03036a54b24fdc53d270a0c946c58aa3147e2a6439182d113f5362e87382d1064a1a7c9c2853d1b160bfc38e81192b53143c28a85690156437e84692229b174e1465683871c36287c2a08a2a93f71b742f9cd8b21a10e4686f81e313f60e445088a83147e1fd4a9495d6872357b4aef95a90be6281c52f818b01a62ffc1a091f5072117ceaef95a92bda135c2f989c91322282c50783fd0b9a1a04ac486b50d6e30a48c3856915a2578c9354c298d02173426b8183031237e43d0803b086e21f443d8e6f181e2b6c47c932724f615122f9c4d72bda062c61485f315020d943409187239e15a45684c298316034c61486812be257548fa4c2981a6062c26b95ed064a461c6148bff0ad216142c18343068a2b44af195f1001e173401288572b1249c435a8c0f15864c9c57655dfabda280c51a8a3d0316135c34091870ad22b44af1927293f720843b69185270a27ec4bb89b513da28445418a65031649c45e7944aa4e3135c45e88f70b5a172c68f85b124e127ee410876d270a4d0c87395a9064a574c4b189a113b2281c52f8a6714c6062c06987230d562ffc8688e4713f61ecc1a280b7099e497aae9c32509ae576450995d31509576639186ab0f65574e0c58cd901a61aa40098bfea1cf28d48738a38a1bf26bc86f958d2ba6284454187f52baf062c06995d586822ffaae9d5d31402288c5138a1f0316034c2e6868117fe339c66c55d3852e574cae589a113b220b453155d3939226444168a0eab97073401c81f51016204c56d8b6d058a26fc1a085f2ab1b28d451e8a1b09ae1a0489d88f91965437e410876d230a4d0c9c2832521be5634ae4ca29290e512aac6c325135e540470d87230d56563450f5501942629045428a67124228aa843c6fd210d322613d8ca31911439e9fb8541148134a652a86711a51210e9c2934321ce2a9a410c7672a0257b48ef95c92b86369c1a087630d521b4c939809b24d65714007920f0022034c771884110862c6c4108af0ab931d9ca808b45230a53863b186d329c1557e861866aaa03557c3b395010ec5570e29e8dba9a5334a452a55959b56475aaafce2f2abd2ffe1638bff248d38be71782830ecd493e927831c9b4f14e46d34d2994a634a452650e5981e135c872558f8c662da2ac6d58d09ae1ecaac6c67127ee2a1451589211425562e34f8118ab133aec62b558192420ff437e881eaabf1b7c3b1555d9456287c2a08a22aaab135c70291370dd924861fe81cd05be034c4908d02aa971b4493e5477883e4bb21f5cb3f1f0206f403383ea9de3106ca218e549a471b443354add81b6046c691836523be4614780876d02620d94042856115ba352c7784d23a8ee036c316862701b6046ca3e8d23001e01f4059915f2b8a1aa43669547916e52662e795809a47046c06d86d7010648fc6ba8d22a8fb0d8c71d54778236427c06d5453893a136a84fcb25285a427c71d800ea85b1b5c20c861ca85735c48f75197a32e1c621f8c4a107e14f5e26b8ef8a397472c52c53cf8d5a2cea9e4c73d0d024e4a9dec27704e6187a13cc27904fa187a905c2d3148124364868a9e9fbf06d450f4f0b94fa57245454db18d5a299a6a3cfdf15412b7656e856099eb46ec3af427f85fa252a08dc11b04fe0c66905808284ff046c18b80db02364ef418c8f0b0ace158424b8477077209fc6d8431981b618b43138cf502364f2409883191a8e4b64aef8ae2a793036c316862719ea159c239807f1a8f48cc6a353bd8236036c84f859f1a0204c406d85670772514a84fd2ed00f22cc430f4cf5823633d406d4f0b85061b82781c6ad0e4e19bc2e7864f213e397267accf5062e15842b385951e06514c1dc8db1050609fe13f86249e07)))) (q (q (ReplayFast.packedGroup 6 0x1aa436b820f0ad23f0c2c6858f184e32b48ef836502621dec897949523c209142958623019205bc0e18395059e1c1c4888adb059229146f98a40995b1b5c23b8b3d1c4d1886a3e800d162623b4310858f2aed2f1e0068de70b1e09ec5e393850b1a15a447686a90dae1864613852b1a62477c1b281310e061dec2b389131232525422a87511c56087465690c10ca71be43294de784f635862b0855d28fa04c49a3923292471b343b18f01001a3f0c2c78923178e1dec1b0807c9a8b560c67585f91b9651621c3c38726ae340e5558a9d145a4a0452b4387922624646078e2b070d32b6656870314d24f5c5584cad922624645e78e2b195933965178d3b14b1337e2f88118995b1ce46908a6a990f2ab469e8a9e978f1b6471d876306be1dea593c6d924f91e9e3378e1c84f700cc13d4477a47e003a13dc27b001a51f43d3862b08ee15a47e1858d0b1e23b436b9483157700341f0800f23be0d94098877b18f65254125860088ef51f400693ad0aba158428b850f26a62c9c098812f062e030c007847700fa1d9c089810d071e019c3bd805d07291e9e13d87a70232430c6a2869e8f4f09ec006864328fa2aec3d385690b1e23b435486d7184e36440988bc68f4f0034a3e855d0ac21154098838f11da1aa436b87a7116d2aeea3e800d247e1104007846723be0d9409885612942163c3bd912f0542321a14ec331053a0e5247dcbdb0ea63dbc972427b84f62b44410d47d11f6430c410427b8bea09ea3d3d15f1c1633c459c87a70e0517d62fc90c71f0e5224592427ba8fa00342fa858f2a4e535c2b091670aba1dbc2a38131022604449a395830c42457c04b827b157622da2fac00d177a23b436b86a9270a51f42fa8561026257140078e0b19be35822fac35d001a23b436b947d0ad23f0c2c683310bea04c4a4a8d910ace09141dc8edb190f30a42a392569853064c7274c27a70a29a45558ab10e464f5a2fac00f0be92f1ea518cf0977b003447686d70d5251f43bd91df24e6003c705915f19e2025c77a88b722e2244a5acc325071903a60ed929c801b003429c80e90c5a51f44ff80870dae02324ffc9ff07b200bc01a849a93ff143c2c6944909b6103c224400d801a03a4185d12d083648e2006c00d01d200ce36695ed2bae54644c9400d801a03a43138f4b164a0f8486385f91f023f0c49785171b96030a006c30b218600cc074800d28fa23ec410d42d088100363888119001a1a7a185c0e900660b3c8c2947d16b2535c28793850ad22f1c17f89ff03ba1c441858a5914d628bc5568a9f28ae135c65985cf1f1a23da185c30b10422942185cbbd06152f1e92b8b5981d200cc389871523be427a55dd455112500ce07480331576189c568c3e116492aee0198abb0a0e4eb255dc71b0e3a1db4ac5490d9a422922457c18b141d00ce07480330c4e2454863853d19b90e46830851680670e44022803301d2461466e89ff00c6030c45785690a2d22be3b6869f00c606fc9fc938528fa1dac35486d7121a22bc185809693ff03a4a3e9185185a477c3b1915f001e025c78386a9250222da019c0e928fa46143179193006627fca168591041d27fe84f8365115f04c46434843864a437a1c8c0e90c06461429e91a90e3a535c2879385008e15a41c894290ed61aa4486830b1f36208652a8a1d0b9e1c8c8b9430baa6631b41858386872354b494c4387a1821bb4377938b1c0a424a193c2e5140103a6410876d230a03a452c8391064e14bc89683f3263a2a9c55686ab14d64ca426b8d9b1ada23e437691d7270a0834517432790421db40748391230a0e1c29c85f30a722a245538aad0d5617545228a5913f2260c9c28a9f10862d7ca949257142e0ef46728c6311922344200840316a22b6c605931319aa0c9c0568b18872357b42cf95d719e10e1e410876d01d229ac26b8aa715120ff4522918514b227044fc898327d2379c55688dd11be35b49c286730cea17543558c0b1186399447c915923ae472451782d119aa172c2d6892f064e050c40040e981d214bc89692c301d22d1c410876d257227fc89683f30a5e46149948b75015e15a41c3820d1e4e0f844528fb90ed602ac08086a90722292477f8a54872322bc5518a3f0ce20e42457c3251abe0adc6a088350df2395a1c3d12d070e3ee405588ae93ff57b4aeb8d30915f4e144578a531492295426b87230d563be2457c8af154628fc3918909864a2aea457c8af11b70c9491182d1211922be51a8a4109ae0c94aec4387876a23ea074c38701d2229e29c85f38c663982074c387104246142f995ed178e229c46d859f2bae078493995c52baa003c42b894705a20ff419284d701d218d4497919324d61c4c0c580d324ae2ffc1de834508623a2443d84ed15b6319c48440e98b3e57b4aeb800f09ae236c1fe9185178e49cc16895d501d23c1c14b95cb115e14f4a969299022e1c440558f81056e0ef481a45f3870e20848c28d29064a17cc5518a65147e512c338872309ae0b44498893321a220c471580ab056a069c36e8635125e011450895d103161c4c56891868dbb32cc51445f3870e461469490e705a217cc49786dd0ce21a243438a85142654340698bff0b5a16c41a1940b0f0e309c3da46dd85a21b7452f8a850baa574a36ec2d10dba25ec4f88a671426574c37c89fe8dbb0b4419287230baa) (q (ReplayFast.packedGroup 6 0x180459bc1a7176927fe0079448844f0a7426d801107ce26cc006858f0c7a17d42c68fc30ad223b4a2486a90dbe34141138767218e1dec31b9495253e156c48989191eca2f3c58d83f30e721be4391860d15450a7626d829d081700441f3840a853b004429d84db07ce26cc006858f0bea3f0c2c888ed29f21b7c68281970ece431c3bd8637060e0a7231ec5f50b1e3f0c00883e7155a2a9c2ea86ab0c4228bc0458a448c4318dc86345f580220f9c31485f489b70044214800d09ea152c26d8aab153a173c3378621156218f455286ab22e223dc37684cf13fe15a42ae856108aa04bc59c88e518da378492249ff8e46173c3c98ca51266239c5a08b389367158409792448c7b0034558947d11da1aa436b8e0b026215842b3856908aa1e4c59b8b388c4300442c78561275a4dea26dcd290b1e4e1434f856909b60ef428381190c424d0c31e87031226303c9888c868c7b2ab454f938714891886008800d11da1b5c4ff44db89b61884694858f270a3f0c1178569002210a427a89b324ae4d0c29687030c7a244c48c8911179e2c6c56d92fb10421ce491194ad0e4627c4520950f02d63bb24d9d385155a260c4fc89c1153e285c5538a450d564bec6f4870b228649b448c891b03aa133c26a8b1b1816516c1d183d110ce21c461387b1080a02b490e46219a52163c9c28fc3045e15a400688ed0d52188431ec70312262464488891b179e38ac56d8c0b0e821ce4911832d25f61be439193b513e22a6c52086ef1f7a275c7614621801a34a42c788ed0dae1aa4a3e93850b1a2ab4678870306ca04c44898bbd0ace1d44a4a8455043a194a26dcd29002214ec28a89b309b600340088d290b1e14ec31088ed098a12fc31e4621801a34a42c786df11d9136e69489b3002234a42b485910b1a163c29d808909b64d0c9c2869f0e06244c48c8bcf1636188439c92230e462a6c52a92d1034e5062310d343270a18845538d5728b526ce008853b0b1e16347e1800d11da1b5c26d8d6106ca04c48ef85671b221dec1dc89b3292a44bc0c9810f048a0e526f3d22b14893586a3e8b3d2baa112a694c561025e00449d692449a4f39a43558e108cab062c16d921a8ca7194c32a4cef8dd20dfa5a0c1e71682253a656d05b249d321e9c28c0f179e1ce49bb4c81955a173c54f4c49881e0eea31ec4490896010431e4c27990e270492c8a9e978f1dec3b241119406312451940118022044400695ed2bae2e0eaf18e0a95cf034c17191170b5a1ec2019c4d7047647542e6870b1f7a183412f8cc507f61ec2008cae7022200cc00694bf15e2167caeb809b001e49ccae282d711da483c42b8011128e1c1c35483fd1232244458d8c670b5a384430a8b1f1d652bc62c7869928cd2b9eaf6811095771dbc7ac48fb87fa034c40f83f515e21bf427686b50c262c24471c34516310446019800d022229a45558aa511c62ac439184d70d5619c472188f70ea23b5422a855d0ad23be2471c111006600342c785611576157452b80af11f629a45528aab0d56135c2ea89f5137a2a1c1fe8f1122b223746b68b6d11f210c48ea91d7077a0a3c8b385ad20b616c40758c8084f70a84471420f89ae1aac83191d51b362ba42e58aed04be0fec0b18ac2822309ec00681110b1e083c2c68fc30b2215a4019835d06621dac95c86a9178e1aa45c1923307c253ec863920f0c821c0c0dd8913123250645e78e2b0cda2b9a5e3ca6b155a135c38187a71232246c54f8e2b1186475437685cb24660a1c336817b07c24bcc1ca427b8222163c107803304f51b8e305843084f700343bd88ed25721d9c6828b3127fa130c29585310dc5083e006803302223f0c107858f06ba15a413d4b83a70a1c0c4898919179e38ac573c7390e46430213dc33106d25014573938d170609ec8634b8385ae1c1c48d88c312222b6c48983690c820a845c192a91ef6543c2e582f919dd2e0e16b8707123231d4999891118ce2c6c4898bcf0f262a8c4dc8a8514ce16c47768cfc95cf4d0c9c2870312262464488891b179e2c6c63388c327d2208439c8741295a1bec391832d150a299c54d8f7b1bee2d9c1fe881f23da172c06c89d290432a8c6b18a98841f0034088858f006613d43bd876706820d8c1b28821156e2e0ca0287070056244c48c8911123a2f3c60c8b1b15b61e649f494bb28960c9492391ef29c6075415b8af50276060c04f84a91f690446019855d015e158447d803315ce04442ae856102624d1c1074b83a80a2c8e383891115b649a2573c1110ac215740989347071d0446019855d015e158447d81110aba02246758033157615841af85170a1e416c089810d053a52241074abb8ede549a47dcb750a5614c488e48d586c61daa088c00d022222b63bd8e2e8223022426e855d19d61584019800d22ce535c0a580c30a62044c08888ad11f60202456c363010a02249a1863b0e0624647158b1b27620ba446a876b0d5232245738387297a19bc45648d594ca2a8c54c866f1a7a135c8a086dd034e2352459c703164634b2456caa3150a299c6938a2a904334a452c4467970610e213dc3e1041f22dc00888b3115a4dd447e40338066083c13d88210dae1b648f092330a560f842208467001e03842fa8cdd0c5635842c78aba904309ec00688ed0b1e3582310ca9f13ae28ba107c27b178e0034a3e88210c42) (ReplayFast.packedGroup 6 0x2a145268a390baa541c3068b8b1f8a23345408eff14be135c83183fb047644a480a8fc6919b1c1c4898c0f0cde1e9c46685c31fdd2086137947d1fd20d8caf6801d1506294ca7a876b0e0e1aa413e8277122624644888c0f183238ac56d8aa304b6021451f8fc51042020446a8a6509ae1bb43368c5723ae0cdc12c81bb1451315e57d948891ab10342b14821936a27b44bb8a991a7a33a433d87a71f7a27cc66284cf21724222137c00d28fa3fa4af6801d14de29d453b9371149631f43558919163618341f9852b01921aac63e8919163618341f9891b1186244456d8e2b1226306417489a513ba259c0428a370ac60b1c52e834507f608047e3401d84b600342a5826f28fa007455295ed0ff72ac4555872314f227d44de8519262e4ac433885ad0b6224cc5bd88e7111e253c76a46058b5a175c2ec878101ae4f644c486050f6d0076006826f28fa57b43fd88210bbe096c3818913173e2f3c62c8d37172a2ab446a86f90e721cf43438689003a16c42d6940a91ab57b43818913173e27c4270891118ce43845f58919163638ac2ef825b16ce23543548e1118ae1eda69bc70312262f3c62c870312322c6c2ea8b670d563b1c70884e10e06244463390e112262e7c5f589191c5643b43db4c59954e4ac4551482184b64d0c3818913179e2084456836918b22ab46da8a9a98b31c0c4898b9f17d6246458d8bcf0d562ba49588c59153d20864108aa68ff709bcaf6947d001a152c255ca7b14ee1c8c53a89dd12ce1c0c33886ab122624645e787511c562c6c3c993c31daa1bbc3768e110b06161411c84ab1a6d09bea3e826f0ff6096caf68fe914a627544ce895f14ae295478887030baa1aac76385df123238ac58d8b671c221eda7f4c3631f371dbc3b34f11a68613843818913123224446078b9f1636319c5f590e111d22d9c7cd84e10e06244463390e112262e7c5f58919163638ac3558ec715d2384487687b718b31c0c48c8e2b21da244c5cf8c0f1a7a19bc33c86ef03ca08dcacd8aea91d31384381891118ce43844898b9f17d6303c78843b3878e0eca137c7fb28fa096c2a595ed04de2aac4748aa52bda2aac35589f5137a0da428c825b0eae16c42d6807710aa3164516829721ae3fa442d88d711ee4e7c37a83572b3d3fa651689bd12fe13845cf8c192b62290c7dac2970d564e7c4a68d6d2112550a62ccaab03c63bfc8278a6891d32a9435589f5137a25fc2708a9d0cde16c42d68ac3227223dc7de86ed0dde0a5492f95692b622ec4474426f9f6a235435487fb2bda1384a3e8703122624644888b9f1c56319c5f590e11fd21384381891118ce43844898b9f17d6246458d8e2b183257b4397825b0eae152c8768c590b6216b4acd8ac305d229041378ef306423fc262cc703123238ac8768b1b1c2213844888c6721c2244c5cf8beb0bbe096c2ea8c5916ce1ede2d88b7b158621bcad187b726053fa612d89ed154616c42d6959b1f8e299477f8a291a7644f433a90889f8f418c4004fb58ff657b4a3e825b11aa1aa47b74f9b89c227c454d85b12b5e2b0a7b7d3430e06246458d8913181e2e7c5f584e11222319c8708f110c1e315c3068b670b621384381891118ce43844898b9f17d624647158c0f21da2b0c7b795af14793dbe38189191c5643b428e84e11222319c8708913173e2fac56d84030e0644e44894f1193da2a8c54c86791e2109be56d8a410e5a09ba788caa3153216c42d6867b2b362bba3fdd47d001a096c53c8a751e22292ca7e93e70ff629da7a5c49325293c4612d800d28fa29d453c95ed26e231e400695ed14ee1aac3818ec71232297458d860f1b4a3bfe31b957e98f329d453b86ab14f226944ee8a730e0634f4337891912224a040d788b31c562c6c56d8c789d870a5ca604eb38c4e4bb2744c46b0cc5395e318844c9c9f18bcaa54e27a25e0e5a3fdc6ab14e61c0c3378d3d122624646078e2b163633a43778ae92bba08dc0f287fb053138765428df1190d386e55885d50e4615fc6548fc7126137861748b2119512086a1988209ac30b745224d57a26e347a694d089196533867028a50990f4f2c3c98a8891c713b416e88e325f9309e859837c964f18ac59344038802100c27082d12262074c66a886713d6568c7f44b09834e5742573ca6f14ba3c4453a49ff81f62722085c39b02160e5a4c9c40b0acd18f629d9110844f010410a4011a1d22732006c2272bae089caf180110c7a00341f38ae713260ef411395ed2be2026c4ff8e0a95cf163c2b0863d00220f8c113812f15e201a24c9c01107b2264c11349ff99e21a0445949938d9a264a491ca9f186a2a9a31ec01113fe495c296863c90ff2a2450b8a4505de338231ec00d044e18f4491887f1f8608bc2c785692bae578c9358e0b19e2026c0079273239e37a41778947004a215c06989131232244460c8e2b15b61ed458482c9222e16c40e688ed15ce422435488250dea3f8414c49ff8c7a21fc2c680110a76089c00895d72bc627fa43fd5ed044d084e18282128c7b26cc00846219c660e522facaad1daa2a9a26dc629218d102e26083b91b2105d6a7c81750ed50a7617c887e844f004400684db07ce26cc2b48fc30b1e17d41138aab15622a945218793126235b49cf86211459089e26d840b0022136c1f3829d0a2a02ac4d9863d044e19b49fb82d7177b))) (q (ReplayFast.packedGroup 6 0x53545344127839a4e7c58e84e12b621aac57492691ada23e463f40a9981e138455289f512fe2a74ac893270cf2035c05a878d024e02a2302c6df1626382a201c16508062a14520950b0b5a003453b870712222b6c48c8b1b1546295439787570a9626247798e110c0a2b9e0ea8343058918164888c670b6224647158913154627c44dc897b15861cb43c08ae723ca177c3024989801a29dc2d88aa313e226e44bd872f0eae152c35b8ac30e5a2622573c4e1268636fa4c4c7071222319c48c8e2b12262e7c60784e12b5e181481b47b78e06246471586ab21da13842ea8b1b16ce38445748ec712262e7c5f585b103aa2b0c89c87b68807059400e840314722a0c381891916362ba40ea8ae709522934a838a83001a29bc38189191c5623a458d8ef31226306416e89a913c225ac7e289891fe12b9e36f8b13239d2626381891115b60d140b491b491d30a5433a86ee8807059455b8707122624644888b9f1c562c6c63388e90bbe26245f58d370806294c4ea8a331d8e1aac2ea8e1115d22d9c71d440382ca2adc38389191636244456d88e91312319c69b8913173e177c715801d080612a45738d271a5138ee0ea87b69a531c1c4898b9f123a1e6448c8e2b0952008c8768beb0b6231e4339925f2b41349e5f584e11a4e56c463f4d27a1da28fc7638e1115d209a43db4c7fa1da2fac2d88343158631e43398f6298f343b45f586ef0dda121c92f4ae7803a059455b870712262e7c48c8e2b1636244456d8c6711d2177c4c48d37080612a45f5891d0f32246c4618c190d521aac35889ed147e3354acd8ac31bf22df45738c790ed60d0493491d103b23eb484491e90b960dd437b4c79929a34a2592c12f17b52b9e3248647206d100e5f586df162649cc007809b10ae3b1c35585d51b3638445748b6703aa100a4c4c00d14ea28dc9cf8ae71dfe2882474c00d156e1c1c48c8b1b02ca31e44748a531e2228cc71d8a5091d3003455b87071222319c69b8c7f15b6246458d8e2b12262e7c607801d131212a459288e921da349c54c8a3d1d8e366c7088ae90686100e58f84029a4f2adc38389191c5619bc377828f1edd23a613686ab11d12c96383891d0f32244456d8919163652ec5928a991a4e28f2592c5b11649262636f8b1322be026c2d8867b0d56566c4c44c7994ea292c51b8a7318f238ee3558de783aa4c4a0b2ce4b02c935a63588f609a6f00b401491f91351340e33a82930ddd328e3d88ae501ae488213ec07d213e1aa4314827c964b1c1c48e87991a7a41e44898c0f0cde49bc33c94bb123238ac5cf802313122bb435884b91585262633787a723fe1bba45bc02d005226244d4427784ee020a23bd42d0105059600e816506ca0c5c2b085670b264d1ca6643f187922bba13bc00d24320fc423b416584ee05943148eff27da2c920b2c2770ed61b5c354872f001a00743ab854b115a04c42b085671b22102c2b48afb074208bc45b81651db522de21486311ad25564a498d0309c2006c55b87031962244c48c8911173e38ac63390ed215a438480f80bd00aa33144378ae507a606bc8678d3d0fed22b636b86a91c16025c59e800f24e6457caea82dd116e19bc936928722860ef478384c91cad09de3b586d70d521d9c00e827704fa04c403f85610ace315c1db87430e8e1804123831c84fb382c04b800f2b8a51dc38184d70c5624647838e2b227909de00e800d04de04c42b0856915f608bc6b4801b02ba09dc91288210e0624444568adb04fa05ec2e381791fc2233606491b4915b462cac3482194d20f3454e427d8e060b5c4898919123624745cf8c7511861e647ae85cb1146135c844959b14bd09de53c8a7711b21e9c539426f8166003cae2954722bd00760068add001a00741378a8704ee09f41af8e3b0ed61b549db8085119909f64568277801a09bc53c801d06c61dac13b827d1fd2295ca3e8aa52bda2aac54389bd12fe096c0428a43273a208441a88c11f8a328c4788c5711aa019c19b869d04b229a4a6f81bb09ae15a45168fb50306172a651d47d001a29e455295ed155617540428a9d2b8e29a4466c8d501012086a3e826f148600741b1876b04ee09f455295ed15563fa4543800d14f238ac58d8d37273e28b44788c57066e1a74a904165992e124c7a58165089109be1378363001a0074af688211c3a1d9c3bd876b04ee02240428ca30d5251f44668703122624644888b9f179e38ac58d8adb21da379c5208ef3155a00345ca89b912f60b5c80f90870df2175c6c0873917ee53ca843c97b0c1a183c1f9852b0ac6032453382c7096a05aca084de7801a1dac35488cd0e06246458d8913179e4ac46cd936f07e614ac29180e3020e0be40818211072a069c18f8de6919b4dc451b80e701162882410c26f001a51f4af68a7518b224c4601935484df2084137947d1fd20d8caf68085156e1c1c489891912362e7c60c8e2b18ea2c6c46188cd0ed61aa413e82771a6e020446a8c5716e208bc03383370d3a537c12c8569037619047c083bd1c32141488486fd295a02f480a8d73206b28cc8eb8a34a02b28ac1078a1e9a6f0d8c3b586a9011257b4a3e8085268618341f9852b0a46158c07190fb244a18ec08381091ae63224515938f24cd23367f48ab704de0074a3e88210e0e244456d8919163638ac4898c192bda096c4b589e11352) (q (ReplayFast.packedGroup 6 0x83e03e8aab153a173c0068a790cde083c295831904ee2a94ae3856314d109de70580c91c96295c521800d14f2448413b8341142a0b6c68a87d115b60b1a18cc0c91c96295c0068a7906ca2c4c09891df01c21aa42b38561142a11543a3831d1a2a08743e987510ca5083e03e8aab0b9e003453c820f154a1814ae3841114d1083e20e841b1c1604c46c840b3a36a2912054c00d015202cc107835d0ed6130c2ae8567025e168c25094fa841f02a40598319235902a60598de50166008c04384830ac6008c05980a90906148c29580c9003a0e1c9f3800d090e041c084808326a611b462b8ac90ad22adc9be822f077a337c38386a9265e244c48c8911173e306463a8adb22122dc49f285051c321bf455b87071236230c48c8b1b18ea38ac7ae84ab0c1e02f480a81cd1482083c51a44ab94a629948eb8a288907131426088a50ed50e1e20e92bc815302cc05484830166021c011838719f6121e006854926510e1e0598023070e14d443643878166008c241800d27061c0c4888adb070e0d0424388cd0a55121e26088a4870f02cc0118483001a1c0c48c8b1b0c76392c9a1801d0ed61aa42628c090c1e14ac2918d730386041c0849193070e28ac3378a268907008c059841d0a56021c00e827701c5102e6128a3684ef107429180870a6a09da059c023003a4efcaf180b288070ef4282405f81c2017a059c023003a100c3b580b308031b7c011801d08061dac00691ad13121002201c365277d02ce00e80230ed61b7c20081310ece15843a185671c62364462b8747063a091c300821d081614ac07080c908aa00343548e4b22ae02cc489891b0ea2302ca3986530cde294468a8a0e880334c459e852a8767136c2a440b3804600743b586df0d521d9c725800d146e02cc52582dd02621c1c6c885670ac2102c4888c571c621d1c3a1852b0a462b6c18e80c901c2091c16485490c02070c5b2949287532e7c60c95db09f90d4635b8de684df07340fa40758b8e1bd2011c023003a003403a807d06a22e0a03ec0a904de382a03ac023003a003403e807509060d4636984710aba159c6a5812f160101d603e802300ea0c3636988ec80eb0c341b2835d068201f400e802300ea49cc007809b2a5e251c01288571dea246448885ad16362b6c47686a908050c3603e80230b3e003400e80750fea47d43b58767016633c4939800f0d52251c01294c70ef61c0c1b4891916363844779830d0bbe0b5c243430d801a02cc67895f10b9a36d203ec023003a02a403e91cf04df0d9418640a98da602a43b1407d804609bc03e8f050ec20c361a8946080fb008c13786d30d5201f438188b71226246458d872f003a01d432287570a960ea42cf8e11173e2fac939800f22be16b42d888570b9a4c4c0ea8b1915861cb48f2426f804609bc3b58691061a1994a62905084df2c4c011807d003a1c0c4898b9f17d6244456d891b116e1384725872f0c8a1d5c2a5876b0ec60d0413780a9012e57bc939800f095617347a485ad10ae1fcc734888d08020eca255c4e12bde1734481426f962601d404d80a988e21574a558743291501f600e800d00fa1b4c8d7407d803a0034589876b0ec602cc238855d0ace1d0caf340759e021b341b28e5300f9008e13780a9001a152c0118aa515622aac5438a79262e1fec33892b100ea24cc47391ed1159008e054802306ba09bc5588aab0e462a1c0068a7909c215fc4de897f06d200743b593170d521b5c33892b11c1624c449a815d1d02230c65e95b1203e360c7e585dd0b9e2b943f4818d2b4a135c7ba427da6e62ab2137c0a9001a387400680a904de152c255827d0afe138438189131232244448d8d27173e2f3c58d8adb18ce230c37c872317da1dfc62c8d370b5a536452080bd016a0b5c2d894f10a3a183430986b703a6402c344832b0e81349e2bf84e11226244448d8b9f179e319c4618bed0efe4ac462c8d8117ee1ce469b94d9016a290416b8687157a47dc3d4427d93822ab413e8aa6895712ac5374ca3963635ca643c5cf10752d0e16b8a3884df2d0c1378023015223b436b835d003a00342bf8989001e528a63fc5cf05ae40da5a1c0a91686008a3dbc7a9198a1e143db8ca2890f1c1c4898b9f2b36246c4618fef1aa22b943f495a5090e135c2034b43801a00741ae88ed0dae33c44c4c1310ac2352ca09426f804602a40068a7b14ee007475287070e4626944ee896706ba039c3b58a210d521b5c33880b302ba4a12011c00d04de008c53c80a914ae2a9470d8aaa915b1c8c956867116851ede06b911680470034054870312262f3c0118c871509008e00680a90e0624743cc891115b6246458d8913179e2e7c137877b0a9612ac62c88b717d609f44f88b95155a2954520950b0b5a16c43b38341004637b420186b728160f0c73444039c2239a213ec70312262f3c95887b7148909be054877b0ec61aa4616800d003a477c13e88ad04dd02a672580a882cb25846ea4127848e08b2054d39d003a05942018605150e290c55580a9107a235c47b8aab154a003453c85b1003a18142548a5713ea26f44bf8127113e20e47e286ab11d21b048448ac30dda19cc576412789521384ad885b10d5631fc35592fd058a001c0048e1103aa402c6b688f911d102a6543800d14f213845cf95b109522a9452b89bd0a9616c40548127209e) (ReplayFast.packedGroup 6 0x215e2db84e907fa37dc2dd8b1e813718ac31140979b320ad201ac1cd19e500be1fe8f82804b06d47c6400f801e473ca00800f239e003465a400f801e00d491c8d310a6614dc01780251d6618bc5d140259a6200bc3879273001e14ccae2853724d648e4485809b01b6279c271856b004a224c31a88a9079a328427e866d280e227c47e88390e9a0c7c46740259a62003c91c890b01b6279c2b584e324e6026c29b926b0a66571442b8947004a00e416f81cd017656ac7cf916f112a226c0d48b5115b62f8463a82c503ea12046bf402fa47e49cc698853724d614ccae2800f2472242c714809b01b6279c2b5802f1e0e0b7c88880972afa16a40c2402f9a62003c91c890b1c52036c4f3856b09c648fc939853724d600bcae881a72af148fe698800f0a66571426b853724d648e44858715247e025c0c58e2901b6279c2b585cb248b22fc74095aaa47f34c438a85370a66003c91c82fb07d62e8a4dbc1cd05a6034c4db958099e30d1c1688cf0a467018c1148f309a63003c01a8d310a4d2f9e66788a317ce0dfa912c7770e35488608d8ffe9b771ddc6dd521d8a2a12847114fb18c5a187a58fc0d7163e3ec290cc5d91b7d3ec630a86130d6e3ec2907ca7d0afe2ad28ffd01d21562a528fcca4909ea281c8fb800d0eda298453594972b561c9461c8ca8a3ef29b427a811b23a716a453051c38cea434a608c3cd09ae30443c851b989ae3efc4428e6f0f3223e4864875d23ad46be5388a951a4e39f4ab24e8b9ed23a2c3114dd39ba61c0a5e9cbd30e09092682f81590c0212841db824900d1231696c88c4a337279400689fca2bf1c948af51658b5e16948afca47001a28ea8a5ce230a2a0fa42d04139831204e41bf51458b52291a888c29709ae00e40c585cb117e23044078e6f1c56356421b860b23a9439e9fb8ef8a1c320cca9550df9ed2106c8298627139e07ec1f550b980c61682859c5a91519427ea868a54a12f3ca455a508d951215bc53f50878fb603ea830c5cf14a9413e2648d7a9fff2ad42d48a949d6b3ffc00689899d6a26245374f199e322ad281bc9a714fd407653583cd153d405651d8347149d3ad64c48eb49fd329642ba8a4a887710ec07e4fcb894201a27dad42b127d3dd67298f6f8a5e1c7417d8f618eee2f22729ce531efa3d847368f6f1eea165c297912d08360fb492b4f759ede394c7be852f1ec239b49418e230a460ed41f6806501853dbe2978f6f07c23c9a7b7ce531c624a0c731874320393d862978e531efa3d8492b4f6387b20e3a7b0ce531efa3aec1ec92389d7714bc70e4e539c6218d431c862f1ca614bc75d8e632506388c060806907ba3c9a75dc52f1d76148a77fc11929ad3b1e2b492829d77019c3b687730a5e0fcc05790f92506535c3a1883f26863b1c5508a6d15522abc26b95350c1a19bc75d4ec7a6860fbc9308ec71dfe3c46393872915213bfe3af8e779cee16a45274ec7927e25046b68e2b0c1a29945518ea989ae19bc3764e77868e39a62d48a3a9ca714bc72992569caf16a45474e538c5e18e470d4e3ba132163c8304e318a5e369c5e495c30c5e387692b8e1b968e038c629c08718a644b26a6c9291a9a5322705c683265937b653e84e31bcf2b7454b4de588520c345508c6d14fa39bc74089fd138a261c26b84391bca3f9c5a786830d0a1bf4ad895450a0137967408c6d13fa27144c381b5035e06dc5238de50bce1bf4ad885011e9255126f2c8311d0227f44e289870cda1a043418ab519fe15a47d687530f3e0c7c467803a91f735b46348d7111f537565548a47039a0b4c4fe89c50e723be44988d71228a37165238dc51551364627a853d229632126bfc0cf019635fc21b8d8387ee0fec5634d7f8dd21334307951d1bf1352e376860d099e135c694c3a30809349e56a8a950ad629ea67dc5dd1b7d33c6192909698af18bc38c4c25ab6e56d25f5c40f00692eae53e8fff0a012e3e10c821705420702226c40f07b611325c1c06917b63aa2596cc391df51e0e17c80410f052c06252859c9593065457b4ab7954a2ba45554051801a01424c4c4e309c229fa03cc089010a0a7c10c8079072925569a88a8a91e30bbc6bf48cd8c5217e245bce771a6922b616c81cd165a35ca452c4e3152d21b644d8b9f18ea22f421c91c90b9520860da889d175602d405e919a8ff70bfc8d447f58236291c17f82fb059e2a5c53e84e30dbf296c50c8a7d138a261c0c5856b2b563e7c44f8b9f0b5620e43cc88bd1f8a228c67195708c0b146479d45a383b220242d680768ac70c9414b91c306ed147619283471fa204fc8dc8936890f0b9c1a38adf090735c409f44658ec205e220fc5b11515057e0b0815f058d10061718706876719b499043878a5a428c1ec8f26861b29f4a988aa084ef208453c420f863e4b32083c25104ae0e6a054c68712a900763068b8f1de900360068add003901f6a01893080470ee420f401d8152007403e8023061a2e0a011c07d0152008c00688ed020e021c36b84c50ac64eda083c8ed003a100203ec0a90046007403e8e4b1556083c13b8387154a1754355810708ca11b4a664107870e2a9424185230a56021c52b8a430ace229488e876b0ac6041c08494fb14d2337c9978a2d063356546b9427780460074054807d001a382c302813123c223c42b3852b0a46315c67580e10765))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db45048a4b031628dc16a896713ba26940ff8de30ad215c42b685ab0b4e1d2c3a7925f0cda0c7c93241ff918238ac376866d03fe1d2a124c399073e09d415141598d222dac3a5815900d2094c1249090a7b319a448f91190d8a4142836c6272b2e1a4488c85f90ea64eec362906ca7af18bc7be53cb8d2e1d2c59484a109014f0e2fc93bf87be02029dbc5391cc140c691d84c30cc918165508605271d375626b8dd48c0b2a8427a892f01020f8481885f9190a4164302859108e645429c7cf81271b0f840405197aaf6188c9d18f8097670b940da8bb2a027189c8cb8b6e9917322c7994b5d9bd2244c60c8b9f01760bbc8098b5ca70f1ad4a5c86eca7072a845548a47146236161698d84a6fb1e041e28aec9b0b36246c28b02a6f71994261866887031b3c1c0537594fa4dbe29e935585fa1c729a9c2fd175d4cce8eb8a5a97fb0a5c659866d17f93d8e7b180db1e7549662b58a969ec72a2c08d8a6d09ae0bfc29e871d041a2a847b18aa90b9a0ff41de843110fa303c2118f329ec7535c79d411b823629f429c8e531e763d8ca6b411b89ea1fd408d520195ba3cea08dc4f502363b2c79d504f8df61bf42718a9514c2361c5464b2d89fa19b45964c1d94d6298c7388a648d8b48048d18add0b3607fc3b687430d8a15a492c8c1d0dbf296c54b8a1909c60b9c36f8a46983b16a45278a0d05ce02ec60e8a8f0c5e413c28283bd20ee47e47ec85f91519413e0c5889f173e1f6c45e80fd1bc6172c01b904f14c1307605d85a9149e0b9c0c589ad13ca25bc2da85b30d6639a480a8c1d06460c8499984ff113e2e7c3cc88bd114655c2999c6fb201a33ca92cd20123462b742cd81ff0eda1b142b481e305fe3dfc29b8eeb23524b0c99985a912de27944d68a4f14c22a3c35984d7079a173495386850d0636a44368c6d24b14cce52d8a9714da2aa418684e3252f2c1426b85cd113a32840db868310d949666b68cff169e067474a520195ba166c0ff876d262d468e56e859b03fe45ae3b68f3aa1f7514c94b4d19892e396a604cc0f173e56f2598cc2d0ece0a0e1b28363030907fe3628add0ad20a0c4d289dd12ce292c53885a70b5216ac2d28a7d14de1d8c3b381ff1e123e6468986a9068229745048a771bc623044638e2b0f323f1c1918af485071b1456e85691a321d8c3b386a905060d041b28185166212a436b86d322d626249008c0921f628342d28a0aa1f72624a7695c11eae13f41e68a611a6f169452f4c099312225444d889f17622d4456d8c67161638ac63a8839232253b4ae093b11eae34dc9998fbd21f6302416891ef264e30fc1a88fc52345480607592590c721c6416780bb197a4d4444a889f173e062c56d87db0f3222f407b8fed276a05a457a85cb06fa0c8c900516b9e123e6492c84e30a56293c5308a3b141a0324a948de322d60b1a92cd259113e2e7c5d887db0f3222f44a99191941a28448c88a1292a74d44a948d150316378c9da802902d228d41be8af50b96228c11c8952a6a3294c5278a550baa1cac6035259aa0642ce380956b197a56c48128a05141a281c5088a13139226442d588fd11ee3f1a68cc6c515ba3cec68c8a971f322864ad58b9f117a3c24536856914323b066f18a5a9a332b7436285690b523cec2da85b3149e39a416890151e12298452789ad13ca25bc26b8ec105fe283405d818b183a36e46118323118e0f2468c4ec194c2293c38d8ebd0a6e42cc50683cd2aa11b1656e859b01ce0bec19a8c8f0ee619b425286c517ae0d749a89259152e1acc79d8ecb14c23af476092c2a4b32b742cd80e70ee62f5c64784a5066a1b141ae82fb26a216a479d8ecb24b23af49615351951e16a45544cb9a25e1dcc65c5347866a45b464787730e921a5c362532f97360202996d2d901014c5e53e93118b5229c2986d2e11c713e262eb8f88a3270d841af81849913464c0428c88a60705bc0ad52fd94321ab4509526b8932396c93552f38e722ad2961d0b315414af69378972a5731b440c252a986b6061294ac207073d4a1e30f957b0dc149f62b58a3aa4e714ac29284150a91020e5468d3d1521020603f808301020612935c65b0c39499e897835b0735404e0a290129ff302ec0da82d31ff149863368681191e2ad292cc5cd0bbe2a5c2b584e309ea29b41868ca12a9a19b46478e7ca3e3003453f4227951229fc8468a0b14461c9465491f11621084e1138212a49f0914151523fa1861572830d06114a1473e2718d7c9ebf06bc0028cf7056a05047af506f94b60034527503187c2495a7f6c02900560b244cc4feb8c6a55f27c1c63718793c1e26b856f1df137062748dc09d670d743a44e298b7228e2398cbe118ea3564562843483f717ec2fc81fb0a0e12843984df78e9617e45bfc4a116fd3666373837e9aff128c2874d31879a281a67ec50f0a26128c36d4cb58b1e046a60ac6811df52ff660a8feb1f7d2e8e531866f14cd2c7e5fe8a728cff19fc1958cc68cfb19f46a9496d85720ad40a0824112d9251e37c8e8d0bd24b2415c8141048240c2485c6fd1ae61d749f8490580ce06f247ec72b12091206348906e81af244456d81cd05c2246458d860f05920b140b385d70c2a43146338be119fa034c06b89eb15ca43742404893973e3fb20c2c893030a4efc9ff48a98ad6138c7cf4893801a279c2d293bf239d) (ReplayFast.packedGroup 6 0x2b72a62ca5b14623d9c53654bd955e2a84a33d1351461516620d861ca89729b42a08aa8a75b14bc9ad4fa38b1e3e8c29e91a71f4614e42c78561025e512c91f4fa38b1e4eb42874f6394da32d61ec8080805f00bc006935f15ba32d47b1853d0aba4ea48d34f63805e00349af8cb522da46cc56e850f21320ef42b080ab025e416ca258fa31ca60bfc8d48f630e4e4d6a7d1c6f928b22a6c51581b50bd60b947d154598e4e28c455082e50cde06d47d1947ea8970fa45ed94dea36729543938a5a805f3c44718876d166200ba8bac2ff18ad3ff63b691749aaf0a5c3378d571c0938c67919459155900be78886fb0eda53040178aa31522290452a8e311ffa43348d18569289612fc8d9853712a1512e5208a5505a20c0438c863328cd3ff60178f1115461db452094c114aa2a6c3918a2b005e3c44551876d148238c453b94c1152216945428f99289538c678894c114aa2a443b6927f15361c8c5158e3112a316945424723852e073416894bc805f1c8c3958f110eda28eca608a4f05a22a3c355802f144a3ff4597958f151900be51d8a8f0eda570c718802e8e473c44a60872b149e1db451d8a8f0df229c439191a3151a1b143a795c7063e298478494ed14fe2bcc506834112a153063b68c55191e0d742528cb8a97b06d459781f10d52202c3b28adb06822c0a93fd0cd1cc61a7493f402f9b4e40dc53f8af314c20d0401751a383fe468c86647238e5628943558723152a1bec597939f151a235c8668b9f0ad23ff465e900114193c467888aaf0e562a5a8d9c603008e0b4406d8f110df252f453b8a6714562abc14b81cd0eda1c6c38b83010c7e43342b484d706323bbc8d995f6a97b180c06d8ffca3671aa433687650e9a0d0418f89169ddf23e47158d711dde46ca7fec72b0d5629845128ffd23ad52e653391d7145552ae52785a914b546ce44d88c109fe172c05591b2a94716a451251bb943a018452a51b79cfa180c6af834703da33cc1928da5039a368c2ba8a2497f30d1c14b82d30a320c949ed91bb236e522c48b8bf90ebe21740d3802b0d52203c4188d71139e43a415b8d551e9e02d4539549785ca1472a45c34722fd4f6e17293db159d45a650c8bd7146245a41758627167e069ca4143f1851a0fc47df5137a26e17a2922ca7d152e286492c92451d814b8656a92e11951520e53e8a9711522862698cd31141d4c1e9838a58a90315d42b14327a9020c9c502548185d60b9c50e50939a76424cafb5467a8ce1cac5068a6122222892a33ca2b1426444453350799ae220c47408d27283247bc7f68b0328c20c943d282b728ce32a404f87e7126e1df43cc9078a8cf1c945068cbd14e1518650b8cbd14f551663958a94a833292c65e8a04a81b296450b8de314d53c1e3928f06995f292c5108a0914ba32bc88853d98da61b540c2442d94b2285c53d948114d602ec2164be3941a2a3c5388a6114762f8c51253519b7e240c46b88951ae62804ad58a24a4b3496453e52bf94265034508519183fe1b7c3138faf02b21c3c886c5230d2202bc240910d0cc53ebe29792571daf0f8491c46df83fe1b7c1c795628dbf1a442fc959707c23b5a0ffce530c6a020436f81ff0d22565c2fc8ed787be0edc9ec46df8a663b5a0ffce531db2036c13a86351efa515436f95bf03fd1b7e72986351efa09d476c80db010251541d0944b0dbe5044271941912de26b44f28a4f0176135c35582e7085a15f42c091910fae20d468a8d770192069c7d785fea3231aac27186fb0baa38ac58d88e7257e23a457483fb198a221c7ce90b38346334a216c18b09ae378c61188bf118239ec95f842d01f91b7e31a8f7d1ca609d476c80db2896515436f9191141a1aac2b595030b4e42ca8c8d5ab149e56ac05d82e714c2140435584d7077a17fc2fc81a70cda1bb447c88311aed254e1f98d9a8dbf2e7c45e889f0fb6226c71586351efa394c13a8ed901b6512ca2a86df12de26b44f28a4f141a29843558d1509ae378c8ea9063257e160425a816924bd1b7e5d88ed90c6a3df472980db232209d476c86351efa2e7c45e856b113e1e643ed8e5301b61b7c9a88de323ee48344a9545594a628445478a752856299492e856b188e378a36fc5a91ca61db436f54539e121db408d544ba13e284c548856b2b562e7c2d488bd155e172c3b68f091ef54976508925d151d41b653a951b14ed3b6604093ef1ca618d43628f7d0836187483b8ed920da512a9f7c76d166141b6836869107be32549f784a6a8971b84a24c0871ca93e5643e84d70b663e5285fc459217d50ce73d80faa85b13d41e68d312b5629825d3c0bb174d50ae54784e314e9506653084e314b9504e51284e31441504650484e31419501e37e84e914c228945068a3b12422a3aa02ca3909d228eaa01ca8b09d22a5aa00ca3b1ff32a345308a25141a3fe453853ff836a22a29fed55314f922964528a7ca7f316a454853f3950616e45475107a20e2a325bfcb7f0e954f2e3b38361030935ee15785009a6334c450447978f2e378a580c74f16021d320acd3cb02b112fe3b69000893714cc3198d7b082a414c25f849a9ee31d2c7b8874ca7db23648a153e9852e22b29f3c00d0b394f967c0871906023f3c74583eb08324e8a932c1c3232d3f5e2998fd6a123153c6f142758ee622820ffca5d01b629c446c85a914fa)) (q (ReplayFast.packedGroup 6 0x17642eb829325fe407c5704f67a44624c44998935126e3a044188d711cde38ac46187991eba0aa41688b711ece257450f894d052e45327b3d4d909ae348468f8cb30b961ad41b88a25144216ac80f8f4e885b011c5538a7b148a28bc5358a5905a610b2792cd2722ee0c9ca2a8f25145e29ac52c9111142d3c966938caf23f2135c7928a4f1df630e4a0c4f25a44637444998e2b1e493cbea038a4c80fb2a5451d8a4f00fa488a216c1cd052e135c7778d1e8553286c7b38a34850b077c38b87710d2254641138d270cda02047c083b5077a148c7a19579258e3a0449887390e4a488c52741df8d2254641138d272ad64b8429b957128aa32bc0ef870f050a020415480e324a50aa6ab883270d22546469390590cda0204589836502563e041da86a90cba0ef4295842d063a032418f874112623a0473d8d6d09fa544479786fd1ae50a1636a83eb1f020edc8df41dfaae21a541548d1303be477c1b186d504560a128efd1df001d4b86ab582272a321a44336918525c229ecaae8a6ea5c35544abc955d14fe2a0c511896b13c226a452f8a4d0e4a4b82abcca952aef169454455718ee234343b187670da60d84007556b8c663e04ab4c3db01015546aa8956915115546a038d272aa22912ab4ca7f1446297c5268efb2ac70a5ca70555da80e349caa8c5a5144a298414b922329c33aac68f54078b4a293a76bc5a51419362e52c818b142d27be498880f1ab110966908d3b1491089e4539059044e14bc76b899e844f1a4482c9519084a1dc4113853d0182011c4f7811f0e224e3a4f7c69120b254642128771044e14f40608d8a844f27bc1138a4c93df27bca708a4893df4594a0392f90b4a289454789ef141953865298a05143a26dc51952f98b4a2982212d0592b1e5544a7087650da6196c21292f8aaaf030429e8116a9c30d7434894e0a5f33d94040411582b64be408a4caf995e29d2aa9c5b914720d1c52655518a5e2f242f8899eaa8f16a450652f5a5ea29d2aa2c6b327e524e655a953b127154ce2bf8cbcaa633a0441885051eee50d2928d1a924a22dbaa96cfcf04fe1ddaa95d54b011954a66f48a10aa4f300c9e24cc7998e483c3a0551d8aca11cc0405519a0b204bc5dd8080811b0614367808caa1f12941cc839702a6094403444a78d360fa42cb84a6aa1b1aa46cf52e185b215d4271832519524b846208931017a02d474087e725fe175c810550b8eda49faa80c0c10b22144aa7ec31f29ed53ee0558908a9eb14f438e50efa18643ba926c11913364932877c99b249a198a78ac5a1092e12943318f150a4500962e682d3004931360e682d321dd120e241926885230b944a68c4d052153cea78833715f2398c3a554f18e9e166410254ef8c4e4e3a84cc53d1f46163c84c80c129ed538e27485cf1a8706d46a154d586ba0e629f2cb6f2b82189c29e93e4a98f1db438b4ef18a6e531c7788f269883310415a54899e4e512e20d8522a77b106c76d53a1995233c4816c56920594a4e20d8e8a999b33346544c2b8c5a105461586230d524a4a64fc56b079a327a5abc867102e08c207fc0db0e3a3e8c006802f124e337c287856901fe2abc55a8aa914da19c426b95351df103fe06d871d1f46003438d8777124e3bac1f780db19be143c7e1822f0a2a02ac2b4899f1f4600bc07f8aad154628ac7bd8a4105a607346a08cf31df20cb41a7834d0d0e16cca0540ff87de02ac06d8fc30ad2337c7d1802f289617549d093bd1636069c48f8253049a25042d7875f06820c74a4680c30102156c07f83bb168e0fcc8b28b571445512eae78aa6a77b00341f78cdf01b63e8c01793a1163635b44a088f90b5e1d7c1a0833101861804128948d01fe2d1c02c8e4314bd4e861f780db108a0fcc2d7912d171549265b4863e98c73f0c28785130ac20f8c36d4b6985362b747d1869f16d218e408c800d1f464e140178c632742255494185690e7224cc71593bd155e2aa49248a6ca77b4e141f78d21183919de33b884496d33e8c14d800d28960bec56e8f6f0eee2da49de544b9f462b7414d800d1ede1c7429c93bc98c73e8c9c28c63153d4ef60068fa3275b25549d0d3850b5e4d8ea258aaea50f1c74928c2fb0eed318e7d1800d00b23e8c553800d156a4e8455684f50a9600bc6fe912d07e630dc63188d71ada1d4447c85f50dda135c5a0467787e644b214dc62f15ba535429c87fb008a0a6c17d8b8f03863e8c00686770436069c9288aaf14322a8455a8a471b220b549b18fa8a4a314bc0068fa3270a0164297802f275a4d343568fa91616303c49988f72bea1ce233bcadd05360a847e18676998716bc51c4677a912020214dcadd0ff6535429c852f0c5e3e8c0178677008a0a6c10a81a70382018c9c2800d00b2187c7b586230d520ed406185170ad21ce44988c6d19862abc7d48aa099874e1439c893118da30c4a358fa926990a6e14d93bd05490a6e006829b250d19dea6a8add0ff6070c0068fa30a5e0164a6f9165198614bc7d1800d005e538c41e8d71179e0c9478c873b068e494433b934ca9c70b245f98d90a9bf55ac50182e7146545968b28a38a9ab18bc38b91a905f63e8ca66c00d0eed3c6652d8f1915994ea62b393a924ad1fee29e87faa98f14dc07085249b5f2b3419295291b5d48b61cf839702e248b2a3cca5f150251e45424fa39f46) (q (ReplayFast.packedGroup 6 0x3c943af41498d220a8c55888ed154e077ca8c8a9514f619b438189191c56052461886ed0d52276ca9d41498d220a8c5588aa711da1c0c48c8e2b14b2546482c81350cda05246d686ef0d5226046b0c341178d260634882a315622a9c48c8e2b0cda23b437786b50d6e24743cc891115b6416452c8d6113f227044c1813506fa0ddc5228321130247ba6d6c69113f227044c19059026a29643368ab12a322a546d685ab24bd36b63818d4b923238ac96e4149952a27e44e089831cfa2ad4a9d89390b7a052437749db8ef61d8a17ac4e30ae60f2470c41df8d2223b452c82a31562276ca8c866d03be14c42968a170ef629ac17a870d123238ac6908d3f1ffd32be6d68d2091db276c657869105462a9c82c866d11da37544cf83e71a9537562968d4b8be229ac668891891db1a4435488ed2a7532be34882a31562276c28c8aa72a322a543368a7b0e06349c48c8e2b16363ffc657834119da138c70c89f91382177c37782610dda133c69085ab07f237e443488752b46175c6a54caf8d222ac4381891b1186244456d89191c56244c5cf8a7b2a32349c54a84e320b232bc0ca9460995f1a44a8c8a9509c62ac482c8f1306d2270409a866d142e32bc53584d71a4212e42d595730b9532be29a8a45236a03249f8829d145d30c62718573090a38624edc6912a3255e22f8c7031561137e1f3899e854719b43489059026a546401a8191098e349c4c482a309be1a54421896f152a293c53f851d244655b44988933126a3a0471588c30be1210e39295788d2b29ec3928a7089bf3d0c1518d27131255e439c8931126624d47408e2b1186137cab68f2f09fe005c34a85f1a9b216c42d285ad135a17c4530469594fe27844d48a5f0b56169c2f8d2ff24be347a26fc989197a282c65e8ed6898f064401a86352a32416409a86911efa131c26f4285850a2a5a2cdd5471431137e6938983138227e454a8a7b142e56ac44f8b9f0fb61e6445e8fff2ae229646c582e71a2a172c0b485a709aa291492f8be6898f00d431a8f7d0cda1a44a8c8191098e55c46e38d270e02515426f8a09149623648c444dfa9be409426f851d949e374450644df9a4e537c64184e31df61c946be8931126a17642eb8e811ae241e446185ab0b4e407ca0c8fed29b21e141a18df8898f349c31a8f7d1cfa1ce449889331d0238ac26382fb1c9a4c5c26f8a972b56286226fc5a90509131e6938e7d0e7224d446187771e124c5c8fb92452956378caa3439ba87a29ea0c8c0350c6a06441cd8f7d0a5e495c1f08b47233252721cdc035125e00d40c8951920b204d4348866d0736537c26385a512de279454a8a8f135a28ec5309037149e283426b8325031623ec8c38bff10ba160c1a2837f0b5a497a263ca89211a297c5058a4d09ae46221cdd519006a0a8e17d8feb1e75089e79b8a9683bf41649c6899e832318d49db41498696497a01ad56b0069045651294c3151d00d608a81df0d22546473e8149156a2a9c5228a2f2a7600d20a4c1df0d2204540f683692a3239f4336822703220522142ca8f20fe29820c8d51920b23cec297899f0be24e3a0a4cd2729461ce44988d711cd20b4c5818e56822b07b40ef86912a321a5482c869306820a14ab581151086166c897851d1f020fac9dd83b5018a0524151839502b61c4c88e85271e75052626f814903225254115865d098e003a113c22715690a8e34a8693225e0e6c7c082a300ba09c49dd866a908704541a081ed03be546434a90590d2617c4897851d291a05240c89495010208ac32f800f0776105c79d451d8546017413880850cd6038c6e68f3a88571acc5474115868207b434a90590d26065408a82fd225e0e5412482a304e21c3c18e86db230104560f682fd20b20654ab58047050a0d0434895190d2a1a4c637859b225e04541ca8d93054609c4a4a4285914e07b41b481df2a321a443368fff1cfa089c8e982850ad215bc2d78a7f0a5e2e6c91c428589ae1d7477c42279cfa28c453690971ba907b6348951903be39f4336956b044e07b4792828514b62b344998e2b29890a1634881df0cda5464ab582271cee07b673e81ed2a260a147f18a53143a28cc01ac2d300690a16a898285143628fc35991f2850b3b444ed892b01922e4c3af8b472a89089e73e828503da089c0f68e7d0856147451d8a1b146e357ca40451d9cfa10ac16888430d6626d44f6897714524bd428e48439cfa10ac61891b725e910ae7f18a4f1fd230c2142ce7d195e3c94142944f202a1acc4218a4b143a28cc5248fe91c72073477c89310856547a657ccaf1e4b472c55a4caf9cfa0a14a2786b3202a210c525899d12be28745198ae11fd238e41a681cd05a635f477c89310bb2175c1fc8e811ae21e04281809f0591210e3598347085b47cc50d4285938a261c4fe8aa9152e28c45238a5b114a29f42ba8909068a47cc1a18d7d016a1ad47d94227952e28c45238a5b14fa15d4168856283bf077c3489519044e349c82c81350cda0a1431992e10a3255c4216941328562b841728f25282232bc05d84e310862a52792cd2701d63c942718f6714f53c966938f6715292b8652784e3149510b628c86331a4e3c94216863315c21b765298f6d24463aac36e4ae181d6011c7b38a4f149626744ea895f143a28cc5248efb0e4a0b4c0e684d7126235f477786f71d02) (ReplayFast.packedGroup 6 0x38126c3c6a90552367c35686dd0c4e351c2e7862f005e28c4794917285531b7431393850c5e4db41548aad1536299c5158a9114aa558c60a42a98dba189c9c2862f26da00bc7d98a2f144a287c5138a1d0ade3bec2e78d87194a24cc49a8a21077a38ac4618de30b4a28045118fb929f60aa27d9cfb329724c548fb856f1aae2a32a5cca4f0ade29627d9cfb314a229642e791729f670a5c7d99315953e355c5354fb3a3ee39dea7087928dbb4db41f795a71cee18d4929800d1f664c545518a8f0ce215bc36e5315805e1aac52a8f1d258f28ac14b8ca9064a0b9449989371c561e641bf8189030652e2929d53515513ece1f786a91f66367c5544fb38d52367ca9a4e77a6da56a4ad383ef005e4e149a1863f1cee078c929836905f63ecc3559535137227c454d8a911e3a361c60a87952b7e4b1c542852f1cf13ece1b493432b5200bc5548a9913da26d45478fb30ade30543ca8e79258e14bc5415253a6864e14ad495a7005e494c98a86ab15362a4452a8a131e3a361c65295bf077a16945428fb9015624245205315ab4e56a49c29253268600bc54c8a8f14a628447d98efb0ade24cc6528e2b077a16945418fb90156242498a5253a4a62a3c5298efb0ade3682929c6ab24a556a653286ab14cd494e54d8f1d1522494c52a536d8c664e1431695a707de18e49b68aaf15362a8c515800d152230544988c6d1b114db6319862d2b4e0fbc31c86ab15522a64514800d151e30544988c6d26d9569e55386ab1559559e2c1858509ae303c47b91c315da559a6c8d5a7001a54d4554862d14da2abc3588d470b9e2da45188fa3156a27f44c3869f02324e140178a4715ba145c28780ab1b2214f426b8a1900720b7c07c87d30fae1f446078bcf1c5631d456d927b0bd21cec39c8d1f238610dc0a281e522520b2aad3c00d1a8e2abc2e78b6914623e8c55a802f0ad245ca98bd53b154d4a4e3139292a0d3189c2fc459ba62e138c27e889b18ea166c2d4906914613b067608a6cab4b14bc56e8ad4ab473bd452354ff801a19bc2e789fd138a0c8c17489c313e63fbc2b4800d06d21c0418f94feab431c9c356898a9acf23f46b342f785ee1c22acfc52f24ad56569c69256ab231e4c6d98d9aab1b1bb437b823704c62baa837c5a50b5e41ba963c4d7126638ac37686f7046e098c14c88250b62472a25ec3e70c6614e4229844f097a4b1a0c0c0f901f602dc0c090beab170f8430053b98ade4ee2ac0c4152b0140d681a8a1aab0f019c34d807aab0318a476d4acb8a6a2b2aabfc62725260202ab9c1c32abb478431255518c4a106c793546b86162b7296ac52f2895476e8f0852a9c8f2c7458149818e5e38c472393f513025542723c72f1c6229dca358a2b0ac60b9419283691522476c49b879925aa0584498883127b624ac27189b913e225ec0c48a41121220144a68903016a06a42eb8e46a97328ac14b8a672972347c35a86b70d0e1a24a054e47864a56cc3c084611c8d554633885d527ea504c6be546b930215d49fa8a90a89f4f6c514543b956a296c55093db14614f3e1da8080a5574f3c556436f86de3b1c49e40df81be28cc50d8a3f14824fdc955944681bf037ca27834728d650ecae640df87de2f549f1893f0ce235c452a8aa301be28aaaa7ce7d156a2a84554830d152e17342ba8ca4aa8f4f6c50d554584960c72a8fc569265d154e3a885531da9118635b8460aa2729348f98a22aa230ed47c054c3941a02ec5384ec7981e2f3c2f38739077a3b1a8fbca63143e47dc5244cdb99b6148a959d25b00be06127e4c41108a109ae309826b0c190d2e1a58fc891034acc39e463d810210341ec863c8af715ec44054af89d22af25efcbdf119d52ae20e8d9ca91b5164040548b8fc6049221dc0bb0875521e0068ab4a90305cc09950818d6a1b948408ebea8d3331470581b70bdd1b1e36391c4a8c318ac0284bd18e062f446c0543d85ae35523ddc2d7065a1eec5e947558cda1d528c9d1930ecd44962f19124a76f0bec8d453879c9a126c17d8042a1bf437c71a53539bc64cfe39888c08827189c29c83e7089e114c20992c6a5eb069c85e4f5b8a723d6a7bbc4d724be200437b86bb0f62382a398c2f100722f843988f7717dd4b860d39434a58f56ec61e493b9f7e032449d887a90831acc4205253982a36866d08de2a4930ef492b52458a7e4d4a651c609059121061728347039a2c0c67988410df2328a8fbd4871599474e0d79111219d2bfe2c7936b15fd46fe25c91bea397135c69086f725ba46fe13187b0a36f0f34342829518a223dc68f41b38d0a06cc7f35199a95e4cfc57743498d760d243af518985d245de3828bd1159d453605a82b8a2231bec37e8faaa15320240ec507fa02e17a42f381af26f9059614b8ccf12c205943d88e0b196541e62968e609fd3194c32b86b10d5e42a27f1c6710d5a3c1a7d9ca9914ca2a9c6c38a74887710ec27f48e3a95a569a241c2d1090513ae27588e286df1c841b748fb85b623ea6ecc00d1bb13d9e168948a9eab17349c348c5801a2312632c5cd18c93a8e0068ea29e5f0034a34456385ca158a6e9c57f1ba53b462e795c69cef49240284e5f9cbe020265cccb922d9375e6eb80809caf1b343314e39801a3d526ead54f1f4536b65178bbf14d530c61789110930328942ba8a2091db312c8f741dfaa76)))) (q (q (ReplayFast.packedGroup 6 0xaa44fb94031d6a13a429c94c7152927de35489f71aea3a7c00f89f1005e2abc08d94671a8d3a7e00f8bf90d5239de5f58f6893ef2e54abc441f8a724a4200fc01f0d520aa45fc8b95083e35d40068edd1d3e28e452f8a4d211a2a24542802f064a0b446208e77034e29bc4fb8e87201e3d5a74fc6a9172a107c6ba800d2af2107c00692f90d522fe400f841f001a0aa46ba8edd20de47f42d2802f15223a7c3388d2714e227dc74383bd151a17fc0d3807ca3fb007c20f800d280e107c0068b950d5235d4abc841f001a27c401792f91fba00342d28bcf233625bc4d68a91141a19c40c592709dbb007c3548bf9172a107c6ba800d13e23ad4a028e7709d2293c54a8a911d3e283481b82db25de399e49880131ccd3a7e548867114c2135c01787fb144a32cc7558fdc9cef2a1452f8a89211a293426b86710f2624cc49a8e2b118632cc6f18a230ff6282a6c3c6711ced356e3388edc9a0f0bc401c818b09ae302c5b688c301fa3efc6f180ab1a0d322e30e861f07e6070c6c3441f93e229b46458a31083e2e5400f8a5b0552291c6ad8a190a7a1c5c3ca87769ab70b6414b8b9513e22a2c0c5803901a63cec07d8fa30fae2ad471593b31a3d322e20f89f1172a2fe43fd8a191e763e8c74f441f972a107c3cacfa31e75107e20f801f172a2fe44f8939924a21ddc9f28542883f27c4536801f172a2fe41548a311e763e8c9cc8a5b241e1ddc9a993e51431007e5ca8bf913e20aa4354802f06d2356c20f91fd155e271453e8a3115161ac4357879514da135c6458f69241e2ad497183f30f2621f445e8931086e172c74080390b62007c4e94795883e1e528fec77123fa55f220fcd5b13e20aa417d91fb25ea2fe415482fb23f62e546ad89f11d6a0da40178feb122a2abc4e28a6d241e29f45458ab50a861ac435784d70f264b8c0758931117a3a0420f85cb2b62274a6adcbf913e20aa49b78d5b17b20bec50c91fb1d3f27c455a93b3172a2a2c5fc82a90d5200bc7998b69253a351452381c301a60b54164883d179e3a7a6adc2a917f24dbc5ca89f10d521e547b4861f07e6070c90582cf2a1a29b450c8a311516291c26b803901a60b246ad8436a4170aa45fc86a926de1e5430f81c31ed20fcc5ca89f12afa29b450c8a3109ae00e421b887b15b645ca74fce9f0e711e5690589f10d521e546cf8a30a4172e544f8802f14da003490551739516548c523479593e21aa43ca8d9f15411e565ca89f1005e1e547d1930b280652f23cac1b5172a27c401792fd0a964c542b791730b9e1e5298ac6a91b3e2ad297ed19b25fa521c54a52fd836a1aa40178d9f155e27144c38a8b0d621abc2e78e052ace1e5297ad57d27314b1e9bf8a549d232e7c74088bd12621ce4a064d87886e2dcc6ac4b95972a2fe64f892530d522fe46ba95a697f327c492986a91b0e367c5fc4d878d5627c4929800d25fa0aa4354802f1b3e4db474883251952284c49888311b0e53d417f8a2b258e29049ed87a525ea343a6c3c02f0d5227c49298d9f26da003497e86ab1d22284c4c08d872bca299a6c3c6a913e2494c6cf936d001a260498a86ab005e4bf47488a131b0e559429b820d1a1d2fe64f89253001a2a8c547936717f24fe62d28a82a6cf4d9c17f89f124a60aa40068a8f154616946379506a6cf28a49b689f124a6003497e86a9005e4c36009856297f31aac50889f124a600345fc8a8ea5fb3c742b786ab151d3f7665492ef1e392e561548b9497f300bc2b78e910d561aa43c98931126e3a043cc95ab17f2294c525852f0ed6148c20e952e97f30b9c5fc4e9194aa32a46d8c2e7126e1e645fcc6a90316004c9234b958d5252324f8c75705524fe44f88b951d2253d429e871705fa1dda5cac6ad26b61ab497e8a2b09ea27c407593f9155a0fbc3ab86a9005e14dc83e8a411b622fe47ee82fd172a2454ab28d46a5fb27c415482ff18de4d9a7cac5b5281527c635693f9155a1d5c97e86b90d7600bc4f88e91172a02ec2da8a4105aa35047ca832d06561a1ca054f95a61a2b7454849f18eae4bf435693f9155a0fbc301802f29f628ac02182eb2a6a4e146a381b521c20cb419589f114ce39b49ad4c638a7206fc631946f1fa927c635689f113721ae435d85b50b5e3e54a058c0f179e3242a9ac6ad14560bac9fc8aad0d721aec1f786a9005e3da420983f31c6a36c47bd81c3007210dc43e8885179e20545d68bf703ea1b9c2da87390b06502aa7dc7570d5a0aa47ba935aa9c70a4c3448d1ea7f33e8c2d494e08dbb15a48b642a985523e8c36e93f90d5a1b72a70c6ad152151467498b00a6db29543558a52a62b56fc53a520b94c2299c50f8a6314be2e8ca7146dd85524c2c36e4d919cc6417c128922c9b0f1aac4a88a909a1f2a643558a9a8dbb2abc92986271a8e173c337862d14da18bc51882a91f462a5c0178c9f14fa1b74a018d428dbb29b426b8a310a5e38146ab88d114b62db49ef8a190a4600e482542a98dba189c1548d910d5a0aa40068aaf0dba189c6a38aad0c5e4db4533869f02324e143018d870ad2343c941935a9b0f003455786bb145627c44dc802f0e722f3c6c392fd0b6a16bc7ca4d87805e559453b8739126220c4515853d0a2a06d4055920b05710aa61548d8722e72a443548d9f0b522aba6c3c2a90d52361c6cf94509f6728bc54f8f2998da) (ReplayFast.packedGroup 6 0x2e7c3ed88150f3223e40d980b9188a03f49738d5917de4324999809f04d206ac25c900a8f2f0a5c55a920f18621e5c55486811542189c9a94c4583160bc407d44358a5e10d492b49bb946200e406684d7006a10dc3008885034e311221ad38d225a26ec5188a19148e0b7c53680392b3e0fcc2978a6d14320ef425084351c46221405587db1895326e1da8f26937744b45188a19148e0b7c2978a6d00720fcc26b843710f622145a887db1376106c1f685150156312e62580f897f3009446b4ae1a1f2495a455c8ab1551248655086270c0922ae5238a8b11561bf449048ab9516291c1fe81cd103e22ac732917295ab55a42ff481194b62ad45188aa1287606d434086f919362012261c6650cd2130c23a479b94a62b848dd4793952a293c512868123e517ce56e8e7c856714fc2f942a9868e4bbc4088e5c820b078c7d180cd005e04143b982a914c2293c1728a3b202a04546158f36855316a40664105819a3e8c01785a903c6298451d82b31f9e0b4c17e80d1a02a0452066caaf01a224c463682a91f460334536811b146238145508633020903361548fa301a224c46368aaf019a28c47028aa10f26189c0824793955e034449880cd146235b4554939f148d03363c982a901a224c46368aaf15421e44066479385523e8c31a810485532abc55a867101a224cc715801f0552348453642a981a224ac557802f055228c431c87931eea06045508b690b9e500c4814793855228c406889311d0229f4907879316d22a5cad595e514311e4eab68f0b0fea3b2a154caaf01a224c46b68e8118da38145508181241e29f455a82a914b61ddc6e8900114310aa68808a471e164e7c9c38aa88303563c11891010eed041608280cc81a31e4c53e80cd01a206041188a6d0bbe28645578ab50ce227f44c3801f005e2fdc5d687390ad2425c2c1805510de0aa451886351eea2a2c9b18d4515a20e42154c4d700723484a108c5a8463563c493877705f6010c25e4181955e1e4c0668ab50ce229f44fe8987003e00bc5508c151ac62a5c2b485850b062da4518818114da14e428783bd138e23246078b3511ee2ce459d908b28461bb43d68055099e2074447845d001208c20c0c6712aa903465578793019a2ad4338801f01a228c40c08a6d1a4223e463682a91c0a2a82154c02f003e1e4c0668ab5155e19c40688a3105520bf48f98a5a85531e4c53e853d155e033455a802f122a03fc6ad8a9683031e4c0668a7d0302563c319936f0eed06063c98a7d0a7a2abc0668ab5005e2a8434f8c151ac62a5c2b4850f1e3204649aa40d18f26033455a8a7d05fe03444938aa116d2305454b40d1955e1fec55485d50ce200bc53693631c862a2c47b8ec7125e2a82066ca7d1f46033406882a9030228c2154caaf1f46007c79d8aa90baa4f7c52d82a90f36043c550866f067d043e31983e7179a043c7dc479b94b612f43cd42a994b62aa45fc8a6c81a329f40668aa91f462abc0c08a3101a23e8c0c08a9709d20aa20c0ce531e75034650c82eb155229f45458a47273e237c7328dc501922d1a066cfa3152e29f44fe8987138a2abc00f802f15aa18bc3168627146229b455084d70cde327c3b98f53143200e473388e511f22cec4c586f108b61164146829305d638140da88d111a6302c5b68815030210dc0f980c907e6068c0668a8b190a149a066c0d1019a2b1a733cf291461327e56a862d14da189c550862f14622abc6ab8a5a95ab3e8c557801f15aa327c7ba8f3a9b63341c47f4c9f9e7628c452d928115424a4c91c4ad59f461dcc4fbcbc91e751e4e557879313ee041456a441f85f647ea082cc9f0236041427a88a5083d327e0828aa909ea22948ad8f3b03fe0aa25fcc319148d041627a9259114a2abc00f8bf9154204145368f3503fe327c5188a1926a6296c3b9929322d1327e27a93d70a534a4c1f5449b877a41a2082c01f155e13d4452925917f22a8408d8c630a7e252c79d849b082a04142944c638086126c79d4bf9a93229b408d8a311c0a4a044688a5b1762491465e8a1895ab4ac455a49f7955e4ac474f479389ea1e4c4fb8fa301b618b49cc49f7955e1e4c55085cf0cde13d40178a97114a27dc64f8a6d0c5a50c24fbc4f50f2618bc31c915a8f2713d401786270c6a2aa406d88a526f1107e55482a9805e4de200fcb9513e21aa41548a8b003e35d4544401f85522e544f88a8b0d52367c5ca82a9149a107c51189f11516007c5fc86a9005e4f6c73b8a80883f2e5415489f1003e57945268a8b141600340178db11fb90aa600f8bf913e227dc39782a9083e1e4c3bb8f5b29da558453e4793883e27c45fc801f05520bec4b88de6883f2e548b286a9003e27dc154841f05fe0b3c00689f11dba0034354802f1dae1e4c2b48ad51e3a14e43388325229e434220fcbf9003e0aa400689f7172a1aa44b88ad5083e57948b285a5141a1e4e16d8792883f1aa400689f11db90aa64fb8e670e5e007c5fc89f105521aa47b4800d14b62b7420f869f18c53da673389f10d523b762d28a971b3e293a733c9f11cce28c400685a5144939de71b947d03b9399e4fb8e671dba003400f8b9517f21aa473b8f569ccf00bc9ed4793801a034c2d28a911cce1e4a76ec9f706d21cbc00f8bf913e21ddc7ad8de78b4a379a4fbc9f113ee3a7e0068fa3156927de00f8b9513e2)) (q (ReplayFast.packedGroup 6 0xea63188aa884032acc23f8aa104022abc3bc8e6713fa27145a294f314fa229470c870312262e7ca0b84ff0cae0ea42df831f1b2e39aa32bc77904022abc5a294f3114a29f47338ab308fe1c0c4898b9f09fe39dca0b8a5b016a195a73bd4f3017a29f232bcb4529e622945508a7d1c322a5c4fe8987138a1c144898b9f183221947a48cb1131e474c6e2447f84022abc3bc8ab3219a2dac18f9119282e1c1c2508913208e306477342018ef2399c52d8ab313fa261c4e2864504022a84782927f152e3c4453e88a5282e1c1c7f78cb11226244405e8b9f10ca13f432b83211292240c2ee8dc50f1211fca454657a4fe29f478288a514b6505c3838913173e13f41de89191c56219465880bd1fde19147888a97219a27f44c389c50cae446482f847d1cee37142ee883a9cef191414a88e90cea347c92988cd14d9195e60c8f0524fe229454b874d0cda0ad447e81a7155217fc31586292989080652d85cf0cde19144fe89c505d21c1493689c312260ef460c82011e22195c15b80ab22ce16fc53e4657863e53fc32b8a7c84030ba43828913183224442e789fd130e27144818201014613c427382b7152e29f418f86578b1e1d3a100c2e924da173c382891112060e9c48d88c3123238ac4898751183219bc4e181af036e1e2c005881d10de195c6f68fc504020f4232bd0ad08fe195a733cab30ad243345508de70e961d3c557831f2232128ca0b870524da244c60c9289259a29f26f6c5cf0f5a1ea440e8785074a262c32bc6570d62088a6f3ce9d0e952e163408b849b8b1e343d487e30f0a0e94092484d8f5a1ea442687a11d860cba34bce7d212e1cf455a431388d61a5c2c983129b3b04f40a080fc9ac7163c3a949fb93f61d7a6a1c955220e4fcc2dc8e711529318e96185a91ffe39c45474b2f8c6600d41f24981949e260454748ab95ba041445549fbaaa64052455c77705210f962fd85f9123e0f941ed84c2820b18cc05c8add115626ec90089fb294610a408249fb860239324ddd5970d22247c2fc90310cd122ae56e877305233f5c79d40b9852202e431980cd137617ec2fc83db07ca22ac48f8add098526ee05c8291019a00d434895192a5a318a455c63303021a4461e429193f6296c05c82910a722a844558aa914620a5c4dd8a4693f70a4406689fb228e2ad24fdc8ab26950a4645580db24b229f45508aa9146227ec55a8d631a86367452d8a31052e2a840da89fd130e2714523945d039a2cbc1e781f1052220344098c0f118642046c44d9d819a22ac550934724c20d049c14d6385a6291a6a1ca31154222ac06d88a514fa2aa42e681b5148e240c0e68fab1a86202c0f888d70dce35ca4fdc0db152e2aa44dfc1b5036706cc60a48ab817220463168beb1db5126e06d9258836727ec49840b9817248040668811146206cc50c82eb14da00e405c8d630cda126c44288151156189c8cb85fb03864b7a24dc1b3143229b405c8a8b1462135c4df849b1f7d358e4088a3114da06cc50c80b91516358c5b684d71e6626fc7df95190937126c5544d63902202e45458a6d11fe3ccc69095190d522b5c078481194da28c40d98a1901722a2c55081b510222ad401c89fd130e271426b8f3317de2db421c8437077a0fcc494808097df1a040da82eb11a223fc41b92090bd23edca7187b50ba60f2c3d482b9015a1e12408d14714b62fbc68388128b374e342fc41b3948e06cc51882d30a7a02e453680cd0b36296c14b8811155207344dd8aa103da358c0788f3a9ac728c452d8297034e247c0f88665101e1aa447c93329023166c0668a47036602e454589210bbe20445d08f32999b312c0404c9f8d5248ca625c5130a1e0304622cad3221d2e8629e858f2a024264a6b8ad306260edc040459b819a06cc29e80b91516451c55a859b26963ccc0408473174216344c686cf0da211025d0d23f0a1d23169f088c48b3706cc0668a4714620b4c05c82fd14da14f45458915155200d40e683fd01020f8428a86010156069c48f82b90cca3adc41a44359bce2a2a0d9d2010173291c05c81b314fa14dc518859b156a4f7c0668a5b052e208455489bb086a2a824ddc1cd05a606d40129006904314dc36f459b817206cc53e85370b361b7e96a8f268b374d2c05c81b30e5e29f429b80cd032202041f08b9b133e3cbc78a41b394da28c44fe8987138a13d40d98ab5241e166c2ef86df14b6291c56e88a51cfa208455482d9121232a41928c41017a24c40d481b11d0220c43f392ff0bae56ca410c1b309ea2b7473e86df14b628c452382d90b36483c55a862725262cfc3cbc1a719991b7e2cd80b90a6e0bf448a80cd006a020429180af076a20fc57e459b946213d40d9920f061a2a8455a8a6d13fa261c4e28a4715ba2a5c4528e7d160a226c7408b0b1262324489382d3104106ce27a81b315ba49620d9c0b9019a14dc0d984358dbe189c88641b389ea0c340d98ded09f906ce05c8a6d154214dc44d8c7503573b3469c40b994da28c450c843514fa02e40d58dd50ee6033454b925902b2135c550830d160a2e847df41ab886a4ff49078a6d14322b740408a972526166c1de80cd1462291c16f8039155200d40e686011376069c1f98d9d264902e621a8a311432296c178818b14fa29b401c89fd130e271406684d70f2e4644550830d1f7e21f44428e6f181e) (q (ReplayFast.packedGroup 6 0xe96381891b18160bbc1d243a9a2ce2a5c2d28a8b0a5a14521d2c5c701f90e4626b8112821b2acc55a810d0d024f1c4898bcf072229f490792f30df236d21c8c2f3021a4f1c48c8e2b12262f3c6078ab50d022acc1b489fd130e0e4453684d71a4222dc1d292d113ae49ecac643a58d02347c13186f90b9a173c44b8bf70b06331444192dd0d950e46179810d278e246c605891118ce2b6c48c8913156a1a045e788b7085213d47158c0f156627f44c3863d036a06dc51883a507220ea454548b7865a16143a043a9930e27f434084f5085218f40db81e31df62a5c7158369138a22dc2f38b0d0e820ac415583a9090a3ef408985b1237e098c95243a9834e078c2148e2b06d227f44c389c50f5256343d0803f0b62171ca5f908901fa0a848f68a19075232aa586c5830b86563245bc1af036e1a044fe8987138a1be437e85d1112e1cec2c182ab148e16c43db463d9a6a17bc45b92150ba216142c1832b1e3d0e4655a8681179e10a477d8a971832303c559839114320bbc3da9213074a18f458685ee8c7b078c55a868108523bec54b836913fa261c31e86f90bce2c361de8dd88c7b0bbc9098681112e1cec2c182b10f5256343d085c925ad0e966078ab50d02177c4fe863c87232ad43408bcf1df62a5c559804105f2291c9d2839101920b240e183a48c7b4d7c55793971f52173c44843a5874a39b455443a58bbe180c0288b8e87231a045e78efb152e2ddc028863c821b2a840868391074a19b461e8e1707ce18047c18f3b0a5a428c4cf89050b410e9655a810d27662acca9388b1278a244c55a866d241e2e7c53e86890ce21a1c4fe898707e233143ee88871bae0e9234bd5690bf10e9653e8ab5152e39f445291d90b4e049427e83a508bd0fc65cf8bcf1b021becad843c18f1a058c8144391956629b4381891918ea135c1798775021a2ad49d98391077a10e4218891b11862c6c4898c1915421a24343866d06d227f44c389c507821cdc2e584b502c604f466287a90f1a1ec43fe87ef031a00e407a80f314620fc42fd862b155207441fb81b911e22b921f8cc191cfd0f060868ab30e06244c5e78aa10cda1a5c07881a707822aca1c8cab315422ad434486870cda0e4439b8601034e0f069158a4687232acc53687031236230c48c8c7517c2244c5e784d715422ad41b489fd130e172c0bd816307221cf418f813d0f521e3443587ef031a2c3453e89fd130e27142fc8601034e0f0451880391e5610dc25a83f0961b2a844c384f518b617e4300803914620f0610592948723375c73e410d95422ad455989fd130e27141e0810d072229f45868a6d09ae1c0c6e981131226246448d8239173e2f3c71588c30e72348496e85cb0df6098c0b1813d29652c3655a8ab3278a244c5e78b0c87232acc55a8391152e0e7e6f88efa87232a84086839107822ad455989fd138a0e7c53684d71be61c0c08985f91232246c02894611c56230c3018a311a424b742e5828d02c623ca1cfce1718790e46a8c9236821b483c55083c10ad2425c287810d14da14ec70b8c3d2a32144424c839082271c0c5c486f6821b2a8490783c10ad2425c2878517156a160c2c2857f0eea0bcc1b48ab313fa261c26b8703122624645e78e2b18ea347c69082630d520e7c0338b5926be1cec18f823915d61ea40f1886b18b600e450c8113021a09225acd5191d110e7e5598ab50ad2143c38189191c56347c26b85170b0616142bf932d050e2acc381891918ea244c5e78aa1156a27f44c3851126be518439d8a31063e08e43d4886b18b600e450c8113021a0e7a288c5f9218e1a921e0c3c1271a483a1e0c3bd156a2acca9389310e721bec9c68a7d09fa2e7c48993c485e72acc52d8201078229b4179851115422e145ac83e7241e331c4988c032b45331e53e92f319331bec70c4b59956a2accad18913179e0ba45ac4b85956a296c55983bd2b46244c5e7941716b30c9491190f3198d2c3677d8739152e4cf470b95190bf1144610083c105e62ad452d8ab32b46244c5e78b0d24460ef452d95a3123a1e6448d8c0b122630645368ab513fa261c4e28569241e15fc2c28583282e0c945c2898f0f522d643d087c710d602ac01f83d10a22001c29680bf1516062c57a85ad06fe40ec92f4b0d956a2acc52d941722ee1c1437c8b0c85e70f041008ab50d022a843368a6d14b62acc1798d9701e2069c64c4e178c5201426cbd20f156a296c73e8de085e72ad43408aa10d121a1c3368ab313fa261c4e283e71c2e3e0c61e8601155228c402881a70e060bcc14b8a97212e39f448c891b17a638ac5f088c3065207c484081cb227a16ac84443c18402296c1e08aa11b2e19b455987031226306455a82e9064a3b9c559870312262f3c55a832501e21a5a6cbc3c115422acc100870312262f3c55a8a5b1df62a5ca0b832525de3a3455781a7096f546407843c195660804381891918ea38ac4898c19179e10a455a8a5b0bbe1a0468f8d211b2e0ef418683c1079638dc37c92d1052a1a0496084d713fa261c4e282e9064a488c5ac81af0ad216140558cc50f52144457287a1222a286401d8531086e2a2c25b934e9c6f2acc100870312262f3c55a8acf14b5365e340870312262f3c60785e70df22b32628c66d11992d1635481c31c6d1e9e25a84048caf133c35787a688ff2e7c628868319fd) (ReplayFast.packedGroup 6 0x47ec55a853f0a7229b429e8045143213d464281f915422e3c3408d1f038623e45238d7101a60b5416441f98c7a150c29f80cd017218bc29c84f5190a14bc5ac90690bf60f840fc8f6a96b35464799463d8a8614fc05c82fb0c5e14e429e8045143213d4642821b0432291c0d381c301a60b54164883d18320ae479980ab0402145c568923e8a8714fc29e8b588a7f02e42a1811b241e17cc55a853f143214cc75a8a7d0c7a2a84a998e81126236da31ec0b90a86046c31e8ab48a87150c05c8b850ee603343628f50970b02e453e8ab50be6483c31e8ab514da559455045438a8614dc21a454394b629b453e80b90a862e1445f8de503fe2e925c2ca1915ba49647604b5995522864523898713fa13d429c8c8514da0fd443d83fd019a135c21883bd1e66080440fc51720b654721fac3fd01a60b5456d8c670592207c1fa85ad2711181631e86350bbe1814066463da402291c397920f0be629f431a8f7d143202ec16a863d152e520c8ec81a71d0217ec498866d25e50bdea1282f6961b17345404ac7937a25fc56344f3815613d496680a3077a0f9c28980bf14c203ac6f485471232146463a84f3001248140dc4ae189ae316a2f0c23f23c6178246dc2fb1dd51dfe38e8513059e3c5a2f0c5e122090e9e1d38ff4896f2c8439c448b8e06244c5cf901f1c3256c48bd42018402003405c8b6915ba122c2c78aa10ff62aa455a8681096e31b469683bd1ada17347e18d4d010112de0068201154202e456e848b0ff614f42c78ab50d023f0c1178b690ad2152c8cd88f91262488c52d82a1096e2a2c7bf8a6d1a421aa42a2d4c9010112de52d8aa90172078c4e28519096e29b426b88da896f18e40208783011243ea245c00d04022a8456e858f156a1a047e1822f0b1a02e452381e30ad227142a5919b1432122c55485cd096e0da417d854515161dfc53689718a723ac246dc6ed0dee16c435b91bf25491dfe26b958907fa1adc35a85b10f62209414c8d1f11f223dc6348bcf2306207a2a2c00d0172152c8cd856904022b742c78fc30b1a122c25b82fb0a5e3b2c99444b79542286455a84f5148e02e452d84b7190a2a2c7ba8ae1225912de0c582db0d0208bc4e280d32446236c8c38bff126224cc05b84cf09aa0d146368d711c561512245c00d143208045508add0b1e2ad434085690916296c3bb818b1eb629b426b91868917080400680b916d22b743178fc305f60a844b880450436095475143c187b2030c28a423195c60202100c00d03f60b8c118820115690b8e0068051091602e2118c00d03f608c417180db019a12dc7e142e3801a1cbc0864231801a1cbc05c810c83f7003411881fb05e5080657d8201218d07ee00680b90c6a37ec55a8777019a494497891752a3207ecab0853914f908c600683c105c6163c7e1810d046202e431a82fb008a09ea171c00d078228642b4863d15f616545ed8dd51d460b8a31ec00d0c790f6e90b818487830034523877f017228c4075836907b615a44c389c50a96466c9e389131232244448d8c191c562b6c461810d0b1e2bec2ca820117b629f411788cd01e23a8c53681a7155e135c15c8d690b9602f40af89d307821abc831477f801a1dfc2c787fb02191dfe006862b1bf618f656e810c896f06ec25b43db801a0f6c52393a505aa0b445598a1914b618d49ba84f515b9122e31a805087b702e451882ed1565080666f8afb0d3a00340788dfb04a6091c05c8a3115660bb43838ea31226291c5578b9f07b60804245831c87b700345598cdf1bf628c417683da89170d0404093f1076a3b6c55443db801a163c1de8a7d156615a45238cdf1bf628c428280bb017a271404083db14da1c1c48d88c312222b6c48c8e2b2582135c2e58d6925ba057c4e9420181020f840068add156603c409783df00d206ec51882ed0e12244c60c8aaf130e152c8cd81a7276619cc55a820106d225b2171c2e3017629f2171cab3148e0b8c383891115b6244c5cf80eb14fa1dfc27f8a8b114a49cc064911d01c60b244c98087010a070c37086248753071416443a595661c0c4898c0f021a0bcc2f485e7074a122c26484d716b229b41de81a715661c0c48d8c0b12262e7c4fe8987138a06d40d78a310c7a13d41e3959b0b7e13fc80f8781151622943cf803f161a286402083a8961b061c586463d946229b409a83bd0e06246458d8a7d170a152c655852d2146145473185970542030c31e804107e648ba655c54b1e752e1654b858f13652d6626b8a6d026a0ef42b88581152e29f48b3924329ad122e0278ab30e06244c60785e7077a17a448c8e2b06d227f44e281130dda098c24585690ae2160454b8a7d29ae469c0da853105322a2c41285b1237d122e38189191c561bb40898263009e246c461836913fa27142e5817d25ba2d621d2cab30e06244c60785e71236230c48c8e2b05e60da44fe89c5074a014c24584851f7a172c08992dd02c6098c5acc0771056275c14c43a595661c0c4898c0f0bce17a40d389191c562e7c08682f306d227f44c389c5036a06bc0db8a312b1a33143d484d70f4200fc1d28a7d0b7e3e742e184fe961b0bbc07e43a98a6a112c229841500a10e9626b8a6d130e27f43d4886b077a1c0c48c8b1b09ea0f441d183a901560e9450c863d0a760a84731850e8c7b0be40208cab042218c40e18c331551))))) (q (q (q (ReplayFast.packedGroup 6 0x24743cc891115b62bec354863d13fa1d7413789d117e20c4a31ec26f012602443b5834106fa0d744ea44df8d56450a233c52d09bd0c4e23387f513b209bc04780950e0e246463a904b0fea09bc383891918ea246c605831313d2025404888c30b9615a400889cd00de01b4035804d0092012c04d89cb22120ef431e89dd0ad6207c8cd463d93c209bc04780910a4614c428b92a313910c4e4f087f513b209bc0478091012a0c4c21b89dd07e6148c298863d0a551fd63fa89ed002227345b28b5988ce278257dc26f0e0a2e2487649218cde450a3fac92113aa27441378093012a1fd43828341068e24644fe8e2b19da1bd24ffce630ea524861378093012a1c1448c8e2b0dea1aa435991ab13f91fd64e8826f0fe9207e1378093012a1c3448c86b31c591fd677a8c01297518f606489fe88cf16942d7919a862709bc0478095079a119c384427f8ce25762137c2d713a1004600889f504de18f4382426f92322f841374011802209fc4ee80db13ca15aca6c87f5117d09fe49089f904fe27948cd8fa30b1e2d644f490510626446213fc27f13920bac40f427f974a14f457d89d900d601b4025806f0092013400889cb124227e4047809527be275413f9109086e0ef41f98fb90a4e04044e8871b10821db44fe481f95f6023c04889c90b4a2784297881f168e221406490868877023c04889dd09c615ac21d4afb924227e45c789fd26162bea617c76d29e52bee49089f9171e27f43b6919b00d601b4025806f0092013400889cb21da23e46b68c2f15f61112617cfd7174b16944f04b8f83c62e3c5acc06b00da012c0378049009a00444e586b321da23e46b68afb8b9a35cc4e8492180d601b4025806f0092013400889cb012602543fa88f912621bd400f86b313fa466c392856f195255c44ea481fa49244223fac80f04dd1596192959884ff221440a826f93a201ac036804b00de012402680111396024c04782d304dd00462b289f50022007c13f89d5009601bc026806d009201aca0581e3250227a43138543010109fe13f89f50acb1fd4025806f009a01b4024806b0022502c049809512421594382881f0c5224640d38e2b18ea1bdc833910884ff1fd4025806f009a01b4024806b0022502c049809504fe272400f89210c4e2d644f0907715f63fec0d385ff0bf60ef4336910928421bc25accb590ee216bc4fe4b598126023c048809516b21bc44e888f901a650ca5c7d56b13d109fe00882fd04fe007c3fa804b00de0134036804900d60044a0581e30126023c49089150c4e2bec29b926503e92e16722837c97030f642874b598cda19bc33889e913f2189c6fb4afb812602544079542924301bc036806b009a0124025844521d230bc70248c595ba2792350c9fd29b216bcad289e08acb024c04a881f0e0a069c48c85fb1c561a82118c7252335004600889f9012601bc036806b009a012404a804b0462111434086f7046223e440787f521d108c64628231002227e42b28093012a24842fd86a90cda54644f286f315e323dc4ddcbcf1df5248611885650bf65464935866a918b15940f182791faa08c42b2865d0bf508c60f181bf03c6247c11885651f0108c62fb82310cca19a4367923a903f1c145c08ffa8023078c2b2801113d2181634895971376247c11840118aca18144fa881f13aa0b942b2860513ea207c4ea85df03c6024c04a801117c2203c42f88f92b321bdc876831f0cda1aa491987530c3a198c57d8d18903f47ec8a38dd5059e0bf44ee89e527fe2722302c5df03c618f430245658aca1fd616989d08c7b0b844e845658c7a27d431689d900960134035806d00de01242b2844503c6024c048801110262f844078b6d10be23e488483cd13ba207c4fc914713aa53cc3b687f4903f024c04a86810ded1fd61be90ed0eba02e231ec56503c61816382891917c200422b2c62913b2189c4fa82ed13ea024c04780950e1224647158be118ea3fec21c81a7077a1a843004543aa223b6a21ad28b0531080605c810c83f304bca8e411b810211cc46240cd81724e9455940b9817207e4066843504021fec31791a912421c5c7ba82fb0bbe1ddc08d8f3b29ae430c71d4201886a033405c8201154218d429fc1910b35080629f8435019a07e405c85df0a86046c79d820129ae430c2b2812f188a02022a1caa90b9a14fc55a86810a86425ca018e7d1af9150e55a86811552173429f8a8b086a07e4100850f077a179c4688b6d1c4a3d8a29fcaa9086a03340fc80b91eea394c31a8639156a2a8453686810b9a14fc100850f249a108c35490e48a7f02e421a8f750c7229b431a8aa10b9a394c55a868103f2078c4e289fd152e425c73e81b31e0e3b1c35b86b5117a23dc68f849b06d2378c29f449b846e0a6441285ab0f6110d60fc80b903c629f456e8a9724b2126c45282ff0a862aa41068aa1086a046c5d78a6d061a4a5c52d44358a8607e405c849b086a083417f8add14fa3b2caa745438172126c17f81f92351126e50c80b90c0a18bc24d85428c0b07e405c87f50e39150e0fc80b90c6a18e43178aa114da036c6f28a97117e24c47608c1505f62ebc55a453f9b7628620fcc53f0a7a14e429780b9019a07e43898f3b040253cc55a8605247e207a0fcc5430172033429f81f90a5e315c3bb8f3b15e252fa0fcc63d050e150c05c82fb0c5e) (ReplayFast.packedGroup 6 0x537c80189a48acb00b44da826f17ae26542b289988eff02ec64e456584621c7c4c882eb21e2202c56d85648e3f00b44da826f046226c40158027005214dc4cc871f132a0b4c3bf471f8c5e1c7a3bfc1b5264909be01689b50056009c014826f0ee626743bf93d71332265416c8d59181a0b223bfc26f005a26d483b8773133a009c014899103163d7444287db01f60b6c4cc426f846226c44e0826f0a5e14cc4d289a10afe1dfc00689ad209e1c94743477f938226942bf85f32ac909be01689b504de26543bf89ad103e41dc4d0481f938215bc392802d136a18bc11889b10d023c1cab28b95134a01bc7b7477f801a4edc3bb426f805a26d4137899d0ee2271483b89a113821c8411889b10d023d7443e8e6f179e23e439c933b1a4215a44d286a9172a0e16877928284df08c44d889c10d0200b44da8369052e1ddc00689ad1df624cc7158d3b1a3e1aa483e89a0846308c4167802d136a189c0158027070a270476c8995252609bc7f28bc9167e069c7ae8b7303e509be1c289c104de26b43b6877e870b09bc4d683850eff16a44e2438584de26b401689b5070a55c488f938713722e544d084778ce23c1a1c2c90f133209bc4d687250e5e08c4167802d136a189c4ce8ca9064a24244988c410156203c41881a70bf62cc43898385132a3df403789911b96233c8a589a4870b267411882cf0056009c6ac426f805a26d4313800d138a2b74040877f0a8508c601689b50c4e2f341188add135908c601689b50c4e31bc4c88bcd134a009c01495ab113e1f6c05d80f905aa2662016c231005600b413785cd1362272430a86a90ec61acc4e2426fa95a237c40a89c904de52b44e489b111be399446e8b6d070a08c423b89a9103e3ba44d0847713520e141188027005a2f2c80d89a49393237c7328385046226647f682cf05a63af44ca4385937a266416b802b133200a41c248c585ae1596014802b059108c646289bd0aca272411889109393231438389bc918b00ac46289b1139227147388e951382237c3b98e65133a1f544cc49c9918a26c4015802d001a1db44d689c1182a24c46b68c32918b00ac01388c5132a27244e2800d0eda1dc44d689c1133a1c942b782e513de32a24e4c4771352180c0168757139227042d489ad01b614bc0c0852316ea02bc2b485911f865644a3889b8939323144ca802b004e00b43b9899d0d660b9430a8b2b1ab1243e006856f1359231623b89a9118a2714301877f01b616a44d6477f83fe27043908635005214bc5e688db059e26647f6899d1cea20f4192856918321dfa462c477135218d47be899103fe27040138029001a1dc44d6899d0e4a15bc0c58ca905ce50cc498481f859e3fb2350d0270376398a23bc4770c7b16944d645ed8e0e159616b899888ef003421dc5af138909be4d88027132a31344cc423195b63fb204cc6f90e4a1834547409584520204095846900d1024e30e944500462632036c06d1489024648794a50cc9023e2ff83b5167d01be3178e4f1e020d9423b818480db026451e406b86823c02026c5871e8d012e0088015216e00fa024c011002a009c577401196b2023c13789f50022273402482cf05fe272402589f91ca6036c21d89e4809700444e6826f13ea012417f89c9059e02444ea83250aca217442d8831179e0adc65380ab13ba388c2b4873d1fa208c2024c09104de27d400889cd012601bc036806b009a01240258095179a394c2978ecb0c6a27e491289d9088a1d5c340919b15e2347a04ac09113aa023c13789f5002227344ee80db13ca15ac2f689d9012a53644f488bd03fe2f3c4fc8725195117b613789f500223b2c4e64095879a012c0268011012a15ac4368b04812301ac036804b00de0124026826f13ea00444e682fb012227f48cd8feb0ee2111477489d9179627741e6856b09c617b48844091812227e400889cd04de27d417d875704de27d4035806d009601bc024804d011e272c00889cd012639c435989e91c9a3bac4ec86a10fb24752048c26f13ea37542d489e4811f27444f689e1103e27e431e87570022273413789f5011e024457d89d505f623143fd91a913921a8406982d5286622fa462c26f13ea23144f689e10b7218f257dc63d13da278440f89f904de27d400889cd01220d1c56f80d3139216e43fd88c495bf0b445ff49ed8c7a207c4fc87210eae00444e6826f13ea18bc4f689d505f62f344e889dd0afe2b7c35085370a6622fc45e89c913b220c45e7933b0cda55944f492e10bf52b7e13789f5002227344f693b713a927b631e881f13f21c8400889cd04de27d4317809113da27441a382d10aca0c9442e8881106215a42bf877f13b927b64fc826f13ea14dc29789c91ba2277240fc26f13ea207c00889cd0c5e47ec56f89dd13aa27b416889d095bf18f43ab8011139a09bc4fa862f1eea16bc4f049ed903e2d6400889cd04de27d4047806f00da01ac02680910092012c0ff8ecb27ae11144ec89c9079a02ec8848fa701f9207e31e8011139a09bc4fa8093011e024416782ff05f627244ea89d1068e0df442e8e7b1ae22b7c4f08e532722277231ec011139a09bc4fa862f13fa466c31e89f90eda45d438c89c9059e10ec5e48b588c7b466c2b787250c7a275404880950b961fd68e088bc8c7b27f413789f500222f644e6431385f655f2137c26f0e0a)) (q (ReplayFast.packedGroup 6 0x148a350c6370b321a82233c637214e119c350cbdb0d41376603390b88fb3390c3ec8de2810b3e041f0808503b93716367866a810b022404294769b871d0ca0d8ad284b31d4c12c8e629b7712740404db78a624ad26d4c3a10101360e7178184821f043c25e4d6f8b5e02e40068f569a9b22244ca449d88363d92104c3e7094a1274104902699d70f9c7c04c718c56561a5bcc56926412c863b7899396f21d342cb8bb88b3f0f9c7c184808b23060c4fc458d87c6428a24dc5d50e4e1acc24d894123624a2c1338d4d2845126e3598e2b16361bbc12f8d1086071acc48c89111c562e4c94586ee848b007c181417183620cac91540b3826202cc2c78560816704c42cf80b30b1a003405c824502e2021c2b085670ad21644675899300b226ac24d853d033605e41a0801f27c5126e00680b90a2a02ac8b2877f0b5e126a4c9c0e50a7a0404912458d932644b2059c59f048a05c4098858d0ac2264c2b4800d26be14ac06480e11642455c4898911179e2b6c26d8f2501652c865218ab114ae51b4739458d801a05c41228d59273a4d7c09880590ac215a4284cb2109b509160b88131001a0d6c28485612942264c2b4858f0b1a0cc4a4a824518e2064c0b793a90a5635bc1cb8d830ee9365e55582d71481360e00685390e1e2da46c14d6f859e35bc17d85390e2a360e76d93ac9adf4d7c02c84db1262300c3838d5898e30d6c09885610b1a5254a5082450a1200342c780870ace33ac198817924ce0e540808c712751040608481010a2931c638987748a130d6c040813108e615747418fc30452525226dc9ab0e710c0e3568aaa82e305c4040417795c6521496c417187c205dc0b881312942431ca30830282ef04c4a50938d026205dc8638635060731ec30082572a8905de00680b902620d041ad8e8f0ac2431c2b4858f0c4e18cc31a9319291e00bc5ea8d6f284e24fc4958d6d1fa24ec20b8c13129424e34863805102625284181938d218e518428a835b0ac205dc0b891db09b631c428384db0a8d0c0e098835b0ac25284284850d218e01443148d8328c2011c18194289b0704c42b0859101851d1635b95fa824721e44399327035e0154091878081e30cdc07881bd28c23c143a293c3223103c6782874501e13566543941d0b4a00345494d4da89a23da4eccf3d145a0b4c52142e192222b6c17080d713b20e2c4c84d358f0a264268ccf730c6a0562465c8cb14e92c365868a8293fb0b4409f8d7113f934264cc88c499ff1ec4462449b92d62d645444027945239c45134011804e004424d43f580220fd2563c011158d178600885e08917009c008848a99e300447a6447f8022009c23f4cdf8022009c6f64cc7804e00446e2484d80222132662c0112b19329e008802721013276008946888c3009c008846097df009c0088bee990b009c00891ca98f300440138fe898bb004401390be989b009c0088f76988b0044013907e82cb00440138164981b009c0088c5c9813004401391988907009c00884829803009c00893a096bb009c0088b5c97ff00447054be7804e00446044ba58022009c9be4b8f80223d7a5c4c011004e40825bdc0270022360a06bc0270022035a42bc011004e215a4a3c011128d23ce008802711e52dd60138be696e7009c008917a8b47009c00885a296b3009c0088cf092db00444b644878022009c24348fb802223ea019c011004e00ca275c01109d52cfe00891388f6f009c00887b69657009c008900a9633009c63c4afb804e00447e34af18022009c9384aef804e3422576c027002256ca575c0112b5d200601380111001238e00888e2880f009c2034ae580222baa561c011004e36a23e7c0110f9d109e0138011084d27f60138011209927e6013801124bd16fe00880270b7d27d601380111d7d2246008889093e7009c008923c93df00440138cfe827f0044013813e93db009c7e949eb804e004494246c3804e004436149e9804e004489149e58022009c6e149e3802240324f0c0111f15277e0138f9693bb009c00889f287f3009c1fc49d9804e45724eac011004e44c21b9c01106e5274e00889ea905b009c008882c93a3004489449cd804e40424e4c0271f3927160088fac9383009c80b49bd804e3f324dcc02700223fc24dac0270022278a4d8c027002240ca4d6c02713a526a601380112031269601390889343009c0088f4e933b009c00890388f17009c3c5400b804e002a3c4c0270f111e0601387808f0b009c3c24999804e2b924cac02700222b0a4c8c027002237e23d8c011004e1ec2487c02700222dea3d5c02700221eaa03bc027002201da3c6c0110f191eb600887ac80ab004402a47a980221ea246ec01115d923160088cc4910b00444ef477d804e1df240fc02700223bb2409c01116311dfe8378a4c8e3f0044013896b144629345449497147118f638c871b0a6618fa1d2caa9154217341d245ed8c6254aa2b2c381257110ee31485fa84e35204293426f83920754514423184e2493a016c72122bd00ae271856b1961009e015891115b6266401388c5137900ae01385ed137900a629a8522804f009c4d4843b004e26a4006863c804f15944ce871f132200a44ca82f1005a26d41378fe5134208c44d8802b004e4ba44068813181e1dfc68389a48053159438f8991005a26d4137802b004e00a43178bc91332) (q (ReplayFast.packedGroup 6 0x43c37d81ed14e2349c51282e51c1e02ac14b84d7042a05ec21480470a7e0da428e802f1476045c06487230f4a069c2fd808f1d1600d2391c835105e38ac56d91d719ce0b1a29fc2e50522121c05c82970eda2a541b4810f03da29c428e8d270df60c94319870f0e22298426b821502f646040558e0e842b42d42e541ed890e02e4087802f0a7e07b410a453f8c6a01bc29f4215941a0a4424380b90eda2a545128043162212f442e885f14c2203c7378e2b09ae2ff20f6c10f0522121c05c876d0df22a54192892f144a0a5c9c786270c662a3c5308a3b063207343548013122d043e148848701721db454a832514760b4410a8a0d03da29fc29b820d144a0a5c3918be3126224dc4188799261e0dfc055817b021d1c8e14884870172085450681ed14fe14dc1068a25052e28ec168876d152a0c944b78a711a4e32a462089090ac624c44998937034e06a40d880ab017a02d41a183451d0238ac3cc89a906fe05ec78691810cda1c442fd410f8a6e08340878fb92296011c1f080312aad07b63918291090e02e43b68a95064a28ec3e4893110621e940d38e8106d226745388d51077a17fc30086350c4e07b44c0499d8522121c05c876d152a0c9451d87c9126220c43d281a7126638ac10a8a0d125e42f45128a610ac6339c8eb47238f9224c44188215141a28ec148848701721db454a896f0b06349c2bf8585125e28944a687228f9308545068291090e02e43b68a95064a1cf42b48e371a4d1c8e3c687c905a20c944188d7118d24c3c3d28cd5017e06a400380a30f6d085651d8291090e02e43b68a95064a25bc075818b0e4629fc81b8adf0686085439e8bf7175a160c46e899c842b121c05c818b05a20a443b68a95064a24c449b8e7b106235c43cc80fb0f4a0b24588837f006e069c0e18a25050e18d410a4723890e02e4148876d152a28ec6e88a7105a20c94297872311862f8c4988831261e1e9405581a70a2642f42b48de314c12f8e29783252a3e1cf2391c2d1064a24d441b873d205a4c3a243c723090d210616c8a3a8e470da43918a9512de1aa43598a8f0c4e187c0e18a3b202a120a243c487144a1c8c54a87571cfa0da451d901519e903460688a3a890f18d43ab84871efa3cea243c4870e462a544b794c316b228ea243c92f0e462a543ab8e7d141a28ec16d8369202a25bc2438a7f0a5e4f0460047239e7207fc51288410e462a3a420cf3903fe55fa391c84114750a463808291149e0d6c05c8a3b068e2f8c65c8a8f19f21c8c64986b303fe1d7c81b8fb499f30d6c05c8291149e2a5473e8cb9151e28ec5f18a0d068e1acc995875e99730d6c05c8f370c4e2f8c5068291149e0d6c05c8a3b068e3f5c5308cb91db218145128a910e6225048d84cb98522189c5e48a7117c628345278dd115292f8e1488cb917c62a3a65cd5c105220d6c05c8a3b1927293c4208a2497c72f8c5b7435b96622a3c649835b1475324e1488a4f1662324c506818b0ece0d0453f8a3b206e2b7c67c8a9524fe29c2649c93b15222a3c2ea8291149e57048008a2514c238ec51d4be38a6e4f921adc93b003e2a442ea8291149e3f5c5308319144a18d40ff8bc906b62a525e1c76313ef344c36a91de92771d8c3b386d306ca360a450ca91003e19c4690435ba55a29c2148cdef0e022284ab589f71ea628ec38088a1144a2834175835b151e0734148822714c227dcacf8b4709ae0ef449d435b8e020d6a4fbc9f706b62a3a4fbca9313ee3ab479d49f79526228408a8d271cfa2a544dbca6114e2289451d82d3039a180c05c8a0d29862f8c4db803922de350453f80c9065a14ac6e683f313ee2a4435e85d526a2456426889b493ef00d40408769882e51021adca930522189c4fb88a10c4e14a480942498cde555208aca932982323c8b680b90cda129465c8341147609240178a91236224fc4a08d711c5604547c88a60822b2a4c9228a0d05aa3b8c53f8f091fca0452124d16d191e129465c835906b6061451d83410cda0cd43b29147040a1a6454686c502a628941248d8505fa07745478ff90d9e3ec2391ca3b152600bc52782d112de1bec37c8765151a379ca79856914e21b1451281b5052e3e7c5068723063e0c84191874d0cda17a446488d3181e2b6c3cc88f7199e25744d28cb28e470a5c0da82d10df235ac7b38a6101723f3c3918a8e8ecb324c68c46a38e5e38c473e86a3063a08ac8fa81848d471c9418f87411262300c382824b85ae28ea0cbc3bb0101041e3b78107185a545c3b341078eca1dbc3a7874d06ba041a0bac24b02e9041e3b7950f001a2a4c555872b0ad212940838a9d17b6166453c84e3154a175452180611d39041e5558aa50d56175433685df1d261a8c0838a430ed2065c17c8a2d178636223b4d4f90ed105d6006949502ea04ca3b2c76f0e9e1d34102835d22fa19743b24e9d980e28b417c8a149d131dbc743c35d2319075e4c88b7d03ad3a0e5dc93309cff21a44ca4e7785f63faa73ac55f1e7539ce82a8e6b90ea2642733c07f0309393e02a886e8cef23e46b686769c8f128487c912c9c8b388c05594b7168d38ee00f83189c6f14f49974e2f910e2312716c6a90d662b6405c4e178f5a23ac3474e0b9c8e4e7a6fdc66f14a137e61148e629bef3aec72984bd021e010a682caf30eda34143b14ded8312060c57d4de58a5a) (ReplayFast.packedGroup 6 0x2a3c2e683f5149e0604538807d0ad2078c4b7863914c20f3426b85810afa121c3b680b90d664a9c336868517fe1d4c56187a9063e31b44188e6f1ada1e845a78d3908723a540ce83f70076168e7c78998890f0f9401a8a8d030229c403e85691da2379c54843f587ca1b7403e43e58302349c03e4181830228343fd8a8f006a2a341f280b90b5e39c453f8e5315290f960c08a0d006a2a343fd8a8f0b9a0bfc24395c300fa15a43b68a950d020f9466c8d2114fe23e4660928287cb06045068035151a570c3b68a950d0201f42c285830ee2293c17f848709ae1fec54795e50ad2078c4b786a9003e1adc35a838514fe0ff42d887b113f21e7468f803b2a81089e3d08990835700d4546866d0d021d2c54a4181806a2a340c08da714c206ac54785cd01d601f42b481e312de28ec26b81ed14fe0fd411388c911ea20bc3e8887b296238941de90a505aa486c15c81870bca3312113c18b14760b542e680eb12de269c1fa88c910b21f4499394b10b5a228c3c380fb0b6201220d5c1811b4e2984075807d0c5e315c5eb8bc9059e293c51d8a7f206e16bc05c806f006a2a3454885cf0316007c3378d2111f231b473d8d710cf652c43c380fb19aa445c0d541ed9c364a0a0c0c227151e060453f81ed006a2a34075807d12de16bc05c876d00de2a540178a9113563f742c185851b5e173c49881b7035e1f9c57788c4844f060453f807d006a2a342d780b90eda1dc454a8a4f0b06161419282e7031629fc075896f147640dc56f8343068a089c42e88f906fe0a544fc89a50d6a43f2113cc6d1cf64c9c07d81ab8b5a01220c0c07d0ad2394c29792831c462a541de80ab03022a3c01a8a8d0d0239c469680b911a61dc441c8a4f05ce4c3a0c0c96f235228ec16782fb149e2d6498780b9106201bc498802f1fb901f60c0862f151e06ac538807d1b4e29841f28a4f05f62f2c53f85af044e02e420fd4c115290f960d58a7100fa570c5068da714c206043178a8f006a0b9c6f1818b117e39ec20f8a7f0b5e0f9405c441fab8614bc92b8e471c890f966f188c70f3222fc6b68035151a382411386a9003e2a5456c94f10682480a0c0c1ab14e201f46d38a61006a2a34ae18a0d03c625bc5e4871914fe0b3c17d8a4f147640dc2d78de3017222fc6368d7111f63b8c66a911705922a3c1a0918d0b462a4433792b680fb06ac538807d152a394c3b683e480fb06ac538841f151e18bc03e8a4f05f61dc45e68f3a80fb06ac5388035083e2a3c3178181126e1e6449988e70ff6283454686810e5e0da419282e703161ddc57a837f00de0a3c14a8a91003e28ec03e85cf1bb62ce41a281af044620742598076883f00d45468681035629c4380896f1ce202e43b88a4f064a488c4988933126e2f3c63688311ada38ac3cc9327246234b43a281af077a107c5308d4f090e2d7c1678a0d14764c3c88a8af5016e2e941a28f551329107e01a8a8d0d021cbc4b78e431a42107c54886a914fe4a0c1ff8dd92a6e14fe24b8662890f1c045308d4f1d61107e2e6868115e249ec70481830312237423043ff8a5e4a0c189c99f0b41089e01a8a8d0b5e02e42e686811a7e33620d5c1ab152a089c5068035151a1a041898a8f07fe107a189c227141a18bc1898f7d14fd0c4e1138a0d0626107eaf28a60862706ac54a84f5006a2a348d78ddd00de00ba0d5c227141a579453083130eda1dcc05c8a4f03562a3c9eb8f3a835700d454691b709ae25bc2e688990d6629fc95385370d062b0c73781aa8627089c50695e514c200d454691751f322a3c44c8a7e85233a143af4227817600d4546829114c23f645cf88bd044e378c5274227806a2a3405d829114c23f6444d8b0b022a2a541138e3d0c5e2a3a08ac7010ee60452148c63905222a5420f8291152a02ec01a8a8d149e0b9c1898895113e2e7c56d87db10721e6445e9211090e29fc51d82e70176486c771836d119d121e52782e712de514c2da818b1476405445185cb00422692189ca4f05ce0a4454a8429017600d454681e312de32fc27f8a7f0df6514c213818b202a217445f893f0b9639643af42918c7202ec1138cbf09fe29fc37d8ecb059e0bec6a08325149d089e7408931030300d454686811aa6488c05c8313149d00d601a8a4f090e18d414887730302349c5388a950ee239f405c896f044e3df450694c314760b546a0832d065654c4498893f0b6a02a42d988c50f6214761a690ea890f121cabf8226890f06045388291006a293c3b98a950ee255ac5308a8f255a2a4426b8d271cfa02e43598ef90cda089c4db80812886114e1dc8768844f0a4401a81ed949e1dc479d4181852200d452787730ee207b438782270302113e313808117360f8478a81571f72567a0c0c291006a293c3b9877103022a540f68627044e2a3c53080b9152219dc45041ed852200d4527877103da14bc11343e594fe07be2d780b883db00d4527811791b64e3a087d0c70bf2114c0878c950d49043e2fc8453089e1a4c83a40358522121c05c876d152a0da4087802f03da29c428e80350c6a01bc7be82a314fe07bc8b24035890e02e4087802f144a14fc08b8a6107ca00d42a1c6cd28fa077471a4117944a14fc148848701721db454a8369021e07b4538851d005e10a408b853714fe0fac51d8543006a07ba08bc291090e02e43b68a95064a)))) (q (q (ReplayFast.packedGroup 6 0x130e05c85af1e761cbc3b4932d0ad21c7c54189550d66130a38fc62f0e3d1da679d80b90b5e27c42618b692ab1130e05c87210b5e18d4a8944258efe003401a85a516622a0c3b3876306ca1aa451c8d830da62a143388f0714be18cc31c8a8118ca288a1d9cb311e7507e62128d21143d046e26b8d21284210e2028d14700a20cd40fc811b0b522a4a08dd14715763d641d98051066a07e4381891b1186046c73182290e8624647158b1b0b5229845478a0d12de1da426b86b305de16d437a8033050e2a3412c84c30376190208dc3350e06246471581f91576451c990866d02360a120fcc58f03f253da3b4c3352642358c2b48a61141a135c87a411b8b5201461d98abb228e28640288a97023619b434883a48237451c55d8ab3155229b46f4891b1186246458d8c751c560bbc26b8987264215a473185970b4e172c11782290b56061c08d86411462130c7df8aa1074a0f2c019872391ba27d208dc22f15662aa46f489191636244c60c8c0f130e3a0c0d381bb11e22a841d285cd24121a0c4714051a28e2aec02884c3074a19b408d43b39576451c38c83b3156629b45548a8b0e06246463a8e250b4a0ef454b916701822b4c08d43b38e324d14a6e86b31576451c2d78a870e0616a448c8a7f1c56163c1d98d20898b0fa496644219cb6108426286628e333d642988dc30e32398c2cb858f107e396c29147199eb2370c55d91472641105e20b8eb88dbb03042d644c39576451c34895970bf20fa41f08bb915fe130c82882471cc517ce550926d155d0bb61768b528b5b0be456445a397020202243c5cd084f1a046be416d95122a044aa8c1523e104760b681730239107e735840487ef06bc0f383f5801621ba0dfc72b0d563b54a8d86ef16ae079a08ac217049a086203ec461227900d601a8a8d00fa28940df8a4f022a2a441f2c01f250104560688115152a1db4a798115152a03443b683e5160204d43a6866d14e201f451281bf149e0a5c01a8a8d12de06d417283f5064228ec1fb8c6d101e20c486d8fe7286a21321fbc115152a03443b683e5160206fc5278035151a01f451282970e9a19b40da82e507ea28ec190813512de217447c8ccf1a7632cc4d286b71ca22a3a1f2c07d144a06fc527829701a2045454a876d006a2a3418f83e50cda06d417283f59066217447c8d9487cb00d454680d1022a2a543b68f711652395c54785cd063e06fc527807d144a06d451d82e5052e22b48bf83411c5906fe0688115083d0596a28874c822b0594068811500fa289401a8a8d1b3e1b34547882d147504560df885d00fa28945278035151a1a040df88f919660a5c1f285c9022a1cd4420837e87cb293c01a8a8d0d0224c491141bf949e00d4546807d2276289208ac07d144a00d408a8a8c82cb007c548802f006a2a3434080d10e5e01f45128e050f2609244648b0b0ee2298459a89331d423b845fa84db043a0d7418f85391ea615a4980831c81a302e403e8a25006a2a3416d8a7101a200bc73e9147149e059454793491475059601794f3228e01f401a81651cc61d0c3a381be86cf160c2c28cfe822b4f6c52740d1817200d454680d1152a39c4547807d102201f45128035151a02e40688a9505b629c44b78a6109ae04540408367141a2fbc01c8b6d086e3efc1f983bd032e11a41ff8f3a86cf02e401a8a8d152a39c454782db14e214f42d7944b14fd0a9e35c8994822b00d45468681152222842d785cf11ee3b1c53f40d1822a28ec03e80b9144a293c16c80d1006a2a341a392cb15220a5c16d8a7106ce398c34c83e506ee0c7c0dfc229242e0a9c0df825887cb0d1c42c8b93193e1d7a1b3c0b905b629c42d78a7f25064f3c89642db81720b6c1f28035151a15a403e8a3b144a06d41698115149e405414b8f67063e1d4c33685c50b860d9c1be4165806a01f451d8a25151a25bc37c8115149e40540da82d3052e3d9c18f83210ea619b42f488c911a6303c56d879911ee16cc4ae816487cb02e416d803500fa1cbc51d8a8d144a25bc1f286f90df6045452781b505a63e7c8c78297036a3d9c191832105a622741e7884d101a202c5cf8adb203e41ac5b943e581720b6c03e8a3b144a0b4c08a901501a20f9451d807d144a0b4c01a8a8d036a13d44c491111856402429b940087cb28ec03e8a2505a602e416d8035151a045406881b51f3e3cec7788a0c85b73cec05c8a9509ea17cc6938035151a39c4ab28a6120ee2a3a0d5c3cd2371060619189a480fb060405c807d14c20fdc2d7907714fd06061f2807d14c2579450683f5149e06042438a7080fb0f941fb818114e201f42b48035151a0b6c3b6806f03562a4400f958485b70fd452783f70c5e3cec7be8a0d031602e40c08a7100fa15f42c08035151a25bc51d901505b616cc2da89f9170a31321fbca8f07ea293c1f2818114e20fdc53095e5141a109c243c75728a629fc7fe8a3a884f2984af28a0d07ea293c0c08a7103c600d4546896f084e23444698bb1181620e44f94427817206045388a612bca28341fa8a4f00fa00d454681e312de1acc2be8427264e170c56143f787ea293c1f2818114e201f42be85810b5a00d45468a8f0b9a15a44b784d7090e1db405c85af0d6629fc9538f7d0cda1a145ff8a0d0ea62b0c18f8c6d106239bc6b68b4f1a723a540ce83f70b4516b61f28035151a) (ReplayFast.packedGroup 6 0x14bc1788a6b010a2ad452c87770e2e2dbc31a8aa7262e28bc8eb8677155a3ffc040951902323cba178c08505d63f5c299877711b655aa175c08500b10b961808d78810b02146e386bc8527235c47b8c351de63d543c0907a84bb17346df87e52256235c47b88e71de606fa0f9c41522590216535800d006a02141788a9f03e6180c12e87710d7a55c49c282931a4e29ec2718ca085272f2c5e482fb0c7d09760069579001a021417882eb14b207cc3018a6b142e135c149825d0dda23fc4618de30ad207b212ec52f270a097436986d5030a314c92b425da70a00341c2825d0a5e0b92175cd2714f6503462391fe8527007c354852f070a0a4c172c4a124ad0a4e00f86a9001a097687783fe83e700340f982931c6107ce0f98aa70a5229ac04282f1153e285c26b800d006a097452c8293155a007c9c286ed05b323dc47f8751118642444c5429383e615a45538529010a0bc400686cd21de4a0cabc425d8ee209747288aac84bb2f6454f84d70c8a007c12e82931675097654f8bd9145e09744c582939f66239212ec66f001a00d42b88569142e260c70288d1181e2db447b8fbf0de20ef4149825d250631742d88a8883e72a9c535808505e207cc00f938519a22a9c2948085001a00d4460940d0ee2367cabb8bc90c3244b20f9c08505e2285c53586cd03e623046cf940c83e701bc5178039153e135c5f08c75086e0fcc91381c3145e515c17581f2810b003401a808514b21dc47569576810b29ac00680351306021455382e51a4e29ec27182d906262a7c8ff8ca1236e2e7c34188bd194d0c4e16c86a906260214006803505ca16945448495098e199433193bb13090b660428aa714d6003401a82e514f61694544853709c6349c26b87d1092a28bc0238a4523ae0b640e68eee8fa329ac54f91ff203a32848db889b0d0638ac8eb886c862702145538a6b05ca29ec556801f0baa3b443e88a9e85cb0034abc8085154e0b9455685d5003e29ac26b83130fa31254517831914890c4e556801f270a1bb447c8d6d12a644b2172c08505ca0c4c3c9c79321de314c9ec4793801a0ffc9418067092e54dc33193590da61c560c280e1168d0c4e172853d010a0034263808107c22e6c6ec8afc85cb0034abb8034810b29ac26b800d0a521fec042853d145e2a7ca2b8d57155a1b3487782e5196619b472b850f001a125c18942e585ca23e44078c4f03865544abc452994d629ec2948a2f092a01bc54f8aad003e5262294ca6b14f6003469384d703c614a454f91ff203a226c5858c750f2210c455683f3244e4a6c7804529801a00d42d28a8903c6189c29442f1892a28bc535800d142e461452c8d8b05e2189c0428d2726a50bc61788a6b09ae003401a8aa7186216942b48d271512391494187d7077a507a042c627061612540429196892b18d435e8f7d142e125453d800d1a4e39dc01a95ab173e22f4a0646bd801a55e224ac00d2af218d42978b8d2b29110620c92ba85372ac45558aa50baa1aac6ed427b84f648048c2809284f7024c13d91851e7509ee049829b05f60ca45b48635124e24bc022827b1f86125466e429b801a02e4194844129de0a6c9a64441884a00348b28093065202e43b493450d7a0734220934d01020f847c0879305fa1c5492b4793801a02e41948769084a4d1435e9165039a11049a6808107c2175407f853d0c1e235c5e78ec5234d11062ea917122910ca604995711e7602e419495191bad0ca69a687571e762b74a5f8229295202042398dc51a46110214dce71268a1a043ab8f3b0ed20a6c2128e0511922c2c59a89332b4250dc6a940938652024c2d2803486531dfc194842501260a5c01a87250e5e42343c986a9064a0b946548933126e38ac3cc8c608f271cbc049908d1e760ca421280350e4a4c343bf445990322652087c3e70a72043a1bdc6710e4a23944988ed50a9e1ce2194c093006a169404980350e4a1dfc397908d065232a44988831100a4592194c0930f263d5c31a8459034e1f243b48671012611643c98f570c6a069c3e48769003e00d42d385ab09861c943bf8fdd12d6078c3928933126e38ac47387991daa546c0cf8e4308ae08cc52f81b92bca1fe43ff8a0b0f621eb40c5828f04ce0ca41bd47c9854617ea3c9c4590986024c01a87250efe17343408acf064a24c4499951518da38ac9188c3f25ba06bc2d5899113be1f9a22cc0931e7645940378769003e18bc30181e3006a1c943bf8671064a3f744988933106235c447382d1100a4c3c5b884591316193c3298e130bb6177411982c90372027c4cc87f888b3069c3b48093003e00d43bf872f08b2153c22d88e10b9e17747ab85ff0bf6372c2518069045e06e43fc8999013e275238fc0b5017a3422049c0930e5e5332261c71f1505109638f8a2285531e2c8544093898610943bf872f0f26003456e80b90e2e14e4a6e82a90ed252fc033932d0ad2141c863934d1ce2354c9a28933012638ac3548d2085531e4c00680b922ca1ab415447939e7634fc59887670ec60d948b28d830da61da401a87250e3e15bc2d58a830baa1f2438b8793131235f23e4ca83150231944f28f07144629bc6d38a5e8f27563c81587d914bd1da638f8a84898719b433884c30e3f16bc2d280b9001a00d2261ca851bae24ec79d4425884a3cec05c85af098619b43388dd71509)) (q (ReplayFast.packedGroup 6 0x57941678a050f6a16946be8a4d13be0ffc23e87a8832306440368a4b0a5e09ea0c8c27b01be296c0c887c888430b3c1698eeb14390646006803500da292c1f38a49032229545ca847683230fa41f083e7001a0644210949c8f9301b4525800d0e5e143c1ff8dd91581037e397806d14961d5c39093070eee16bc526852f179218d43e4850f0ad20c4c06f47c98e5e4c1c036938d14951b7e1a384828cef02ec50944ab8f0a222a011d5830045125604f82c6890f06d4a1a442d803e518c26d44278036005c28142db88be0492036c2db230a12ac213827b05b6003401a806d085a03ac29b820d090e125416882d31439125628c872509c615fc24a8ca9175a4ee40548a4912be287446e84d70fd619dc27e84ff077e1c7c2ec8ecd2a4919de0e68895173e2b6c45e8b030592172c0b3818c892b1c94271857f126224cc74088311ae21f9c7158b710bae176424a8a49143a4bfca71871f09fd1256392857f121202d43e8442d80da12ac21382db001a00d439284e30afe13d438094df092a409421689311d0220c43f386772b56506427e95b1203e20142eb8635140e0f245c48a00885b13d439284e30afe32a45d6873914922814a0c866d0d0e135c60388a91136069c2f08c7520ba1802036c4ab084e09ec03682db001a00d439284e30afe13d43198e4d059e10b418081e3092a19dc4988ca9175a1ce44af8a05180e22a434385e08cef01b416d800d006a1c94271857f09ea3a0441887e72b56506440285d5034e1f245094495898e30e4a81442d8c66003401a87252ada125400f867714664fdc2164677a37632a41928931126631043f38e2b034e17542fd8a2b0cda34ea255c42704f601b416d800d006a1c943ab857f147e25dc33b8a5319520c9416889091ba224cc49b8c41017a284471587990a6e083451494090ac60a5c0d881830686269425584951546007c33886f28957294c51482970afe29942558d870b4e23ca33bc27b00da0b6c006803509c61cbc88f957124ba3a044988c58890f256c213827b00da0b6c00680350e4a138c2bf8c83098e28cc29b8931126624d4192820d1d0220c471588c31abe286c15a93f5052e06c45208495146a40d497f8ca71a3d109e16d800d006a01b413d8519084e1dc433b872509c615fc36f8a3f12ee294c60a8681090e0b444848dd11262310405e80b518da35c40db8c450e1d1b7e16d800d006a01b413d8519084e1dc436f86778e4a138c2bf8a9912e628f4528867705a224246e88931016a35c43f385d70bb21f463c0870f8f96169c2d58619932a037488b442784f60b6c00680350c321c3c3ec842714c64ab454d95711f321f423ecc70f1e1209ea3e8d39514a11c3e30c82db001a00d439284e30dbe28f4513806117862a6a36fc2db001a00d4213c4e30afe173439284268c3301b416d800d006a1c94271857f15323054ab28681126229946be8e8126864974ab894ed289e294a0ccce4f07a501b613d819905b6003401a872509c601b403786df135641dc5ec857f0e5e3a4430c84fd285a4e52378c18913f11b7e03682db1cee01bc3178199001a00d4271857f09ea1cbc6a2808108360eec1de852b09fa032444f8e810fb624c4958947280db0b6c03685438ee22cc2036c2db20ee003401a806d003e1b7c313854280db0b6c0cc90770c06003401a87570de2189c322872f064e13d439284e30afe186403687d9126224cc49b8e811c561e6427e87d10b4e16ac47988a3031634c2378c2db0d9a1c3c780454385b6150c16d819920ee007c378800d006a20bc8fc857f08ee4b1c509933f145520be524847714a91b7e392857f1356136c4998e2b03f1066636f95e50dbe0b6c31681990ed61b5c36c81851db620a6207807e8dbf066416d800d006a1c942bf882f0ee220a478086de90530b6c0cc8f011082007c16d882f0ee2003401a872509ea217c13d8c6f21be20a242fc2db0db209ec29b92b4905f06643b382da83330b6c3788761033218b4af2870e8333066441788419efa09ea417c19905b61bc43b0870e905326ac78391f68e1f4a6c30f419985b61bc43b8800d006a1c942bf872f0c4e18bc388870f008e50a436f947d030a20a419d8199256a4a62414ce5708de02023ecc57f0ced1f460fc868114c6475c51346df8c5e189c00f84db1d561b7a378cb3105b51b7e31389ab03f1121e39283252726121c52946bd94a206cc52946778e4a4f2477d46198afe2944ab28a4885b713d416d85b18b5202e2050c0a118410b6e56e82da8a5303940bc44c7995228ca24ac00d165d0e1656e803485e3281c5048a0f282215acaad419b82a2066a175c895105e3de2042c08505e1045e35d81c919e50216175852f0dbe02141c2811718c62ad21c2c117010a2ad41c28c1d0a7212546d38639250d12560428ab5022e0e1460e8539153e2a9c98b8a2f148a113e2e68bf91ae50e16042842900b214bc9948085070a3ffa211c82905310e161c28b8d2bca29ac3fd8117010a2a9c02c8a9f262e14f45b484231d9a30d2211caa70b9a235c6b68c0f11f2108c690866d1e5e02021c2ca2f0a7a045c54f8085156a29141c28aa7039a2fe474a4385810a3bc402c411785d6045c178c0852441045e29782f1022e189c042852f05e202041f0925705fa0c4c07f8ffe862702041f086270a5e113ca8c8f2e85e3) (q (ReplayFast.packedGroup 6 0x3dd451b806d148a07fc51e80bb02b228d426b83cd1132308a0acd07701a303448b282750ad2056401e8e5303da05642978a45007a25c431c86bd001a06cc81183e704120ffa13ac27501a3459417d81590a5e03445e6427584ea29140ac827b0a5e0bfc51a8a3304ea2914016803d1406368426342ff946600b40ac803d12e20b3c35e832503663504055903e84eb0564729916482b328dc06d806d147629140ac8a350b52514c8b24159946e036c51d927d02b228cc271803d1406378c45f8e812a05056651b806d01b649f45228a3b09c628fc17d827523f628f431c8159146a3284ab8918a82b3291c09c85af1ca628e2068c63505f639e45d78d2e807b0bfc519803d01a213e452388211985034601e82ff1466056427c8a4706b61c4429e8baf1a5e16bc51c831302b20d6c388803d05fe28cc27c853d175e34bc4938a35148e291452080ff1fc6034217fc36902b20d6c388803d05fe18d44b88a3d089229143b68e53285d0bfe0ac835b0e2200f429e82ff124e245451f83850eda451401a83af29ad0e1651a84d71abe286c1b4895b148a1ddc0168325001a28ec2b78ca9126624dc7158799206a538c6598d99105e1a1c0c488dc85ff286c1ad8a3d05fe21b4522435b807a14f444e871c85ff286c0ac8a3d05c61db4523803d05fe18fc5d088211c5228ea17fc1590e22286c51e876d148e00f429e894b147e1acc19f866d228a3bfc01a4159807a3d4cae18a331436056451a9001147a0b8c43694f314890b8e1f28a4082b300f47a9853d2b86286c519871702b229141718627147a355ca798a4085c710a493f863e82b310a401e853d2b86286c7a98a330e2e1cbc0ac8a3f05fe4fd452082e30eae16bc1898a3885c700b450d8a33148e0b8c1ad856f1952158c49983411c56363c81a42ff82b210a401e853d0e2e570c31f4159805a00f429e95c314363d4c51987170c4e4f6c51e403d807a0564308871a838f16941c24159946e01b4522876d118d04e652380db1cd100f651b806d148a256c16782fd05fe28cc50d829715ba28ec93e84e3118e1db401e8a3d2002056451a801f10f640d431388f9147e3a04407901f09fa56c42d585a707920efc5c4888503e100f62ef8a3700da2914463876d05fe00f443d93ef0c7d00f651b806d148a0bfc50d81b5118e1db456e8a3b09c649f417e8a33052e0b3c075895b08523f3c51f85cd038e04e42f588d111a6303c5d8881511ee1d8c28181f70d5202f401e86ef1f7a1e7c34288dc827306d414b83c7079e23ec406885b03ee00f43ce87a11332453405a8835106e2c2c99387a902720624191814691f70f3c1e38c0f17664c9c38f41c78b9a06d40e38c4f101a303c60c8097812e17a2463cadd1141227617f8a1b05fa28cc44e8a45005a4f6c9c78a3c913b231c2c7889c918f14f4a6388a19cd2291a44ed32d1f45226656e927c90f71c5c29e86118a6e28e456e85a5147511262ef8a35146601b451b872f0d021124697800d147615bc60a8f07126a007c46185a51bc628e43c98a02889328d43408a3300da28dc016895b089200d400686111406062c43d8a1b0c5e3dd45668a39179e2bc243dc4d71a0e23fc659461180da28dc01687fb2a8d112626b8681146601b451b872f0ade30547838933126a007c71588c31966378c2d28a1b140640ac17f806f244906ce0368a37036607cc8b241b3801a28ec51e806d146e305449b87991266239c71589311ada31b43408539085228cc501818b005a28fc3a281b30b9a34b41de887b143618e4a6f8325248e06bc1a081bf14821dac35486d50da61ecc0c284c9099e057422481d707e6184243dca3310db00b49ed4401956229142008a1690bf29e427188fc833328940068a308003001c0008198909b2d6c4ef44ad8c0611844ca86ed095a0262420c91d0f32244456d834502be0de2417c6e708c205861bb816106fd1fd68e387a8802b005400c81f68ecb0b744898c19056e24743cc891115b647448da8af50f52027c83845c98b920dfc0a28b748567130c53a806d154e1db4075826f1f3214dc31e8a29147e531c167863f08520acc42e88f91a7e294c14b8a7500da2a9c3b68d3b0cda1d3418f920d06ed0ace5148a99036a294c4bb8c6d101e20c486d87a5129a3f14426426f94a600345478977056629d4a15806d0ad62a9c3b68765003e1fd450895c1097e28a4532829723ae23e4740880f106213fc27e85ab0b4e28fc05a80bd07920efc16889e11712265413781f08feb01b40068aa70eda1d9400f8a8f0ad6130c7eb81ff14ca28a4a488de28567294c1598a112a1600345478aa70ade1fd2159ca53001a2a3c3ab892f14520a5ca858aa705661c942b78ca90ac629944998d871c56475c2d385ab04da23ca3facaa7031601b453a87f50b96378c13d8f6d14ca14bc73047f5801a2a3c39287f4900b014c2d38fbd0d0613542b681130b96098c2d5818b0fd70a643edc07710551f665538cb71df51f265cf86fd26e213f427f83a707921c7c2ee85d915451af605c806d0f921af470e827a8f93036c98846bd9b8e09ea33ec1bb204d06462c1867c81bf294c39780df14b6003401a94b90e4a064452886bd182a17343408ca5036e06bc0da893112660ef450e88311c561f245248f071a3e1adc35a80108f9300d4392872f297201b4525895f12e2) (ReplayFast.packedGroup 6 0x38bc22e43e586b24aa2125c03504962a4a1d7c0350e0e2a4a1cfc1af13850e161a2899486b71dec8c6433fa56e0b12193d2b703b1048619281208557269402494b10b9504862e680351526048412589c2824339c454b8a4f06ba00d454985cd1b6a0cac196896f05560ac43828913123224747158b1b23da3d5409086f71a3e12143d4886b1b520f42090cc0f13ae0a645728825104e49eca5887b1188a22440ae86fb0d4604840b487ae86271bbc8568ae48617173454682ff8c6e3982175ce110efa183c306819d13a61e0466a91ea85cb00d4780863a85c71bd4377823f0912237213cc7890fdd07f62ec878483f7075c3148a7d03fa07ec75a827883f707ec20a933884f3291c50c8a8b01a602ec05c8ab325f60bac56d8c6704f107f60eb8a1901722acc97d8a97114a07f213cc2c9158a147a0fec1d714fa02e4559856b1ac907b6036808483af020431483e703ae17fc20781ed03fa026a13acc492b0611e2135cf3b1f8626ca104c279045907b61f38629187a113462484bb2b75075e3148cea82b316d42d98c0c811b08ac0c2402d811a00b209cc077254103d63588994805b28d40168a41001a28ec01e8a4312b603d450184d702b228cc8aa818b0e1a246448d891d1c56230c3cc8db90ae215b42d385ab15f627e409c4159807a290c0068a3b02b2291493c876f147e1aac38189191c563484336899282b315bc6f941118ede49fa016c02d01eb14c48b2402d805a280c0888a3f011a03d451a413999ce0df207ac139001a28ec2d585a7147a00f452184f512b6135c0ac8abb148a15bc38189131232246c5e78c1918ea2c6c4618efb0b961a2434381870f5a015446287ff10de1ec462d81d101ea06ce07981ab83720ae20acc4d70b56169c01e8a4312b628cc8aa818b0e1a246c48e88c30f3236e42b4856f0ae215b452289f924aa414209cc03d1486003451d85cd0e06244c48d8bcf1186135c60a8a45157628cc6dc85510a9a20ea088c00d1476044473685a514710446501802d1436003451d803d1486256c51a854709ae04443158a3d0e06244c48c891b123a2f3c71588c30f3230544028a45157628cc8aa818b1b7215c42d385ab1e0227e472441118d9a1874aa5841d021f2c4c0c240dba71a2c5a068c5cd186609ac0eb402d805a28f40068a3b007a290c068866d0d220e7c52240d1805a28f40468a35007a290c0f184d722ca14c45018f2d00721c3448c8c751f7e10dc1de83f30bf2180432081a70d9a18940e18bbe805b00b4046c52d22c900b601e8a4303c600b455d8f3f14661c1448d800d147628d42d28a391a0e14c4501402d807a290c0068a3b148a00b4021c56f112d00f601e8a450086043c523800d1476023451f8a3d01a226fc50d403d821e291c3b680db022214e438d80d1007a53041804111821e291c3b6800d1476010c06d808d01a218fc2d28bc91471043e3ab88a1011a28fc0878a450d66010c51e80db01a2286c01e8dd50b1e28cc088853929ae0c0419f871d0cda0462088c0db011a00f4088410f808602349208a3e8087010c5238cc3011a036c01e88a71d75010e06d8043114e28d2021c04301a2286c0468a3f148a003451d856f005a00f450184d7186228ccab8801f21cd010e06d808d007a034402184bd021e003451d85a51bee28e2087c03d01b60234087811183da4592087ca4701b6163c73440db811a04e451b806d148a036ca608a3281b7043c51b803d140601b4522808d01b649f451f80d1143630c451a8633020a531c2999164821f28f451b808d01b649f451d84e301a2286c01e810f1482540c5d48e04821f043c068803d135e023450d8a371406036c93e8a3b09c6540c0da8ba6821f023406d8a3b146655c48a2408d81a2286c01e8a03011a28cc0878a350222189c51e8159146e01b40d58a4482b30c2c8b2411181a2286c01e8a03021e28d401c808d064e28cc8b28301179a28dc05d811116aa1f5c3988a3c821f02348b280d1007a18b4172408da2ca41dc04681590ee61dc45228a4700da28dc2d4810e82b345940688159147a189c9498bc907d505660468a3501a2286c01e8a0316aa28dc0598b311141046e118831c821f02cc01a408d811a043c51b806d148a375493c88a0821f0344408808d146a043c0688a1b007a046c51e8a030072256c26b8bef16da10dc1f991650a5e3c6a08dc0d12afe4592087c0d1143628d401e8a03007229143b98f591482007c1248a3d0c4e2dbc7c083bd0a0e0fa408d8bb90ea902360468a37007a45942979308811b056451e810f148a28cc0688a1b007a280c0468a35035730440d58a411c06291a046c62d036602340448beb25d906ce0688a1b05c628f20acc10f148a28cc01e80d11436280c31386051f46056451b927d26a628d44558d750eda1b5c6c141598c4e03440878a450c0a007c01e8043082628cc01e8a0301a2286c0d98a34821f034401e83271466010c50d8a030e5e01b451b81590c4e043c51a803909ae322c35481b39b6240d20acc06d146e1cbc01e8a3d089206cc3bb8f5a81a34594068803d14060564523800d00de41dc5ec8a3b146a28cc0c584d7041229149fb856f230d08260688159148e01bc83b801f146a290472981ff146e526451e41598eae03443178f75146e01b45228159166628ca0acc757007a280c0c580d10c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc4ca43ff80b62a3c2b283fe8cfb06d43464639a33a28ea1ffc30b1cfa2a5401a8a9304961c1c4898bcf21aa2a5c2da830b152a00d4549824b0e0e244c5e78e7d17ee24445c985b3175a25bc46e83ff132915961ae8f00895b15a4731848b14e10e0611883948617092c51d84ad151a016c54784531e760e047368a61006a2a4c38389191c562a5c1858a9129c23aa2256c05b151e114c79d83811cda298401a8a930e0e2464715891318322a5c397836912de28ec1858a9129c20204690906307c219b458a896c8703016c54784531e762a5c1c08a911e2228ec538803515261c1c4888adb1726244c60c8b9f0b6616d44b7919d132a26443e684ad0dfa17742ed95b113721e0405a914d047a0ada256c88914e21d4460c85b30b6a16bc4b791e51b7e13944e684ad01d6037416382c90eba42ca256ca7100b62a3c01a8a0d24e650d4064819d0591114e3b79277185a4f2a1c0c05b151e3a2454b8f390eae28ec185c33500b62a3c01a8a9305ae0a148f082d70a4614ac064870712222b6c16481c30c4a188c2b2817301c20c74114865d0cc24c840cb8e6326d21522142c34107ca24b41c041758c6e2e0a02dc05b152a00d4549817514e2180c1b4896f0e0624644888b1b17260a1454885d50d564dcc7258a971e222f542d985b504d230344f1883a850b05d402d8a95050a0cd431a8a9714e200d4549870312222b6c4898b9f0c0625bc2da85b306162a3482880810d2215a41d08453203e14ac51d80c905ae12b2185c6b314e200d454987031236302c48c8b1b1c56244c60c8b9f12de11fc61b8a6107e6148c295853501922834a6182ef01ee17142e3910b0dd90a1602d8a951c963cea0bac17516362464209417586161be402d8a950c0605d454b86b30c1a0fcc79d828500b62a543018de500a10c2e02d8a950c060a14028842902ea2a5c359803515263cec28c852d0496104c5cb891902d616cc58d8a3b069a264443a844d039a2894185860d0a3620ea226c60f0c2a175c2024285947600d4549805b152a180c0ba8f111e762a442ea8a970d660da44b782d701161c142268b97144a244c48c8a8d0b6a16cc1a68c191c562c6c23380771de6298414287ff20c619d40dc896c82eb0cd455d876f06ba31543a68e630b2e16640ba447f879a173438184d7259e22cc4898919036a06dc0d78c7508fe10e45ae89c5255d18d63b78d13232511362e686ab089918b611d82988c231dbc93145eb8b06158e4d685ca89e7235401844ad90260b22207c53b0b4504861958cf080b700d4125872f15260da438289131232246c5cf8bcf1c56230c0908a711a4e0fc402d84d5015218142e586fb0d6a1adc0b195331359016e01a8a93024229c4265824b0e0a244c5cf8bcf0e5e349c95883f11236230c48c8b1b17c224444b784ad0f5a289440e805b081e2fd437c86fb09fe13f4158921f044a4d7438f83a31b9228ea207c3f1118a23743998261081e43144e4405b92de00d454984cb04961c1448983f111ba2e7c80f891b1186246458d8c190c06016c5e98dd3056a09845c483a30131132e19586891ba512b601a8a9304961c14489812114e212b437c8db50e5e349c5cf86fb09fa13fca9981e307e2246c4618919163631d4715836912de1ea43d0803b099636a438f44cb8f5221ac46e800903a20f4c57284cb23aa27d468f44ad806a2a4c125870512262f3c0908a710e5e349c1f8891b1186246458d896f17ea02a45fb88dd118a098420789c91de628ea207cb9f1b7e13fc2ec85d70e3d098635a89f4824300d4549824b0e0a244c5e7891b1186158c0f182610bd630644b7840f17ee04841c68bd30e760ad42b485830d0217843d488c5151a2af43e387fd09e5048601a8a9304961c144898bcf17ee246c46185eb0d6e1ad44b781210d0e1cdc3914121806a2a4c125870512262f3c5fb81e3123238ac60c836912de12dc09085690b062a345728d1f14c218dc1f38cd7161e17fa207c0351526092c3828913179e246c461856303c609842f586b70d6a302c48c8b1b1c560da4207832b0e661cd40908a8d095a135437b85cb0532058c3ed44ad83c6092c4b787a911ba2b943d084ad1a3e00fc53092e705fe14ec5064121849600d454987051226303c090440f806a2a4c125870512262f3c48d88c30ac6078c13085eb123238ac60c836912de0ad420787410b06170c662440f806a2a4c1258705122630643368681081d17ae01a824b152622dc2c2832d0dca18b2130c56303c600d4549824b0e0a246c461891115b62464715891318322f3c1b485eb0c0a184413088b70b0a0cb4375862d9dbe0e32308c32b100d181626a909484c3092c4b78ae504be09841628a3a8bd71bbc8ea866d0d0229847c18a8c8ac7289451d80351526092c382891115b6246458d891318320da44b781cd105a05c416282c9151a059c40f8ef301161be42eb87bb13d619b434387a90f0a020404f83e1275d04860908d2c8a3f135c381914112360dd46ef4507951a2a444d589c689f31aa4aae44c7899a1ad4376417f82fe033c07b44bd80761e043cf44858c6e19f2241c32522a6120a226c7051226303c9938919163638ac3a88e050cde49b432786ef1eaa47b48d0894e889301941f492d28827092c1d7440f81b62a3204ac22b045202540c28e4101010ffe9758a3a87d7) (ReplayFast.packedGroup 6 0x1b349198e630a2e4b34055831f064653dc0608a0d031603f40bf92dd0555091e336866f15221b349198665061e27fa09cc2e90e0e244c60c8fc5131e091c8e9813913922ffa123c2e90e0e244c60c8fc5181e263c8e981390dfa139c5b985e68273474c60c8b9f1b7e3d2424585d1224a1c7c5f240b1952e029c5478083152a02c409c8a8d0d3a2f6c01a8a9300b6293c17483af123238ac12381d71cc6298404092c11a420f845cd8a250d52145c31594592495091e5468bdb026a1a4454880351526016c52782e9075e24743cc891b1186244456d89191c56244c60c8b9f147629c41b187a51082069c1b58247052a25348a08a2514c218ac56a436b806a2a4c02d8a4f05d20adc05a805309aa15f42e5836b24d20d041b883798ed61aa4379436b806a2a4c02d8a4f05d225bc8f491e725ba2caa1b1c035152629c402d8a4f05d22a341d7891b1186244456d89191c5628ec190824709aa15f428f85cb14c20db41ba9269168a1bca123ca71006a2a4c02d8a4f05d22a341d7891115b6244c60c8b9f147625bc46287a901021ff41d08247133233ec4c4841b06c6289474d809a86c7016c52780351526078c960958114c1091e1748005016a4534273850103724b040004139816200d4549805b149e0ba40538a8f151a2a5c0418a95075e244c60c896f048e11f41b18a7106d60c84175813886d700d4549805b149e0ba41d78913183228ec3d282b7034e02d42fd81390c562534512436380ce398c1f4820f841e1d4a123c05b149e00d454982e9075e24647158203045a244c60c91190ea615a408793e703ae298428f80da821f1d4c3a6917d06c61d8408780808163029c5478a8d152e020c54a866d0162080c54886750ce604e61018139010251f4087c441021d04e654880351526016c52782e9075e246c60589191c56244c60c896f0d521b5c36c818500fe0e8409c8a711f8a1ea43c28cfb1312106c29580c901c23454506422da8fa08b4123806700c60cdc35486d70ea606149f3813900fd091e95d822d048e4f3c30042038d9a395c90b92bb0982396c91d8c71040502c63368a8d01622a443668e57242e02041dc92ba81632a3433680b100b6293c01a8a9305d225bc33a8673075e244c48c8c191b7e38ac32382eb14e204e404042eb800e00141748fc51fde432c576413980b6293c0eb83e114c217e48eb862b144902c602d8a4f006a2a4c17480a309ce02045388b372b15029e02d8a4f006a2a4c174896f016204e438286ab0cea19bc3398919122238ac58d8adb1b3644cc1d68a3b0d824e7c77982eb014e028c8f7838d068a0c8c1b589a50de90bae17489990ff223140dc83231d1904e602d8a4f006a2a4c174896f0e0a44cc35584df0272244c48c84d5099e001c05187511c560e3476a88e906460faa09cc5d50e0a1aac26f891312321354267875116363b543288d9b15d20eac22e81a3095502c602d8a4f006a2a4c1748a9712de04e438289131232244448e8c191c562b6c3cc874501620d041b183650042279c51d84a923de49a48e880c903a60bac1bc8dbf09d6111c53f43798bae181c4cc86ed09aa2312175c7051222029c06a8903134a181c8a140b1952e2a4409c80b10ed509b6a79874304d90a2e3a9826d9bf21992058c05b149e00d454982e90e0a24647158745163625bc35493d90dda1bbc040815d09aa133c4fc83a1132a0c8c1c68a3b01623bcc3c0413981062a5c09c8a6100b6293c01a8a9305d225bc38289191222247458d8adb0f3209b4145834106c60d9457a802106ee0de485889e714760a3c373818309523bcc8f7899513720e3404f8fba851709b454880351526016c52782e90e0a1dac02d8a4f006a2a4c4888c6715b6246458d891318320ba44b786a927b202041c682b5147608fc573828b14fe035c17584ed013e56e441d428b80be10346f294c284db00d4549805b149e0ba4382891b1186244456d89191c5619b45488a9512de0c7c190832304da1d4c2b4876b0d524f640ae8a3b15ce269437a83750b9509b6548836527b219b49e9413980b6293c01a8a9305d225bc38389191222246c7158c7515b6230c09c831f0642135c13685cb06da0dd48ea8a3b194e49a424686e284db19b46398a94827300d4549805b149e0ba4383891d0f32246c461891918ea38ac1ff8139091e134424693351b7210e4218818307fa12d42e088b90f46243c01d828b06ee09b489e43ff806a2a4c02d8a4f05d21c1c48d88c30312135c2e5830b82860e3209cc0351526016c527896f06160ba4383891d0f32246471589131832135c23f81391c2d0c2e01a8a9300b6293c1748707123a1e6448c8e2b122630644b784d7061604e68588295047e08ec0b087a50d6e1ad409c430b89ae1c1c48e87991236230c48c8b1b1c561eb402a88dd11d622d4417868f0b1642bc01941918d9a28ec6b087648107020c02d8a4f064a00d454982e90826244c5e78c19159a19b406d91771519020e39780351526016c5278d271bc1016e01a8a9300b62a3c1858a9504961c1c4898919181e2f3c71583ff15223c8c0c88a9706ba1dac354867117ee34845fa8a6103ae2a3404185070b9e22420c8c30b152a0ffc79180351526092c383891115b62e4c31c803506162a54549824b0e0e244c5e783ff1e462eb44b78a91032219fc46e85b50d47)) (q (ReplayFast.packedGroup 6 0x265403b88191112202411193fb0ca61aa435581d91476004c93441918d6257ea087c07d151a00d454987570132104c48e879912322c6c02d8a4f05d2020c37c896f0fee1cb40878a8f03222ffc19180212b2620bc1b9860c8323043c54780830132104c03e8a8d0eae1cb448c8e2b23da09d44ca81698826244456d805b149e05a40b591ef1475043e4b780351526016c52780830df20ba404c84131226306403e8a8d0eae1fdc0b08a250fe622345488c0f021e115472b866d27f6179a0b0c1b513ae0bb415a814117fd043e51d875700b6293c01a8a930132020c39687f7152201f454682e90826244c6078c19131e24743cc86f912de043c0b08a611e020d0401088c517fe52c41e5849082c317b41b28f00821f104c48e8799006a2a4c02d8a4f05d225bc26784d709aa298446285ed004205741a1899480fb1d5c04c8a950106043c32286910fee1cb403e8203151d01f604c8a950d22020c37d8035152601f4512819102c2135c5308f830c6e29c46c685f88323026454a86910826244c60c805b149e00d454982e912de15a43a9831f22320ad415b847d034e050cacb88c50c6e08fc14a914114c10586209891b1186246458d80830df2016c52781610b960a3c0c1899508c247120b0c0351526104c48e8799123238ac02d8a4f05d21bd42308ccf147501f604c8a95082624743cc891b1186246458d8e2b1226306402d8a4f006a2a4c17480830df225bc4a6829703221d4c2b4807d0646231426a8cb304c244f203ec2972b260dfc0b08189134a01f20c8c31f22320dfc23e81891189043e548810f151e0644512841312322c6c9cf8a3a8323078c548810f151e064404c8a950826246458d8e2b122630645cf80351526016c52782e901061bec4b78d9b0d562ba4474822d14e2092c155867309aa137a155d5b10bbe0ba417588c50f521ff44cc81b907460ad486584fc8497074c51d422d8322026454a805b149e00d454982e9045a091e3a9831f098a4462116c6ab01322a5420989191636366c48d88c31c56016c527896f0ad21a8453084d707f637b42e5419181322a542098919163638ac4898751006a2a4c02d8a4f05d225bc3368bdb026a366c355827509be2ba447484d5118a205c443913f2736194a087c099152a043c5ed813500b6293c01a8a930d3644643368a9114760644512862b0826244456d89191c560ba44b782471d320a5411681c303b60b2493481670682269437686a916960c74040812b08820612116c6230c3e2cf4354815d134a450a087ca9100b6293c01a8a9301322a5451d8191144a18ac20989191c56244c60c82e90bf217ec0d381bb056a08b418f810f1f961d4a123ca9100b6293c01a8a9301322a5451d8191144a18ac20989191c56244c60c82e90106091c33686490bf61bd40d381bb09ae0ad41168a61063e043c5c14247952228ec0c88a250c56104c48c8e2b0dde347c3548a6101d21874414911a8323104c48e8799123238ac4898c19006a2a4c02d8a4f05d2020c4b7894d052e333c0c886490d6232cc26c89a48323016c5278297006a2a4c209891d0f3224647158913173e0ba404186fb12de44f469d91d70b9219b453081d7119a3834538417f89ae137a04cc0830e5e39f4791824b006a2a4c02d8a4f12de0c94383817f0afe16142c18191048e12e454782470e5e05fc69385690106016c5278325049600d454987071226306415b80ab12322c6c37c8b67013229fc1fd8a610a5a144a13ac6b51c41091e0bf85830b0a00d4549824b00b6293c383891d0f32244456d83251d1a25bc2e2837f248e338c51d8e99068a33fa0bfc17f00b6293c1928083049600d45498e8d0e0e244c5e79223047e24743cc8919163630643978e7d1e461c8437c896f0d521b349ec8a8f02ba1a0434395930132183c8f484b50f621eac3fc88c510a606e401081cd06ad05fe02d8a4f064a020c125803515263a343838913179e488c11f866d18320adc48e879912222b6c5cf872f1cfa25bc0bf824706820d94923802106ee2bd451d89e703063a649348495095247a44d487b10f85091e041805b006a1cbc5e38e7c82ff020c8ca8f228107016c041841312222e4c0bf90150ebd05fe041842b0106016c80a8a3b0106016c5278413122216bc53f8adb23de03248ed4139a66a539207ec52d207d02c637e85e317c9029e208818481072a5c01a8a9300b6293c4b782e901062a540538a8f016204e43828a71122205fc48180fd048e0e7a0bfc0351526016c52782e90e0a244c60c898f1236302c4888adb123238ac2ef8a97151e28ec2e78e39152248cc0408e63048e25740bf83d9076a557c30e831505c905fe5488a3b006a2a4c02d8a4f05d225bc28b92cd01560c7c19194f7018228340bf89a5228612e447940fd806a2a4c02d8a4f147625bc09c8a710dfa091c07e8a91006a2a4c02d8a4f05d21c144898c0f0dfa179c1de89d7144a246c461896f027229c404082ab0ad2165c13a8a612282135c1e5851f0cae172c42086f084eb18c413a42ab80b6293c01a8a931522177c17487051226303c37e85e7077a30644c7875112de04e453885170a1e4b3418f83230ea63a4c06185310a7629fc53084ed0796337a07ec0351526016c52782e90e0a244c60785e7077a24647158a3b12222b6c4ae8c19131e246c4618c0b12de) (q (ReplayFast.packedGroup 6 0xba60fc80a0857b14f4a9f936e83f307e4a35803483f3003c00f80930b624fbc2a180851df624cc715907703f10aae50e8ce114a907ce2d28a228127027c049862f05f62f3459980a184f60212049c0a1012607cc04f862f1ec107ce04f809301420214007802f007a003400981f3003e0af44d58efb126638ac0cd80ab0ade2424486419b8a5e0aac28a819b07d9024e050809301090af6050862f013e1fec0078ad120d2144425284488143027c3fd94df0c5e003c017803d1f46394c00f80a10eda02e44fd893f1ae20ba40e1824b03ae4a7404d957b008a4e8c64487130579092e01e94df0eda02e4007801f1f4600bc4fd893f1ae20ba44a28799127a1d4441880351eae16945b88a85149a282c59d95a1068e47440108be904ca3172050c00f1f46027c72983b2813f027c036808527de05da04fcadd06e6027c9f78084813f027c0078a7715ba00d400f86711e0e297483b8092813f150c1cf406f905a29ca007c06f001e2b7401a95710b6101be0078329010a01b412583570a32292c4b38add006a1c94693803d19520c941688909126224cc4958937188235c46b68e2b10c61e640378a7515ce0ebc05f83410b4e1dac4c889950d521ff43ef80a1013e0ec4779884c87631f9c2ac81a107621e1204fcd7105a21c9400284f1013e1f9c16485cd039a4bdc0dc40bf94960b442058021092a2bd405f87c501b90ebe0af8345110101be0d3806f0d9a51d44e78a7286af0ca41ab439f95ba0dce98880b886531c041b98329012d0dce0078add05c90d8e2b58a4a865335d43b689f68547467c94d831c8497003c0bb40e58eda0392116c76d02ef2b74072c5b10069003e04082a304960c6c0078669076e03948be905681cb0a8c18d800f0cd20edc2348177045a03941b185a0801f092c151831b001e45f4194400f801e0ca65698328801f003c32d82a301ca454409593d91e750a8e007824b01020a8c32e831d04ae417c57c837307ba0f8435343738a2e143c0aa8c1e8547092c04082a306e609d428b832906d70daca79427587ba09d40344329810a039419443738496020415180e5018614f41ab94f318960dae3a38ee51cc50a8e07282a302aa055c3a9835685d32fcc164949f14990a8e125800f01020a8c1db866122fa145a151c0e5054630bc1ab42a381ca19a41748f3a84e3169454040e581ca020429782a281cb0204072827100d20aac1ee8469082e4d6438a80c284e3039429782710a1e09d6a4d808084e3092c29780e502020cdc114806701022b8c2d0410184520c74040883f15c60ee413840e58a5e003c125803d02a6197432d916101020c74072806915a64164128808504ea15a40cd81970a2a103420d80ab20b61e4c05c8721168e0bac080943e84eb14bc28783b50a450396031917d19f9003e13a82290102003c29780e502a601a4151c99f03370ed48964153894a35fa072c663157211a44cf8068801f09d4187800f05160d5a007c27506360204125822b0546003c1cf83b501ca09b45698517075e054429440e581020e7c1da827504560a8c00783730636092c0a985170a1e14f4072819b02f1054e040839f076a09d411582a3001e0c6c12582e9045212941b580690a7a054c294439f84ea197c0408f6507760f6487782750cbe0c6c125839e875f14f462542a384ea197c18d824b05460e7e56c826d1ce90a8e13a865f0102092c174899b032e1dac20c80b90546350a1b9c2750636020412582e90456451c1b9853d01ca0e7c28580c300ca05440bc818508de198c0cb8419054626321cfc24b04ea08a4174808106e614f4072831b04560e7c28b83af0cc611a423780692ade003a1d7c24b073e145c13a822905d202041b9853d01ca451c18d822b0cbe12940cb806902a605e40c28419054654da1cfc081228e266a1b9d14713360dae28789a3094a14fa174c2291f860c6c2b0427584ea57ac040427585d209d412580810cd60edc287853d19590ba6125917d06d6199456985a084eb0ba413a836b894a125c333427584960ba48be827485d3144c28b8539271a557a13ac0811e62266c2d0851684970c5c1748081062a092c74782750cd60ee4896424b84960d5c1b1cc2f1e750d5e194808485d7242406f42e986ba02e412582e58b5200d2155c52f243909d69ec91bc8497092c5ee83e4849702cc00691bd2a3a15147e1423fa56e06fa116c50f183e145a101d0cd0406025c2d480f1806a03c472f8fa281e303c43a98b250ac1080e308876d14ad02664fc82d106fe228c1908cfe812f02e4559408388b6115c684405b9cc6168a01ac08300263c4404c8a950826244c60c805b149e00d454982e9012e2a34348877926422dac18f9119056a12840b4c1a7208d025e02d8a4f006a2a4c0418099152a104c4898c1900263c4437d896f021e1de404b81af02d2080ca798a70840706bc5bc848a82d300d402d80130ef2020c7888099152a1a6457c874f006a2a4c02d8a4f0106026454a84131226306408786fb12de12b204bc0351526016c0098779149e020c04c8a950826244c60c8c0f05d21be404b410f85d2263a03ec6fb0df232ec1e692cf160e08fc9ee81b5138a1e7c26b94ca802705a403e8a8d006a2a4c02d8a4f08262464715810f0cde4b740c880830df2244c60785e9035e3814174926d1832263c4888adb0ea2) (ReplayFast.packedGroup 6 0x24c7038027005e1c043378a851b82019453380970eda369a059c00f003e01bc04980471c0e177c1b48027005e00f405993851f4600d4aac84e91782094a059c00f003e01bc27a800f0126011c7038027005e00f46328a231456336407280851ce202cc0cc40e5801e024c0238e0700de009c01e8c651446336451584f5005e3e8c01a80b389d20972037c093004e130a023c70100de025c05980e5008e0212072c0270eda49fc6b78a8081671c040378097001a0da40138093016603947ab806d010a003400780930eda007c0098369005e00f48d180ff05fa18cc25f864a81ff009c21240e58e0201bc04b8027017300347a140b384de2a62037c027001e1d5c02387950109019600782e4808f09ec013c06f0a5e009c007801f00ca024c01e80b9008e294c2278a1c808f003c05980851f4600d42d880b9008e003c00f8065016602147d18035012601bc29793430a3200bc01e94c70c7e10a407293371545039616884f5089e255c515866f04ba13bc2788293181e1d447c685e707ee262a05cc047001e007c0328027016602147d18035012601bc9a1802f007a25cc5288a9b144e2a6485d938b05a207349cf83190eda22b446b88df179601840d48949102a0c04278899903ea03ac86e40b3801e01940238093005e00f4059800d002602e454d8a27013e2a6205cc00f005e024c023934300de26ac059800d002614bc013803d0ade3bec4988c6d0bce0ef428a80ab05d502ce0078047135601bc013806501264d0c017803d01720dbc85d406f804e003c00f8065008e024c01e806f016601b40428301045a18f2059ca75144229cc5258b1f18c901be56e803500ca024c007802f007a01bc042806d14ee29d404f8a2080df009c007801f00ca011ca4980650126003c0178add006a138c023806f004e007c9a1803d02ee1db415981650e360c7c88c82cf08fa2f043f286ff12ae28ac5138b0b1636239c41c8d170cde4c9c15b8ef31daa0eac38f406f804e019429985370209009e007801f008e00bc013852f0a662b740378085270a349c03688d91df101be56e800f066a1dcc0b2402780ca011c00780271f464f7c19a87730e92059474780e4804f01940238093007a0214036802714ea01bc51040278126011c8c280b9001e4e1434f8085003e0194017803d0b6200d4059936f057a009c08c85691f860b4c7dc93e31aa608bc055834f126224cc8688c6d1c560cb495e89bc816702cc072c08101c6149c1da925680cb0194023800f0a5e2da401a80e505f639e42d840e5808e003c0328e53010a00f404989ab0a5e00bc06f82d1064a43440558515033632d4032c065008e29cc0498a75001e29dc4b38add006a1464017803d003e2c7c072842904ba13bc2788293181e1d446968b4d07ee5412072c03d14e6024c53a800f14ee259c56e8035268600bc00f88d9163e1bb447c88f718da35b43f3875112924c9c9898ef309e241b43c5881d227d019656e80350126003c0239343005e138c00f8065153615ac6038dbf0fe2284c47b8bb10a6e2d7c8608b05174501960368085001e007c56e8035008e024c0328a99293229942d4945280cb01b404286c515ba024c0078047268600bc01e81770eae1db4a298f990e9e0c7c01a84e317be0bc2023c04700ca039407381ff03d90396032804715ba00d4072806d010a3acc2d840e580ca011c56e80350126003c017803d14ee29d4510939f11ae2f3c6ad80851d660e7a032c0ff01ca0194023810595ba00d4049800f005e00f400f945505d2138c95f91bb0ad6301c17e85d5145503fe072804715ba024c007802f03fe02140368a7714ea297452583251a4e4fac39e40e5808e2b7401a8093001e03940ff808500da29dc9b88a4b064a349c00f867111c1039672680650601027e6ad8db3273d01960329101013d019603280ff010a4efc0fc409f808e14dc1068093001e0414042806d14ee29d40998a2080cb011c56e800f013e01940fc80851a4e03fc6e580e483f314dc106804715ba024c007802f007a4f7c0fc81050f36024c007801f15ba00d4017803d05fa0acc2d84105897e041217ec2fd09c60ba217ec2e90ad60bf48eb806114cd0bf647c88f71d0220c46b684271ae650e44a687c883f3003c00f820d15ba00d4049802f0e0228745158a292826175448188f50b52025c3b684bf1ee219b4849409f813e07e2174ca7526e22884525831914b907e629b820d008e024c007808500da29dc53a8a2101fe4404099d3f5149503fe29b820d00da011c5108a5d01fe447c1cf40ff812601b453a800f26e200f471d8a4a81cb01b4007802f0c66249488085fd059e1e5c525409f8a6e08340238bdb15ba2bf4ac383370b3a1d4a023c00f0a5e02041f08b9b133e14540558faf125e3e04319804701ca027c7d1927f17b6323c3b687110c0202e407f811d1d1e31ea07fc093001e00bc01e8133210a31ec064834117aa24fc6b882c723de1082072c06702a62bf204fc5690126003c04285a101fe0bf4049800f005e0bac01e409383f219b4049809f271a41a2049c09303f219b400789ab010a3e8c072874c8127003c0fc809313560214336809f2232165c3a5876d01720b967d182e484a719bc515409383f219b404986270bf6094c0de41f9801e07e41748fa306521db41d94329801e0ba47d181f91e75)))) (q (q (ReplayFast.packedGroup 6 0x331a00ac0150f9d11661a389fc889f24e40f7400380062e3a224c53526390b8e16b919c803300641714117869a045a223d26f188911063569280885b4fb40c7442b801a4aaa213c725277110966d681ee884300342fa441390fe07ba206c0890881101e0338e828803005c38f43ffaa5205921fec01917110fde31b8c248037006c5b943ed8036101a1f5c53b0db90f7e00c85e087bb417ca8743b78c6e56da1d9c56b16090ec6635824e875f165c2c643a5968606621cfcc13038d0dce8b1812a86df3a940c743658abe00d21adc56700690d5e8ea81c6865315fcab2400f801e40ba18cc00f08010c3e007885e860f003c6cb4305801e4e72180c00f13b1041e00781068537003c14d42f3801e0bca17ec00f24e50bee0078ac685e3003c1d242eb801e4192174c00f156d09de007827685cb003c8d642dd801e545a169c00f28d90b46007928e857b003c9e342b3801e4f3213dc00f281d09d6007932084df003c86b425d801e265a129c00f1459093e007897e8497003c52b423f801e1de2116c00f1555084e0078304841b003c18341ff801e290a0fcc00f0ee907be0078ab083db003c3bd41c7801e29a20cdc00f0a8d06660078a86832f003c2a4418f801e29e20bbc00f142905ce007864082cb003c5524133801e18ea095c00f153904660078642820b009c2e5402380461872072c3cd1c3102862e885d30f6d01b6589822b00da0612049c00f1ab101b623784c11da500ce0078d6d18061c1455b400d806638c4006935e8067003c082806d006a1c9452280811cfa028436693d900662a7c0a48ab10da61bec16b8093077a48ec1f083df107e1a5403493dd0256285c384818f12262e7c27e85010ad202ac0ad4093801e041403680350e4a2ac452282d7010239f405086cd00662a7c0a48aa7021a1804007806d006a1c945448e7d01421b3455386a91562260c0498a2f01ae0392049c1a7012504369ec83650d521be43828919163618341f983bb0a5619840b9831c8127003c03680350e4a2ac416b8709001e01b401a872515122ac416b8e7d01421b349ec8033153e0524553815d0d52260c37c89131232306458d82b90c1a024ca3d80b51f0629ea082c00f00da00d43928a45063e39f405086d50d9a07840198a9f154e2ac435486f9020a043408c912f049e022c9158a2f034e18dc1094119810201b401a872508d20eec2069578821b003c03680350e4a041404080a11cfa1b345538ab10d521be4086912f08d20eec38183f317210436007806d006a1c9418f8e7d01421b5436681e1148a2a9c55893d90d521be452c824f011648ac00e8a2f034e0fcca3d940f01c214aa082c00f010201b401a872500662a7c55886fb077a0f8434a8d271c31024e37c860f0c1a3bcc0ea89d2806700cc050865b0cda041437c80e5032e244c1de8d24806700cc082852b012500ce086806d1cfa028408293d906ca00d4392817301020c7433083bb006655da086c00f00da39f405093d906ca0204187866908d244bc8d641058bbe01b401a87251cfa028436686a907e6248c58d891901c900ce007806d006a1c945588a4505ae0ef473e80a10d9a2a9c9ec815d0d52260c37d852b0a46038450b840127ba246453d8e2b163614b413a8a6b026a00ca072c00f00da00d439285f0812b199404a866281bf478495d40a180da02843b58e7c812701b404940b3801e0d6a050c06d1cfa0d7400789db1cf9024e4218034810b0b74591406d801e0034086872100da4cb2037c00f0be101b6040806d001a0162036cbbb025e01b4098812f08e65464a38935900d2118c0c2406d801e00342398ab50df22ac454f8703122624646078b1b00da24a41de84a10bce01a4336883e80db0fcc20d8c37154d019629d8e60807b003c50c8ab5012e291c9d2803d15420bcc19a8047271a3ee2023c0ab01822f6c3a9850d177900f600780970bbe286455a8519130e00f42c782f3006a1c643828aaf1226244433785cf12922b6c4e181af008e3c446df404789e21f4201ec531012e427428780ab01820ef41c694fd0be500be89b8d20802700340094027915e294200fc1890b21003e01380a1003e009c0078fa329823cea00fc02f007a007c0138093001e293452a8a5301be287404282d31c160d0457981ee805f007c013877f005e1b14073916d03d900be01380a1005e14f400f80270efe0bec3b9916d1b22323a017c01f004e00bc042877f05f62eba017c01f004e024c007872f01be0bec46d8e7912e24eb200fc02700ca2b7407280b300da0214362806f003e19b48b5874a803f007c00780270ed1007e00780b300da021400f806515ba00d401389890126011c703802f02ee34142548b491a3a1f9c8958dbf0fca0e8c47288f911ae47b459d88e915d244fc40e887700ee16ec20240b380ca009c0598a6e81cb019456e8035004e003c02385df06d2007c2d295588167071c032c065008e177c00780b316d200d400f80931c0e0da4013802f01ca2a14082811914be348447c88f70fce1d442aa95088233009c29c8da716be092a082c02701ca003c542804700de177c0598b6900ca00d400f84f50126381c017808502da42344dd893112663c1c2168ca511ee31b4473823e81ff116411140e5808e02cc00785df16d2169401a4065808e177c007938501662da401a801f00de) (ReplayFast.packedGroup 6 0x244c2a984b687f7075c1d48aa3142219c43ec40d386f60eec0eb833907520ddc009800d07f6359c5428a130e0a034c4888abd178a2b6c65143fb805a4fdc8118569096d0dee0eb833907520ddc009800d045a05940cc85d509d21f9c1bd43bb87524bec0bb82d507450ea631b8064874718dc0168e6086ef004c00681ef15122ab45538a1709d20bbc89943398c6e41e2188c9990b150b7e20d83ba84f70f941cc41f580720b7c0fa41098bb60422110c2d502ed04de1dc9072821317742004103845a19b42a3812b0206025c08481650baa150c0f786ab026e04441258221038e07fc1f381651f06180412981a727d1088609b810902ca040c04b866d0a8e04ac2a181ef045a19d4339822111f224043cc8d6d0222092c12781ff0d8213ac2ae827b060a0dfc6678323013109ee08481650cda151c0958103012e150c0f7822d0cea19cc09b822111f235b41278111049607fc36084eb0aba004c47f88c309ae16ac26c422188520444125822d02ca1aac8eb835704a6024c9c682211f0a0c447314221850e04442148013044206ec73187530a2e0ce40614221ab1609ec69981e104b202241109118826f08b408486730cea150c0f78103012e004c09b81c7037a092c0c784d702ca15ac271872b049e07fc1878d17117a235c1fd85cb0d8215720dec335020d04de2148103012e151c009822d0212059433a8673031e0c3c46b872b0baa138c3f388e50fe2208c48188950ad61aac127954d09fe16ac2d381bd000e002422d83a30ab2196430b813704ca26a20dec24f07a621bc05e80548213040c04b854303de151c095866d021218ac2ca82090c5617e42ca9569037a1d4c7318c8d09421034034828322f906f69df9118821307fc08180970a8607bc2a3812b002619b408481d70c5223340c785fb077a2dfc271856b034e13f43b7889f049620e43d2831f037a1d4a084c30103fe040c04b854303de151c095822d0cda071c0848317842a1d4c88c83e92b0d088626e847b094d08560098597010210341f0828308f2373c3b5410984a6004c0c781090c22041c5dc84a12b0d04262b584d70ce619d4127824b052e04241a283430b4e19cc33a855d0f620854191858a82130a5c2b584d70212475c6b486af0aba309c2e54109852e15ac271872b11f223dc4808e8110ca1e64ad8901f09fa13fc2d585a706ee231400b82b10f6217740e282210f81040e2f285e10b2608b43ab8547025619b42a1824503de19d433982750b5217c411f80930be21d1c2b48253031e093c0ff830101024ef420d8629038e135c2fe83bd277614ac1ad8523019244740848103062e0e5414386f511f23a046b883a913dd17f60408601077611b423b83e518f506f62fd85f9094212fc03181bc8bcb151c09585e10c5619b42a185f9077a16540f787570b26063c11683b5236224fc74082750ad2128403490ab09350ed609585950c5617ec2fc8757068255a41da8089024e09d48be8fca876b04ac31585f90eae17941da8c8d04e917963ab812b0c5634022f0c5930a8e19b42f0818f001e04ac2d485e503de15fc3ab82d105a6368a2f2c757047e17c22f0c66d0a8e04ac2c985e50b52178419a8753093611c403485f583760c6e20385fb0c020c6c31b93bb06b517c6866874d08e244622f2c253045a05942ea800f0b26063c39381ff039a178c1a7834d1782344427184e709ca13842d988d711be26544c882fb18321d4473288890f9a334c0cf8301059250d406e45e384a605940ff81cd001e08b4393830119e5164e2c985e18a8607ba2e4d1e11db503fe13380fe8b830f842fc45938b2619b419a85b18ea6168e2d484728b43059411682530b3b4e7c0ff45958c56346a2c9c54303de151c09587570b2308fc93f458f838e075c0b2458d863e0c943a981ee8ac3126c2b0458b8cea19cc462456788aa00d22b0c47100d10b9e05d82e71f8a35dc67b88c50bca2724280455f8a7630122aec189030633fa2a3c5df0a8d156e337909e8a9737ec52a4549950a19c45444547845a19bc0954545950a19bc5404425884a285a2a1c671045914fe8cf92268a7b1cac643453981922d8a268c56d09a103d633a8673031237b446e80f48a6f1c3448c8e2b2282348414788f28a672ae404044c589ae13148a0450d92c21432297c4050a5321cc43c878103a2243a286cbff1a3d142e26b854d0b95141e00984ed8ade118a275c5d50d7e2e1a267c5f90c0218dc48f406d8cca01b4331401f89ae44f437686f5051e133c1fd85ab13221e8426c801f031642b4a6544d98b964cd4268c57113f1133e26b86f5051e08ec89e8437086242b48e485cb0b56169c2b88048898b007c2e544c39222175c6338b5110ad036606c82e089131bbc24486f48023004437b40a18dfa028204fc725013d113e006844e881b1b5c20640e981d24aea260c06328e112fe2a5859c88f3152c23c44758a9611d223dc54b08f500d62ae80348973158401a446d88da00d224dc595006911de2ad8034825b04b401a412f825e00d2098c131006911ce2c7803488e3164c01a446b88e200d21b3c473006909fe2358034846b19c439786ab001a135c37688f70ea211dc0098201093616d42d988f91cde305ca8d827f046a0d9c77c44ad8e5e003456744a58e5e00345d644638e5e00346de445d8e5e00346544017802e)) (q (ReplayFast.packedGroup 6 0xabc15683bf135a063467887e90512266410f82428113000416b82d502ee0c140098089010e0c0431b839f0dae446a1cfc0411df624cc71580890f060a1c2d286f703321324208853508a1053e5ed833d020d0446336800106020c1416780cd04a20b540bb8111038e18dc032814f0d222f6c1838245032a0e7c3a18093074701040448acb082214d40b2878315ee11441438d93099212ec3798365061e23da1cfc195219a055c049853515ed053e31b8041076e053c3528093093e128c903414fa0b2065404985a90a6a11ac57b815700690446066811120b216a4235835b029e00d2088c25100020b540668305059e0c1c122837703de07e411a8165060218ac3368001019a16a412882d502ee0c1416780930222560c298836f0afe4f8c1c1c34107ba00d21bbc72702ee19b45ed819506ee32bc3af437797b60cf41b4834106a70e643a1820284a30b5c000411d88d600d2088c41d0a45005e070813102f1000600b830506d207fc1778001073e047408880cd044e29143818911172646c418385a91236230c48c8e2b12262e7c26b85df25f6256c18091650e320dbc1a98569093611c42e5825100d204ec2018fc086a7414401a827f177109462da85b32362135c2e5818d135a1fa435d8c850ebe08ec70b848d1931089e0ff870312222e4c2d9891b1186244c5e784d712b61c842528bf71d9216d435d85eb136104460ff8001073e1c0c48d88c312262f3c26b82ef12b60c141b4801302220034522856f094a2fdc77d85cb0b561a1c6784111802607fc000839f0e06246c46189191c56244c5cf84d7002e0bbc4ad830506d21844088876f0ad20dbc2e582f509c616acad8876319e21aa411d4175825e12e208ec11d00020e7c0ff830103c60c1438184d7123224447158b9306820da404e8f9b148d0476000839f03fe256c18081e3060a0da40068a450e06135c489891912222f3c7158b93094a2fdc0b5809d148e0d4c00988511df61a1c46e401783fe005c0668001073e0dcc4ad830103c60c14381891312322f3c71580a7023a0034522868129a2449c25285b5190a231208ec1ff00020e7c38189111726246463a8913173e303c26b8017019a0dcc17792fb12b60c040f18305236216cc18391650b6a1c641b783cd00fa10e43af803b0d76089a053c70312222e4c48c8e2b09ae0da404ec5b50b661d6c3ae86f504764a2c3ed8434802f07fc00b8001073e0dcc18282cf00260274522876f0e06244c5cf83b3146e2c843a7835d07b9027600981ff06e6010e3928042806309fc01a4017863e07fc1b98017066a0c1200bc00d148a1a046f8873a800307fc97d800104a228fa000c01703fe000406683050d6602741b980310b5e0e92018d2fb0602010418282cf0a6a029c01881550b59029e0708193285204740bc409d8c06177c19a8d2e80531acc3818df51076246427284e109ce12d42da8b1b0a5d005e0ff92fb000203341828017032606548b28acb147e1acc01883730b9a37d41f9802925f500c697d85350602010418282cf0c6e0fdc889809d07e6061414f8219208a1c0a00bd1650002005c0538d2f02ea07fc97d830100820b3c29a811f0062031c00080cd0b46428a018c2cf03fe4bec18080410a6a047c182829d0002005c0538d2f02ea0334018806927560d040638719060e31dc1c1403187ae00c20bac1ff25f6029c0ba8251959645920bac00103fe4bec182830107d603341b9870312322c6c02082cf147e34bc8a28c3709360fcc8b28535023e364c1b28c970926112a053c1ff25f60c141808001019a0104167863700f2005c51f87830d661c0c14389191c561bd42648175074a14d414e845101c2029a0bac00106ed058e2358662802f07fc97d8acb04a100060ff92fb0026058c522856f001a0c141dd8195060210a44ad889706e60edc1d1806906de11f4271856f112e132c5e887031c320154489800110de2e7c43283d309fe002400b4163860a07fc97d83bb060210a40ba837302c628dc55d83072316004c0ff8453147e06fe3818d3d1166244c48c81af0ea238ac0df4163802607fc182856b0b4a058c2298a3e82eb06541db8174877707fc00983bb015610141b783fb89c615ac1fd4405880a0c0418282cf22ca4acc1d7829f06be2ee41ca4405802607fc1dd8301001a29142b784050746225c1b94405802629142b780ab03fe0dbc27183fba60a13fa1ddc301059e2bdc29a916482c7173497d83a50a6a0c04020842912b61c0c48989191236303c5cf8b1b11864c9c80f81630b96132425784d5077602f41578be700aa4b243728879078e101461a43bb89fe141427183bd0026112c7d280cc82c71c0c48c8b1b12262e7c97d82cf02f6058c08f80ab09fe13942718013019a16cc2978c3686f704bc1b243778b5e0332128c2d722c9079e4888b93123238ac4898751181e13d421486ad0e4e39740b58e6d269a173c33785e72b422cec96e81e704ce39fa069c3390126094406986a119ae0f9c31b85ff034e02ac5da425187524bec1d4817705aa07fa069c3390752094466b905b01a618dc1f38f830a22126473a425181a60ce41d483e704a2121413542518ad2024c0fc866d1dfa417c12883770e0e0c14167922c86ef08044898bcf1aa60162069c01303ae003419c83a906ee0eec1bd83fb01a613a454285490e0a) (q (ReplayFast.packedGroup 6 0x135c198823b23aa0cec7408e6f1ada0b5c80f8ef3017a087c85683c3097a10e2198c4d70d660cc219dc4d70d663484198c8f911fe16d47408d6d05ae230c80f80bd0b960afc3f6818c85771acc12786450e4e17540818d210b6a23e447b8d6d23ca0aea187c0570b610ba62c0857d065e1e3442542d79ada3a04359901f09fe1bf42da82ba859f15f48568504843f2b941a88e168277044402b8e150609044612881ef02220dcc340813b060a0d7400981c719da3c1a088c13b060a09440f781c700ae022410f8165022208d4183411180260b3c08842d584561b5433242cf86ba37bc3b593d90326038423282cda7a2519210fc30502760d74128821f1e02040a10fc13b002609440f7830506022c9c0e3824f011203ac1b480931b6e0dbc2d3821e857f3bcc15d85d70f090aee779860f0c1a07545bd42ad93be43fc3c242a18a3a0fe43af425585420cc411495208277033412881ef001a071c000805701120c1418084d70b5e066409d85b50b660ab415d89950a3a25044a18e2b1186172c0e384d70ad215fc12a818e8577015c12881ef019a003415681c709ae093c15d85850b06237419586890f650aee182805704a207bc066830106d2003415681c709ae093c0f18ef90d0e1a2446e832d094a368c499892b055f38ac5c9809c802f485c14e86cf07ca06140c98016855b16a4153c6a9048a0a76331827786ce020212ac53121fa4cbc095417d8d760a9a09dc1ef001a03ac0f1836904aa013c19684a502fa04ec4988933125620c46b88e2b05762e4c28e81c709ae16cc03b882b086a347c5c9851d0b6626443fe87cd0d0206e4002819d01ba0274166425583de093c07583690b8a16d42d989ad0d760d349f186870d1233c20b1c6cf02c508862d4849a82a704bc24d84b8829f135c31691d480af015c0444107869a0d3c4d8408980024bec1104057818e146408380cd0112015c12881c701d60dcc336830103c60c140a986fd04aa135c0a7871906de09dc27292a70bce1acc35c88d116da34e421c8409007621c43ce414f84a2015c0e3808904aa00041b98107019a053c0a986fd0df619b418382451a4200bc47c88f7035e06dc63687510bce19443c795a084ab054c37d80c7020e022402b8251038e09541b94153818e041c044805704a2071c1b98153001a09560f78255065214c40c7415384a2015c0e38305060200040448107019a031c26b80eb0cda078c0a7815310fa23dc69085b50d7209143d887190f3a09dca654153860a094408380cd053a031c0448057038e0dcc3368dbf05d61c641b7827702a50956a4482b282a7303c5cf8d7b1fcd053e14e866d0d7632bc28e41238b5e0662083c2510126004c044805704a2071c1b9866d060a041c1b78123169218d41164123801a0ca40f741078a62041c0f780130cda3c1c35491aa820f041c0a98bb880af094404483730cda00041828429029e004c02b83070d3e0bac063851908a6048c0c783af1772041a091c1650d561cac12784f509c60c3c48186ff2256347446b88c9079e0f1c3d382e91de617a443982bf024647343c040c784a2024a02bc2cf060a053c063876f15a6015c0ca94d4818f09441678305060202240a7801306e619b400681ef067630544958255018e14d40494255801a07bc009856f04aa064c1c4827ba7b21daa063c01300822bdc0638199253213a41b089031e0217340b240c7818e496c95982dd251909560098e8702ca17346be84e309d2063c0cc8d0d2565053e066825101120dcc336800106020c14167827b053a053c18382451d260bac14f85a9008219b4156818f0a7611cc2af850f00d20ef41508255138e086c10888c90c62070c5a88e9502c90ab6214824f09c2139c2728199159605946fe8293181e1d4469685e92b4206bc255894e853f36fc48187e5225623dc49e88c911ce1bbc2f4867b0ca2568494581af0f1d053e0448251019a09ec56985a9029d0a763938729045a053c569427b856605565658092829f126c096c12f01020d9c1b2411f83b65542044c00105ae022203cc53500820a2408f8185018e055403c4089829e033400082d502ee02241808305059e0a740fc812d0326061414f85a907ca389c1ee8499006904b614e814f03f207bc00680890cda0c14167812d127a2f3c39d831f04f504b614e814f03f203340448301060a0b3c156829f030a0f941ee8399025a44bc24c85a9070504b68d8822d0b5204b482c42ad87ca0e72096c12d09710a76044829d07ca0c1214ec30500020b540bb8bdb032a0cf41b482cf06a50a2607085350539053e182814f051219b416783050602022400082d502ee0b7412181ef00263bec4998e2b2b760abc14382a1053e0e4c0c280e102f20e7c25182ad038e135c1bc439f8db63b3c3b586a906ad0abe18283010112000416a817705ba090c0f782af073e06145938165251a0c1c3528235076e071a1cfc1931852038412b814d02f10abe180808900020b540bb82432b7607bc349849909460c1c15681c7046a059459382df1ccd0ab6020863712f10a26182808905ba1d9a121c013022316940cc40898cda0004182811105ae053c00082d703de0b540bb824f060a004c25483690112071c2d28199043e063c2988906843f135c2b78efb126a230c4988e811266138cad891d909fa407c97f85cb0b56) (ReplayFast.packedGroup 6 0x1e6448d88c312322c6c63a8e2b18324d0c087825909ae034400f83850d6e1aac2ae8a410b5609ac2e540d195461cac3378657098a15346df40b7829a0c143828913181e016c62f891d0f32246c00385190026034451a8a0714ca062c19d85cd0b56169c04c82a50ae20c8c05b8557028d03463828913181e317c48d88c312322c6c00981bf005a28fc5018523070a062c6838de307e6142c2a8921901a106fe26b870512263064607810f1236230c48c8b1b037e17341c2835104b2157428585cb0aa220ea0dfc705123a1e6448d88c3123238ac50885ab0b4e062c6838de3114620142b889ca820b299c5d181bf14c9016e182814d0e0a24743cc891b1186001c009805b147a0244013ca6309ae29444b98027020a169c2d5856d04d715c404c405b829a001c182870512222b6c00983b100b6292451984d704d61b34040841b1d3648a2135c70512222b6c4898c0f14aa152c69e853d1c0a19ec4908113035e277c1c5842280b7001c0a6805b02c31b340408b130836148c2988e5480b70534182800709ea016c048c5312911016e1d887051236230c48c8e2b1226303c009809114ce281c9368d3d0a7a2524702880500b60f42048c01307621c1448d88c312222b6c48c8e2b01222904501853d0316142a048c4d7002616ac2d380910ed61aa470f86f50ab61362048c341050652ac8da4007800e024a02dc4f1035e0fd2003c3050e0e246458d8091029a004c3bf85a50b56169c540826d0df21cac2a88a8504d62a0c00383511471001e38389131832303c087896b123a1e6448d88c312322c6c71584290f6226544c8886702c221d41848d2d1a5230d4354805b000e0f14223855d064633bc2e5405b885213d41e8880500b6282a184c91d0f32246c4618bff0d06329c0108189064647747f0426d950225ac214801304da2a0c5868a39054b1c1c48c8b1b12263e2441d84f10a5e0e92136c01304d628e4540896b0e0e244456d89191c56244c7ed8a850a8a20ec69e894912ba13c40d78d3484d70204780835308de0a0a048c093060a05343828913183209ac5b880130e561be448d88c3123231d47158c0f0efe15442d285ab0b4e09c452f8a85021e135c2e5818901222a0c00f846111ba09663418d0a81230c143ab860328fa1b3478085372466024418483150cda0a9412c426b8efe0c140a687051236230c48c8c751c56244c60c891d002616942d585a712d6297c540810f04d62c34541801f08c2541c35b8819132245941128f891b7e13c44ef8813035e1efa135c0130b4a297c26b8a8122ca09ac1a08f0104da1daa135c705123a1e64010826a84db2a14354892084d71c144898c191502043c4888adb002649a40e1826b150225ac382891115b6244c3a88c0f150a4c6c2a28c8707960cfc2788cde84d73c04040922708320a0a132c36706a505360a682f280b714ec02d414d8b52053202dc26d00b505360a68473074609ac296826484d709ac0a643a38abe44641dd433782820ad2135c47307760cdc88c83e304d505360a682f2867715b47fb414d8b520cec11f82f329e6024c182814d074611ca0a6c23f29e60bcc18283a30299018e861866880b7018c19b805a80c753dc031805a871f2e6c1c743d99d26030a1d1c3a30b72293207fc0ff16750f5e4d68cf1071608ea1e6ca130caa2a121ddc23f0e9d0ebe5248a550a96294c3558e1e87570b7ca248478874b204c71f43a38e1a24445c985b9073f2a1451c839d868e46c2011ce570d9a008a071c52b223a4c0c071439399b6149216cc72b05b234821c4cd3d14a10e162e686b5170d0e0e336827486f737fc2ca83e91cc64daa1bcc7570cda168c13a43738b5626521b7c343070903462d580d086cb092c116810302ca05dc0e386ab1a4223dc47f87511186424476a436194a2152c2f340358b52004c2388035093209d212bc5a9012d052e2d48257066a052a1a9c3d918910a2623994f706f60d9c1c7414b8b5211cc3a985af006a12e4144814b05220cec0978bda867711cc183c4b9006a430ca6d4291a3622a120a5c47329ee41440a590c30a2d0a262398753097200d4144812f29ed0a2624c8455026e0a245ea81d71cda4d347818a8485131c9c6f28a8484af11cc3ab814d847e1d2c3a78257006a12e4594814c84a309441f242658a26416c25c425188e600d42368080811305dc04488a8824f025c31484150c46414c14086a9045a040c093826503de094449f81dd1cba06ec2d4834105a62e0c19a812f06390946565825102ed09965658177267624c4128c831034e50d40ff400f820608b404b8165001e17549b988450d8e193ca8d85b504ca0eac20f421f8aea473a09dc34d0d9207541484111a9a22afc93d40cd83260a2203cc3a300f1031e74087e729d2140a000c089000211240634057a6f60c3a000c13b0222015c13a811104a200040c7813b0b460332000c13b019a09440008111038e015c18085a9043e126c238806906760c1c12294990b2a04aa19dc3050b52126c238806900ae058c187c229107e0f9423b9494843f044409d805704e9000609d80cd022209440e38057060a059419a830f06de09d426b86b30e5e09441278057011203ac000830103c60c141b48569057608b4198821f127e02742d4875f093611c437c86fb00d208a412a840706e6069caa4421f8d66))))) (q (q (q (ReplayFast.packedGroup 6 0x92c116812b0882094a082d3571e7e030448989191222303c60c8e2b1726041452a8a9b145651fc08789d7036a436c1e385d308020ae2082c751181e1c9c35686ef05560a549c58101a3a6012a060c0c114ed03fe6ff958681eb0e2c47940df93f22ffc37740db830a04c425c40c389c60f3c86c40c18e4e2c7c53985cf060a1c144e18913123224440db81af0ea238ac5c9804a816f05d45ed404ba3621ab496e816b01fd00be18685f2805b294454d8aa1073a28f2003c007005a092c080802f07ce012c3489047099e3e0c0d3866504a61aa49ec826f02ba07fc7c18253052e075c0b2824f039a07c4406880b101e306456d88f9056a253457381810de9012e0eb8165020608b40698253288e23e46b6859c805f00b40038101005e1a44011809301020f842e0841702e613740a692e520a211a488c402385aa1b3406f8022805f0404009802d045a1cac08181c7000e093c02581650a821aac1b28d21033223e447b85310ea24cbca8d8e63045e00040ff803303a644fc01788fc8097001c08080c1062e011e3158ad11bfd00b60038305005a011c1f3870500961a448238f83099e069c50e86650d5228cc4898c1903ae294c4af80d70572293405580fc80970c140168007008e075c529870512322c6c52a80d32b99011e0168007060a0404023804b03822952025c02d008e294c080830514921c1c48c8b1b09d6004c2d28a4d1236230c71589131832257c00384d70d562ba46cd84df23aa418c11d83f30cda097c05b85690b9616ac29189950a6223740c38a04808f04041828007008e1b3402540478202004c1828007008e020408a840d093a1a6c23c4047805a1dfa011c6cd0cca395c01190f70c5614fa016c101060a001c01680470d223e0c3828919009638ac4898c190d52167c32280130bbe1cbc0b080811cc6036c1dc822f16e20c8c6f281f3227a34ec26a8e16808f03d40038101005a034c0eb927f00260c1408285990e8e011c38389191636169454295071715011e07e80470185041600383e7060a083a07ac007020200b493f83050e86429c383891912362c6c60580d303ae0f9c00990230a2e14ec055916503e60f349cf8a830caa2842016c00702020c14016804b0d9a0702025d2331cc60582016c007060a04040f0802d002603d45328a6718fa56a44898919123630647158b1b1816230c05b88e90ad2169452f80131b360fcc4b185ab0a4614ac29880c9140e062c3c380fb0b9613544d292db009503d600383050202078401687071226306405b8e63045e15a448c8e2b1222246c46181f515b631d4009810501ea305c00f86a90d561dac52092c7068214c447640f58e0e246c461891115b62464715801312ee2a8c26b8de30b4e172c2d58a1101ea14c48a08525147e0dc406491ee820b05fc4b58a83150a19cc653801e816f04143a9402d802600b4336896314ca299c63e95a90e56175426f8913123213543a88e2b163623a40998ae8805b49fc3a1866d03ea05fc9c692cd0e0e244c60c85170156143c7c2802d057208f448d8c0b276a230c4888adb123238ac009821115ce135c263851f0ada02da108c7071236230c48c8e2b122625dc55184d71a4206448a086af052a02dc22b856d0922147c1de92cc82ff2a0c0bf8a8483eb169400941e182020c14003811501830404003927f0e8603020e0c161029a06fe0b9938e82c31a44123414d8d22004c7318597045213047e0937b07c211d2099c66d17b6194409a913f102e231208fcdff15ad045604083e1042a083a060cbdb0d36004c04083e1081a2e6c28b847901820b7c0cd40f7815a032c07b4105863e036a080c591000d01162e6801f0d6e135c12c8385016d00be4ef881a804f34f432b866f035e06444ef85ab1321001e003805b029a001c01780270a62011464d85310a4502de2ae85cb0ae20412031c351163a2b9a022c53129e6370c7c28081133e398c3a3841705060402013c14d000e00bc0b08133004e05940e384d70256092c1278013008a05dc109818b03fe018c46488d111a62d444618799070a378c068856d0b560262031c1ff025605942e68259264e018c33680b7117e203c08a8253039a0a5c0fa4115aba23e840e0811503c20a0414540b789ae093c6f180d10b4e15a446e81470b1a0dbc0ea828f122d018e0b285cd1b1217a45848252805f009c0e3814d0256092c1278013020608b4175872b00c605943558d21005e00040ff88f911ee38ac0db81af0fca35c43a889df15ce194440d822280c7009c0a6812b0496071c1168d5704a60bac081800700c614c495a86d9023d018e12581c71aae094c1278013008a05dc10982d90d521abc589806311a2303c46188f71bc6347c2d584d080c7004c16c86af0d62135c12c85e90cf6069c0a388c11c56347c14382110436186c9914027800e009c02dc52d2639009e05b814d060a1c144898c0f00b6317c48e87991236230c48c8c751c56001c0098a5114c62a6400f8d0f00c6009c51e40b7829a0c143828913181e016c62f891b1186246458d8007002602dc5248a53075e135c2e68385264e018c12c8a0514660d440a3c0d1020b23741b940d18ae243d205bc05b060a001c0a68013016e018c27a80d10209018e29894f31b86333473185990e8e08a408080630506105c04040d18e0a244c6078c5f123a) (ReplayFast.packedGroup 6 0x2a642b585ab0b4e2b9c7f7899100421be4025844513720f0c17a81d30b4a14bc309404b8642567474640219f1207f46df401d8e0e244c5cf801903e6138c60c80c3003a0d8c529802b09fa2f9c2df896c803b1c1c4898b9f018607cc27189191636306411f86f9021e15ac2d58fef09fa122c1e385a711c6272c51f8343039e021200cc7071236230c48c8b1b18ea38ac4898c19181e292c51b8a73119629d41108045003a00646df84e90b4e16ac152401d8e0e244456d8ae7123a1e6448d88c31226303c0c485710b4a008419185cb06fe169c1a286e90dd6264400e8d2d10ea34a200cc70712222b6c57389131832088448d88c3181e15442d385ab04221ec44d283090b96044c223837106ea125415b4003860a1c1c48e8799123238ac4898c19181e24441d880130eae180c366801909c6292c51b8a73000601ac010400389de13c427186fd15b619142d380031f7a16ac07a400384422b6c46288dd133227541b78003035e033c12f833e80330c14383891318322e7c60783b100261d5c12c81f3009615ac7f784fd003229444ee894680331c1c4898b9f002615ac27e81f30d9a0ec42d5807d147a169c2d28a810eae1914383891115b6180c07a891d0f32246471590ad01ca27e404c836f06da0064746407d8e0e16ac4898b9f0ad613f47f7802b0df207cc48c8c751832303c48883b1018601f41e389dd021e2314200826b04da540c5658a3484db097c4e1426b8e0e24444e1916504bf19b433285a7043a1ec40e787bc80970c143838913173e180c12f804b06c629441d9941915962922025c70712262e7c0f9891d0f32244456d89190762191411f8a3d0ad616ac27e85a701ea38ac856804a847f1c1c11f891284bf2af4138877f0e0e244c60c8b9f0186043c86785d10163100405882b884b3292c51b81f514de01ac072c6cd2ae60212013c0e526860c1401680130e0e244c48c8b9f18322c6c01384e316c207cc12f872b0ad629545208a9b15463fbc27e85ab0442030c1e385a711c50396182802d0026096401384e304be1cac2b58a9b01ca32c45338acb0ced097e016801304b2009c28c84e3060a1c1c1d889131b7e4184383891115b6244c5cf84e304be2a6c51e856b005656ac2d5894919f6169c7f787850f0226443e590a1222d097e383891309c608fe6df8c19173e174c2e880c3021e10040154027860a00b4009800712ce29dc5258a73047e1c1c48c8e2b004d0966016801304b21cac4a84259805a004c12c85a51fb50966003802d0eae3ad41828abc847f29dc539872b0b9e2af2110c1b706421e920b4c3bd02d108462d38372840b29d451093712b7e022a0f8ca7514ee259c2d38ae90b56204a0d1c56b05ea13120c0c5cd0e0e244c2d991d3107627344ca4153981e04c42e791d3139236fa099c181181904c633c82108063032417e402d805a0bcc2d4803102a64464016823f040900c62388030825311fc3818913181e4c9c48c8b1b1d2a38ac60c8b9f0b9a16cc2da80290df6251cad881af02fe122c12f9414822b1a443328663123e4eec82341058da21b3c0c28131018309dc1ad404b813227e403a402d805a08fc02582570425012e016822d018205941798727048a040c003818f049604aca4c8dfd02461464025893f127a25046368d6d0ea238ac4e38d9b15d2546c4748d2910e6206489f40c1805a0bcc0608245009624fc6b889411c56040c1258d3b1a42094c0e38b6515960b4c0ff81c329be14e416540c1805a024a025c02d045a0bcc1228114805b00b4179823f0b52084a016c703005a4d0c17983ef1226246460787511636012c8d98a5514a2152c52983611676262c1c483030c1e068c119878e80970c1409486fb05e600b41f78913181e317c0258519018216a40828a9b123238ac55193431bea3ef448e879918322e7c7e2847f15d621cc3ad85b30b6a27e4694837d0b8a13f2094c2f3005a0fbc4898c0f18be012c28c8911172603042d4810515360c14123410592222e4c48c8b1b1c56244c3938e5d11d216d41a485b3132a243c44489c510f23f8426b80ff1532366c28d8d291c3103fe3a88c0f01fe33a2060c2f3000e0302025c2f3005a4d6c1f789111726246458d8e2b12261d4460793430e4e23a42d7934d268a151430792b7009503fe4a795a0805b08fc01690cd020a1d3488c84a101fd041611f802d219a0bcc1108bda805b07c41798007060a0304016854b0e0e24446018b93020a15a47f7813312e62a6c33a87270ce60d242da85b30b521eac2ae84450fc60c8c05e81290f7104ce2a5870712222e4c48c8c75122630645cf8c0f0cde25ec0998247142601f45658ba2820b09d40f880070cda00b6179810501820c143838911172600b418282f304b229541c481b70201096648d8c0b12222e4c48c8c75122630645cf8c0f03c6043c9378101048e01f44f98a671596284a123cc19021e2e7c1a485b50b66474c10dc995042b26e44e695b0820324445c989191c56244c3a88727020107c617985a9047e07c4109d0cd0be2126c5ed41f1800e0bcc00081f10e0e24445c985af073d084633d88c483e7138c2bb95ac83e3292c8d98a5514a2293463f8a3283c3116c17d41c1882a18920c0c9e31b7d05fe4ca87b111ba2ffc1e78d2c829b12342478d5082671a0c34282e6822b0b4c72e4105820a)) (q (ReplayFast.packedGroup 6 0x20742ec81d3034a089403884611a4236ac15f407d80061a442fc802d0026001c31b84cf09024dec24b828322fa12fa00cc00b005a004c003818f03fe092c00080190005006e00288dd01321f2c1b78995031603740e782c2803308b4271856b00d6093c2ef807d1c1e02ec05a80190baa176c2ee81650f02006c41e85ab0b4e04c428c80928037138c1278b9f1832006c27e87a5129a0ef40d3896504a50066271856b045a01f470780b50e56040c12787e50fce1bfc00c88e710ba20e42d585a70f4a474411981ad0686078463c407d8e56138c2b5806b049e0c8400c85db0bba024c28c801b0fa620f442d88bd0b56169c03e801f203e225444f88631072453403684d508ae172c2ac836d014a0b1a036c8dd0f5a0dbc4ca87ff058a07240dc401b8e56138c5cf8865203e13fc3c280830fc2049200cc72b09c615ac035824f0fce1fc437f8c0711622ec473285ab0b4e407c27f80930a3204c43ef88dd08ae0492005c00b1466001c01683050e0e244c5cf80130016292c271836309fa0ef42d394191fde006c5298c1900061cbc47e8a55208e069c15a85ab0031012e2ec801f8f0204c200cc7071226004c2718b9f2b6256ac4888adb0b4a2934098884908920cbc524824104720e42005c02d060a1c1c4898b9f00260064271856b09fa0ef401580b51236230c2d595ab18323f145b8891115b6246458d8e2b0036000c2ef8757003e19143489047034e0ad418f83210b4e012c0058dbf017e169451c8081021a01b205fc56b0b4e0c8401580b50b562b9c4d289b90b4a172c779836d1341012e383856b0b4e244c5cf84e309fa00ac05a95ab12222b6c48c8e2b147e169407a8131215a237200fc70712262e7c271856b09fa00ac05a891b118616acad58c191f8a24743cc891115b6246471585a7003e23f45208ae700962694a0585a50b9642b424689a106e2044a00fcaa301ca28fa00cc01b000e29d401683050e0e244c60c8b71123a1e6448d88c31816244456d8919163631d47158003002628dc08a8a7700320e3415a8841034e565c0a981a1208e175c03e8a090b4a28dc0098a6f017e0d043b586a927b2007c0708a5d087a110c29341538006001c016801300360c143838913123238ac58d891b118630645b88a3714ea045453b8019056a069cacb869118ea2c5c0a9817f8d5214ca0a9c60f003e369431b8a5c8033000c003802d0026006c1828707122624647158b1b1236230c60c8b7112222b6c53a8ae7022a29dc63a831f06460c8482885690b4e16942d58a6f134a00644c885cb0f42062c1ba836d1412122408993f1058a1124246803b0c1610cc52e411594ea191447e894909e207c200dc007005a004c182870712262e7c00d8b6109c6244456d811506c628ccad58fef09fa16942d383bd023e29543958cfb129205363c085ab02631f2c30c4115805a004c182870712262e7c00d8b6103e6138c48c8e2b0006177c3ab802b0ad616ac05a84fd077a047c08a8a410b4e1cac4a48dbf0bba1e044cc89950b160a3c35891410de613541f64115805602d43838913173e07cc4888adb01ca045208fc003005a1a44366811f208d04563838913173e138c2b584fd0b562d844888adb123238ac30185a701ea0ef485689f910021bbc6288a6681cb16ac5cf95ab16c2138c395894919f61e042d287cb01ba445c10840df8e0e244456d89191c56244c5cf8d4b01ea2c62042c14d1c2e0c84753407589c61c1c4898cfb0e0e244c4a48b9f16c207cc4888c6715b624647158075133202142c58d4a80eb138c05a8fef071a15cc19087b68037001c525802d060a1c1c48d88c3122630640018013003602e453b8075026a06242b8832317b6172c15a88d9034e10ea05cc003005a001c34886cd1cae414c9dd8dff022901d651b8a4b060a1c1c48d88c3002602e4040840d08360a0c03a815d03064bb4285862914b901d600985a712ce1c1c48e879912222b6c48c8e2b12261d4437e80130e56155403a876b0f621aa42c5864e817328dc1828707122625243958a4b12ce24743cc891115b6180c67d80b900e20d14667840b058a0a5c06a82a88173259c2d38707123a1e644888adb123238ac4898c19017201d406f83212b3a0ad203ace9911460e2c03a40df8e561c1c48d88c3122621944ca87b1134a31743ef858b0b96044c0928375071902e62b685c5013102163c289991322162c4ae407d831603dc45180638f02084200dc02d000e02e2001c0030256006c0168013000e092c0b2818f0ad6138c12781ff0002018c03585ab0b4e1ec403e88c502fe2ea4061407da64e2e74110402783a608940d2401b800200b40018007031e006c41e88f70026063c2b584e30496009c035c0bd0646383a013c1ff0026063c2d385ab0126180c095824f00261d5c01386450d9a03d47de880101be071c3d881c106862fc2013c4e30256093c081822d05d6257439587b112062324098401b802615ac271812b04962e7c0f983b3203e13f40e3812b13ba306460781ff0442006c2e985e90cda040c3668665043a06940e181c50c3e18c4129400b8bae17643c0800b08c221bc856880107a500765cf81f316c21cac0a94003805a001c3978003004d006646e821080070c1400987070762244c48c8911123a2e7c7158b1b15b61e64001801909c607cc00e8a51147a) (q (ReplayFast.packedGroup 6 0x45945428a0b14de0a441a687270d5a02ec46794350f62243c11e87f9111e0ba40dc85050bba067c9fd8658818b1d0c05b40af8172005400081e30012000c1b480d303361c1c48c89111c562e4ca6e80af0132509a057c00900060dec34e8f87071d029e34880031f060dec0284015801200542d4807d81e201f40dd856080fb000c10980f10e860c6c2b0402d832e02ba00ac0b9002a0fbc28c800103c60024001836908ce1c1c1d889191222246c7158b1b1726302c0a5802d0e4e16cc2da809d09ae171c5328a35140e03dc6cd852f075a27a2016c379218100562d48015001218ac001802d0376158419a827501022f6c062841b01c500b62fd801b8d3a2f6c2b08174802b002431580b900021c1c4888b9302960d0400a81bb041206ec731800306f62f6c2fb833d0a2e416c18e401595a217fa004c0b9002a2a6c3938a3d1a8e25cc01680eb0006000400d8a27253e045c4898919122216bc2da85b3269a303c5cf8e2b16362b6c4ca89911a064e7c3e68a99012200244e28fef01ba0b240e2821480372a6c6a380eb00060da40f185a900fa039c3838919122238ac5c98e5d269a006c04cc4d70139006e54d872712e6006c9a1811480fb000c19a84730ea619b470f840f14c5005605c802d01d6029c0018001253e244c6078c19002a0024072807d013103965b8800306d21cbc3939361128d0056000929f122630645b8875100060cd427a806b0b5211cc3a980070cda29044eb86f90b660052053c0b9000600b40008705122624443a88b930b52029c07380e502022902072c7051226303c3a889111726000c60c8b710b52029c07383690e5e01f437c86fb128e06bc0db848b0ad20ba494483830bcd01f6382891318322dc44888b930b6614742da87b1132a211c03e40a78006078c239814b000e029c2078a6680fb30645cf91d3139a56c441d800b1381005638289111726147456d891917c238ac4898c0f00060da4397943d036a0bb43d8922b0282211c197823917fe014c0fb86f71f6e10bc00a406b8e0a244c3a88a2b0d5a5684936866f0b6616a470f8b40805b01f494f8913181e00b40358a3d0133517c520406b80fa4a7c4898c0f005a24445c989191c5630645cf8f2d000601ac00483b10b6a16cc04c8d471536283c5138e5d0176340c1a69049043502664898c19020228ac2438a1280d701f494f8913005a1d44035934d0b5211cc003935a80d716a4239838700d500b603e8099023a01f404c8703122630642d7802d269a29bc5118487141500b603e8703122630642d4820d1e5a246c60593b512322c6c5cf800306d21cbc08f802d141e289c072908f1aee2a6411e890b020900b608f807d0e06244c60c85a9041a3cb448d8c0b276a303c00183690e5e043450081b501ca251c888802c821b047c03e8703122630642d4820d1e5a246c60593b5173e303c09486fb01ca0432094c11f0e06244c60c891117261474243807d0e0616d42d4820d1e5a246c60593b503020394514411f80fa02642d4820d1442039481e8a751196022a08eca3d146e280c50d80bb05d90436243800306d21cbc5148ff3119e04161748cbc81cb000c19a8f2d050a5224072810504b903960ee82730c420a8a05fc1190b92014203ec0b900fa0004383800301ce16bc05f8a8502024d3205fc07d00021c1c489891b0172000c07380bf0b52302c3a883b1023a1c9c3ac80e50219047603e80010e0e244c48d80b90006039c05f84290b52302c3a883b101ca0fbc9a1810d020204560148a988203244c607866f0cf60402086c00306d21cbc54d8129154503960008631082a0bf4064911d06b611547a5803701ca56848818a0e81cb284c33b80f880ff2d8c2f6911d00fe0d9c1ad40db823a036a05fc00300fa16a405c819701ce039405f80ae81cb16bca3c40bf832e02fc23882fd0a46447409b835a817f12e488e82fc817316a402b40af8a461494057911d06b5015e0508003093611c456980690452015a050c003066a04b4a7b407d80fa02642d4847304ea3a4c430808080fb01f404cc5a900060cd4144407d80fa168c0cd827507b2144a03ec5a300d716a4183402d94223d145074009801229ca00dca0f1596298a00cc501193a02d44f6400b80060da439780b5229a0adc11e832e801329dc073931e800f159cad040058e12244463385bb12262e7c0f980c315b6219460c8c0f1b7e474c2e880a1036e1a1415c914d0bde13ec3c287e1111616dc16d4003803200b400980070016063c27181ff000215ac0028e0f017602d4001883d0016092c01680130b4e16ac04985190172059457389910f9a026406e81d30591000e0168013000e002c0c784e30496000c5cf8c1909fa05a43d240058032000400581ff00fa20f442d88bd11ee002c125802d0026001c0c7856b0b4e16ac19084e300d6093c05f80050012024c28c80b90036059426a88130b960db493440bf8016092c0168013000e063c2b585a70b56000c348832109c601ac12785df0132407c44f8839229a069c036904709aa172c1ba817f0de90266005824b005a004c2d385ab012602e40b2808115ce0e8417d407d800600b4005824b00321a442c683210c8a004c003818f09c607fc000856b00d6093c2ef872f173e407c27e84ff077a0ac408f816500fa071c1e483bf11ba1eb470b87a90802) (ReplayFast.packedGroup 6 0xedc31b80410ac2085c10c81a7050e48ac4b486ee811f135c8ea9063029e08ec4128ae5139256c2016c03d000a006c2ca802c80af00f40868004807b0144075800900162abc52380010e5e00f4395898714fa138c0158707016a244c488894919f62b6c3c085a50e1d00f601e8caa80a300240058aaf0002291c002898700060da43978a191bd2244c48c891b173e30647158b1b1816014402b8a31041a4e7c55481fb14da135c01c82f723860ef40478a7d119e50d41e482e91b3a26d465e408f80060cd423982510ea6145c5ed905b02a20e0418e4057801228646f48919163638ac4898c19173e002c52380050bbe261c0f1805714fa233c05d9435034e08f40478aa924a63bcc16781b90ff21ffc4e495b10f59023e50c8a7d017607ec3158197011e17fc29183bd1755015e028800900162abc000800508e6034c53684d700ae2aa41c184de80af00142398003016e0dea028c009143237a448c8b1b12262e7c0058aaf148e00142d295ab151629f40288a31273e2aa404083e1018901460048de912262e7cad58a7d148e002c55789491236230c48c8b1b000200144c380d314da135c06880511552494c47e84df1de613c418840518012002c0028de912262e7cad58a7d0b4a2a2c315859b000a00240698a6d0cda387c017c6a923c203a2005c001000a00240018691005e1c140508275122615a45cf800b14fa138c27e83bd208e120448f849726f612fc1f2917c801700140508051001500be00580eb000a1a440048a470002000c1b480a714fa0284383891b1186244456d89191636244c5cf898703e6138c015856b09fa02d42d385ab077a37fc2fc8aa90c6e29b426b83bf0b4a172c00f81d11359002e0028691000200245238003143237a44898b9f1832037453e80f1014e083419a81611cc6165c11484c126f60f9423a836b2b1638cc1268394800b00245508987148e000415e89131222246c6078b9f15b6230c0028aaf0be619bc7008057017e29f4017800b05e2566c5658a8a817f2a8455780eb077a303c702866f1832261c0018369015e11cc28792cd0a7629b426b83cb002a0514a5a40af8cae303c3378e01035e252429e84e909e2053202bc0091542001455782bd1226303c3378e01035e381400085f31236302c60c8b9f148e261c50c805714fa1e44467800b2b6236744e692348017303c33c867b18321e344ee884b0015015e0048a191542001455782bd1226303c3378e01035e00042f983bd0cf6381448d88c3123238ac4c384f5004a11cc10783d90a2d00964a488050a7a13c44ef89990f52219c06884d707a100160048aa1004a015c3228009057a244456d891318322e7c6078a470002261c00183690e5e014453e83b303e6138c1fd856b14da02d470c85ab0b4e27740578a8b128e0012057c0eb130e14645658131167e2aa2028c0030e3232aa012c0570012286455082bd1236230c4888adb123238ac4898c19173e000452385a52b562a2c53e8051146202bc2969489004a2aa2057c0bf000501460048a8b1542261c0f1880500a239b405782f080a32a844028645130e000c1b48a6d00a2135c30180d1002a1a1446e85ab0b4e084407a8974815f19b400183690e5e0cd44b68753034e398c1148406802b135c70f811307164d04572400980022edc00480af023a038c2d4801500060da408a85690ac208bc00083b1025216bc08287070e4e16d42d985af2362244456d8919163638ac4898c19173e03ac0968fef023e04dc8b2815925b62b2c51f41378b66147409889a5017a56c482489cc820b04145658a6e825b16bc8d8872714362884511809d0a3a269456595b11452278c574412980021c1c48c8b1b076210a45208a2b14ee3fbc2d785b50b662a1456583ef21362a8c2eb81cd0a521132004c00306d2047400080af0e0e246471589111726038c48d88c3022a15a400a80eb122630642da85b3025246c409687270b5e16a42b0822f15b60ec40048fef023e135c51a851d010226941d080bd2092007a08fc91b1186246471589131832047a096c099143d002635687270e0e24445c9891918ea38ac4898c190012177c00183690e5e28dc46c8a5d144210b428e86f520c625b43d881eb10ce316a094c001145629dc7bd811fa086172c4d680bd027a0ada08ec0af000616a40048213022a15843a185f4822b16a4080800881431a440508002821b11cc080c0b704e903c62398003014e41445dc83e904fe120206ec0bb119e50d418f80dc818b561c1d5402d8ac209d200ac0af002a3cb4383891b18164ed44888b93123238ac4898c190012000c1b4872f01c616a42da85b3005a16bc8b2829121c62a145058a2314de0d343ae80bb119e50d46819049018a26540d382e9139a224a016c0af002a038c2d985b50b52002408083ef01e215a40168429020a3cb4383891b18164ed44888b9312322c6c7158913173e407c0869503147e290450d84e5110a4dca086c5df021a284c6648a10821b02ec7898505059e1bec27283d30a3a39fa082c205146d0406057801500120396040841b2b02065c29140e38012000c34885a9014302842b08471061e11ac26040dda0a2069c2b48403208d02be00485a908e603c200ac1e30012177c00183690e5e000400a83b1017202bc383891312222e7c60c8751172616a42d785b50b66)))) (q (q (ReplayFast.packedGroup 6 0x1c1448885b3122624743cc8adb123231d47158c19130600245179457016e29ac08c84d7208616bc54480b90a62148c1f98deb086e02f452c8297021e16d42ae837f0646012205ec0032086260c1b48a451aaa48ac15c8995028223744b690d28173000c5358a2f084a2b1493a40b7800616a43828913181e1d444888b930162002413285af151202d62968f268163000c54f8aad26ee10acad091b104ce12cc9fd816b1a9902b61328080814f00143438579096d02860b183da81370d1c241406f9fbe3a5a00ec0050e0e244c5e7873b1aa605148938c19181e2dc42d78a23036a32447278e968013000c004812b003a0acc00181ef031e004c0b285cd0d02000c002821f03dd00760008003000a00240c7812b03de1a042bf873912623a0400e80132b56001400181ef02ee0ca4021c155038d007600180050012025c09581ef0d02063c2bf873912562e4c4998e2b12623a04636824f003207fc2da801c804300141758902803b147403c800b11ba111c2c383cf09ce02d42814019865606dc419400b932a05f425790fc8013000c004800b14e629ec78780430025002e00280030012002c4b98a9f26ca2a6438184cb17a2244c5cf8bcf203e02a43d4801d0026000400c401d800a138c01040198006001448d88c3153e244c5e7873912e62374130887312222e4c48c8b1b1c562a8466585b5172e16cc2228269251600368ea844c8017002c000800c8017000c004806f122624445c98001000600144c180190026080412380a0801300040018005001229ec53991891496259c23187050b0615bc2c28913123224440098bcf17c22e4c56d8a7d224e16cc46e80e7001616d44ca4009801200040018005153e4d946f08a510e0e244c5e783f117ee02a426d801d0aca2a8200ec003153e24445c985b30b6a53ac222400980020034000800300de244c4c180190026002200cc00523a621945cf84e30ad600ac0f9801d0186169c7f78e19078e1e143f0888b05b50026002800300de244c8e98911172630645cf8983040216cc02c8a450b6a14744ca89cd1e9256c400c8dbf203a002404d40a1800600143828913181e317c4888b9312322c6c98b8ab5154e1c2c3af89230b9a01840b584b50265026e0018acb142d01360168912801b1c1c4898b9f1832484c0268b71001901660018058801b0014383891323a60032026c6fd0ba6174402680b0811f000c522407d800a0adc61d873e80f300141968589017a3502030c0050d92533a01bc005065a0c2c5e9402d800a36fa00dc5cd0d8e3022006c0050e06244c5e79127181e2f44a5388c5139220ea005c00505c619f450d4005801a000e00280030016001404b80370035003e49f89411ada38ac9cf8f910b1d002e0058005005a094c0958097003608b439382451c0a092446481c70b5e2d4459a81991cda003a00dc0050036000e0de80028037002c03c800503fe025c1168727005a094c000801b02ca026c030401b800a07fc0c7807d012e08b42d4802d04a6000439381170206000c1b480e5010203ac565841b038e3e4426b88f911fe3a046b88e6f11863554080801b0ad217f42e583bd011d026e0c784e509ce07fc0168253045a1c9c08b810302ca16842f181cd1bfa028446b88df069e0bec4c88c19102a06a43d09435200901f60018e4b001600140c781ff005a000404b822d0e4e0bac0818253025606d41278245022e44d47028fab0b6a139c27288d311ee16cc17d88391a0633dc05e89bc80f3001404940518b9a4c9c18985e6805b00140168092806b138c3848f13122615dc2b98c19286a233c11e87f4805b001400181bd005a001404b800b048a08b40818003000207fc028818f0136059405081c70c6e01f417c80350a6a0edc03481950b5a055c03c407d800a025c39381650baa063c0bb803d00f9028600282bb0459026e002818f0c56026c0938ad48137001400181c700ae03ac17c91e1000a07fc2ef8097045a1c9c12280030136070c1bb83b519e5015e0cb948880a300140168097006f000c1b485a908e6080a016c0050256025c0058245045a00b40c79499038e0bac39381030a32093c00081ff006e059409d8dfd053e139c272829323a616d417d4037800a063c09580970e4e2b2c3188177017600f420a82fd019244741ad84551e96568401b88e51cf603e201ec4e30ad6301a016c02d08e60e1c183402d800a095a00ccc0f173e36fc7a495b10031002e00280b9012d00264e088dd015a06dc15c4005800a392c0014005800a00244c38a470002002c5578051007a00b45188705122624645cf8c1916364e7c554810d14fa015c31480a101561a5c1098003066a2f6c3a18195025e056a050c00306d21cbc15c838d034e06c417484030bfd015e00480050016014401e802d155e28c452380010e0a24640868a7d1236230c4888adb18ea38ac4898c19173e000c19a80eb130e0da453684d71ad2470c02b87530ad2172c0af808f077a0f243008cf1034e4e02047c4310a0a12d405e89ac80af1c1448c8e2b09ae470c6b4891115b6244c60c821300060cd43368bdb0e86387c0898135032a04bc357815b01560ae482481e512b226e2016c03d00a200240058aaf0002291c002898700060da40f182f900ae29f4383891312322e7c7158b1b005a2aa492986c115d23bcc0e1808f14da) (q (ReplayFast.packedGroup 6 0x35c47158b931f6e07fc0c485b5137a002c35488dd00de0f2c0e341119df6067c11582771a4503fe09580f1015a1a0404b824f03fe069411682eb048a534c07f85b50b6639b40cb81c709ae0444086832d118903fea698681127e24f44a08c4318da38ac4e38d2101fd06960ff81e3015a1a041b480971cda071c0cd819f126224cc4958d71003238ac5c98d551a42347c0c486b90fb6057a0cfcd531df615a406d419b83b61b441ac822b2349065e36187b1069a02d201ec2a32ab90016002803c80eb001403a40c7800a031a0c5c00505410626002851c805300140144183800a0ab20c0c0050af505fe00282e28007000c18c4175800a33ea08bc005022d05b600187d882d3000c14d4163800a12da0b0c005074d057e002843482b700145cb4159800a52ba0aac003262d054e00195a682a300143dd414d800a31020a5c00518f105160028348828300149ed413d8006113a09dc003073504de0018f24826b00147c44133800a20ea098c00517a504b6001945a8253000c13e40a9800a02a2093c003084104960018412823b000c1724115800a3502089c0052a35043e0018ce4821b00143d94105800a33ca081c0031a8904060028ef881ff001444840f9800a3602078c003056503a600289e881c7001409240dd800a35f2069c0051d5d0316002928a818700145fb40bf800a2b3205cc0050fcd02de0018982816b00143af40b3800a1562058c003155902be00181f8815b000c0f740a180062962046c00303d9022e0018a1680fb000c53d407780062a9a030c0031569014e0018a6a80a3000c5444027800628ba003c003000e005401380130e0a244c5e7800909ea0144531805b0b4a05b2028c00500062a7c2b7870512262f3c22e897317ee029c2bd87a910d6237448d88c312222b6c48c8c7509ae16ac1088c5b0b9633c4077911714790116589808d0cc9009e003801515322a84a9c8003000a2e5c54f870512222e4c0b58913179e2fdc48c8b1b1c5625cc2d985af094a181422287a9251609a443a800c800f000c00a80070026009c2768aa6804f000c00280070026005400485cd0e0a244c48c891b181e2f3c7158c751636230c62f8053264e009c0f68a59008a29ac028852d0725009e0298015004e001a028d08302d9009e3828913181e317c0138003000a004c382891312322c6c60c85cd148a0d440128dbf1f1206bc2788062804f0da43828913181e317c48c8b1b1c56009c0018c5f1c5617349c295a723da275c0284027800600141b48c0f264e17340098645148a0d446df84f1004e135434189d7088e54f437b40278b9a1ea43d689df103a06bc01340538a0e001a00dc50f0a2a15a4055807c800f000c002801504021c144898911179e1d4456d801b154e014c89384a508c630542d98569000e2a8c06d825b139650f451f401b800a000c00a87051226303c62f89111726246458d82010b9a1b1c00d85b503be00145e79127094a302200dc003000a080400a870512222e4c48c8b1b00c217343638e2b12260da400d953b0ebe248c2da87b1121e209443c8c0d011636fc0a7851a8037001400182010e0a24445c989191636244c6078c5f15b62f3c89384a50035014e002868b0b0612da00dc01b287a34ba012c337057100560018005004a00540298013153e15bc5e985652725014e0018005002a004c0128a9f0ade1422012c01500261c144898bcf182a000c382891318322dc44888adb002a002427a8053004a01dc72881ed148a028420e93d51e01028674d922680ef013c00940258006078c382891b1186244456d89191c56244c6078013270a320455693770bd219ec0d78025015e2912029c0030e0a244c607891115b6246463a80150026002451794571c0a2ab436680531f6e0ef417680ab009e291403781191f7202e2037cb771dee0702029c003181e28bc7028aad0d9a004c3368665009e467c30f81c10231013e00195768093000c91381c301662fec5224015802a00760018200802b00242d48015003a078c0298049000a25cc3828913123224445e78e2b17262fdc25285b3015a298c26b806b009e12dc5668d1f0b062b92035c0051ab901260028015003a078c8c486810091014e001938500a6351c70f85af14c639b45404053800600149c281e32312012623187050b06244c48c89110b0a303c5e78e2b17264af45fb87ad105610d4290401d800a00542d480090e0a244c48c8bcf1c562fdc024801d144e12942d980ad14c6135c821804f1aa6160c2da8444809f19b4343844502ba028200ec005009200543828913179e2fdc60785a9001213d434094d124de1cec19687a911ba21ac00e806f1c3e16d40be401d801213d42148265016a0072024c003000a00543828913179e2fdc48c8e2b181e16a400484f5270a136c95e84a50b06015444780491536079c9d34049800a1c144888b930b66244c5e784a517ee24645f0806b01fe06d43468f94802b000c00280090b52180c4c18a9f0e0a244c48c8911123a303c3a88e2b17262b6c3cc80b10b6601240f180ad14d6135c00a8a59069216d403b87b1101229147928bf30a1a1d7c3738326802b000c00281e30e0a24445c985b315b6246471589131832260c1b48a450a3a355403b882b016e1bdc21a804f00a6005205bc00506d219b4342829d086a55d2024c003153e) (ReplayFast.packedGroup 6 0x1dc05b85ab00963bcc02085a709123a643f540418f5a1ea43ff804080971aa40a981491a9100fe03b87031236302c4888b9312322c6c71582ef003a055409e8063069e0d342d9809d0b5e26442e387a110ea00fc060844c805300a400f92fb000e012c009806514220ffc4898b9f2b56169453a805b150501961b4801f0052012c009856f0eae4bec0038705014e058c09889131232244448d86890ce20cb44328e2b16362b6c46183b10b4e1eb402a878d0f52237442a8879111e1f8c13085a5005602cc0328ef3026a16ac4ef80a50f0901060dc88f10f0900a6014801303c6007c97d80070bbe15bc02083b10e0e244c48c891b179e30644328b1b118612940618efb1e42169c34387ad00aa1e343d488dd0ffe223c3f185a5150628e41308ef3026a277c0dc845f01c60ae2020c02900261d5c00f92fb000e01043838a3f142205b44898919122219b434486710d0e2e7c5e78e2b15b656ac25285a70b5629d407a89cb1f063a648ea8a6480830ec428c8029002615bc0f1801f25f6001c2ef83690e0a029c0b181311226246448d86890ce20cb460c8e2b18ea2c6c46185a711ba23143d680550f3e209c43982610fba221c3ff886f0056039c19c804109ae053c57085cb03a206cc01d40c1858203ea014c01d03c6007c97d836907621c1c4898911179e2e4c25280c30b6600a451f92eb0b6a539c4e540298e0e24445c989191c561acc0ad80290c0a0d34039406988fa160c6a9866d04aa01a409780c080531c1c4888b930b66246458d8e2b0d6618142d785b501322374606887304d2113200fc029003e02dc03b80271e7a1c14489891115b6023c0e693f10592059c062801301c2014427485b705c200b2070c01f011e00a479e80770e0a0314003802712322c6c9cf80b10292017a062cf3d004e01dc38289191636244456d81cd059203240aa86151732016200fc0290096004c180856f003e058c336867115464fe402fc35d0ed64f640c980e100be0b340bc401f86d200a402580130ade1d5c180870502c604c405389191222246c344832d1c562c6c56d88c3003e0ec43d6805511ba215443c82610b4a02ce2d38a39144607349f885ab089a25f41aa401f80520c04382891b1186244456d89191636244c43280eb0096004c2b78131065a058c3448671014e001c28c83b10b4e01543c687a911ba223c3f182610056019477981350b56277c00f80a588be265405980a5222d019651b805b80b606fa025c01d060201942d7804a80cb28fc5148117006e05c42da85b313961a1c2c1816280970c0438286b302b6244c48c8911179e38ac58d8b930b6a16cc25280c30c0a0ec44d88055018a09a443c800c805303ac00080290026019405b8077011e1c144898919122204d458d8adb06ba03c407384e30ad63fbc01685a70b56169402540f18026013c29885250a461dac07083f327b204b2032c0290026000400385df03c603ac2b783b10e0e244c48c891b179e31d458d88c303023bec2138f210b4e1a1c02a878d0f522374462886f10f2223c3f187a1007600ac073806507522b8469b402b8e0e244c4328b9f09c600ac27e80e302c2117a032c5190b4e177c27a853105fe2b845328261008328d422685ab03aa1ec2014c001000e078c1b4801d008202dc0aa807700c6023c0ad870500a60d3c1a68919122218dc2d98e2b16362e4c0328995013a3bcc07385c31fde00a42eb878080e72374572818b0de9010600e800107621c1c4898911179e2e4c252804100e6039c2d7933b14721a1c2da80c325d626c2039c01d06d203ac00083b1000e078c1d48072808300041d881e301d60da402080738e0e244c5e784a51236230c4888b93018616cc0398a3f25d616d44d68139139501ce38389111726246471586b302b6181404c810714690106000870712262f3c252891b11860ec400380eb06d218dc020853505fe0334073857f026216d419580a9136233c412d85cb030a13247e4406f82b601da031c077003a1c0c26b813d12320abc488401980260144058807709d20062010c8130c25006e41882b8803317540264009800e04ac0058013015a30544998e2b126224ac340824f0012092c1688833035e00441168021032213c427780628023023468982830239002600380ad02561a040058013182a24c400c89331c5631b4495824f00120da40088165003608b40108e051f5213a427884ef035e06644cc88251cda071c6908d1f0d620a6200dc007001204ac005801101260594366864506d202b40958013182a24c400c8d710eae07fc03781c70036078c08c85c8803730544998e2b0d02347c6908263126235c46368299104a200c4278883064e1b2c162807306a900460568013182a24c42e68011033213a405c4011802602b43408c15126231b44998e2b06d247b49188d2d1b1235b47aa8011038e0ef400c824f24b60b7400d832d19da0c4a008c4d70021006e056852d0035002e003812b001603c4004824b015a0b4404980ad012e1a04256893112562e4c0a289370f320d2c4998e2b18da0504738824f1cda071c69086b913222df419386df03fd002e0038093000e02b4095868101e2025c127800901fe094c0da90e106560cb4005822d048a381460788f70b6a26f2005c0ad012e1a0412981b521c20cb4195824f022224c4499892b18da))) (q (ReplayFast.packedGroup 6 0x45c0828341069e007c0c7857f00f2008c19885b32116181467f4023839a1acc011893f127a35b45e790c51ae6030c05485d708020102011c6b30b6600c44c8802110ea24c46b6844c803f06fc001824f015a03f41f39041015615a408a831f065a0cac08589a50462040418e866d0a860254300824d00b9006e001809303c6000c015818f004a05dc0ff8003017602b42bf809702ca1acc127836900f2006c21482d7004616d447c8931003d006e056857f017604541958079012e0594359800b0bbe093c01d868701524f8c49885b50b660d347408d6d0036243ca99901f0efa21e428d89e30c2d01062bf86b300761a1c26a810080771acc46288dd0f5200c4435893f1ada031c77989c8804b000c056802b031e15fc0f1809702ca1acc127836901d601e401d81c709ae04042da86870d1233c446e85cb104e230445d8e2b1726009201dc003015a093c04b800b02ca00ac0c7803b03fd00c62da8030807701e42bf81e30d660da401d88f7127a18140c480730d120cac8bc8237029900ee21480790afe1acc2ef8bcf0186008405488c50f5221ac2da8031127e35b477989c9005a031c2eb840080630624351402b8006025c2d4800300160ce40158177015a05940e38235045a135c0f180970d66093c1b481ff004616d40c485b3016a1ec404e88f911ee20c45e787b5018601a4462402b800603ac056816500160ce40e38235045a135c27a81e3012e1acc2ef824f06d207fc01185b5031216cc05a890f0f620274437879d11f223dc01d8e6f179e01a45704023838e135c12780ad127e24f44a08d71179e38ac02084a501860d5c3028ae4802b1c1401b891312222f3c60c8b9315b6030c5b88014803f062402d4015831250f40314003804600ac009804f0056004c00f8001002a008c04786030a3200c4045800312262464488891b173e38ac63a8adb1816230cad5807d03ae16ac02984d70082011401385a71ce501160098b9f2b5601f40eb8053008216ac60c85190eae02dc30181e30b4e26445be88751f26011407780f305920ae40ce81d8808b169c02087510b9603dc285854f0ada04cc0a3823b01ea19343238175029501061c58974806300ac0098023011e007c0008015016e0da40758acb00a61c0c26b89131232244448d8b9f1c562b6c461803100fa15ac17a81f30b4e172c2d583d680632b2c029870312222b6c48c8c751c56244c00985df09ea14c495a825b164e0d7c01382111e0214942918869016203241f98949059210c421b83d503d219cc37b402b8046016400e8023011e007c00080150c060da428c802b0116000c48c89111c5631d45c98adb0b6606242da89910f6221d4412803100a6135c82a8027004a1aa494e81c301320b12018c00312222b6c0008015011e18a420a80651db500ae28c801d003e0004011808f0c0603ac56580530e06135c48c891118ea2e4c2d981890b6a26443d088751f2600ec4888b930b6a16cc0c4899515b624647158913183203ac1b4809100fa047c2d980b7138a15f40d880bc8047007c020804b000200ac05280010096007c020802b0e0e244c5e78b9f002a004c77d866d00460d7489080711e4256ac53b86cd0089008e0098efb0cda004c0408023008e0f84ac58905075500ae00080150026075c383891312222e7c5e78adb1df600ac31481d7082a4b1431181c300624fda025c04b01d60104038c0010e0e244c5e780c30026060448d88c30762007c1b4856f1df63c8434388dd042201c467885cb0aca3dea052c0130e0e244c5e780151df619b479085a500462a12025c0410026007c000801503ae2b2c3838913173e2f3c015c1810ade109c77d8f210b4e1a1c0158bed12cd00ae02a88c5111e1f740158f4080830004020801d0e0e244c60c8b7112222b6c5c98913179e02cc661404180021c1c0258041003a244c48c891112362f3c7158b9315b6302c06093b5014903160408367093902960598a1b146a135c82185b50149030600f801500825602025c041003a1c14075801f06d2244c48c8911179e30647158b9315b62dc456580b3143628d426b8227208605ac0524041800200740208707003e00544898911179e30645c98adb16e2012c059d2eb287a029606184a500d716cc4ca94e711b901960eb8b65038600c601882c88097244c5e780c312222e4c48c8e2b003e12942d985a9009628d426b81e306d201ac2da8099132a46c446e80691481012e0eb807f1836039a020c01d0e0e007c1b489131232244448d8bcf183238ac5c98adb11862dc456580eb03c60104a1e817f0095018e2de80a719fd012e0a880c301d6012a02dc0c3004202a40be8072809716cc4d889ad0271010651a84d7013a089a01fc1cd1226244406b802d15b61ad406c82c8805305642618708804b08ec0af86f48043030c05480f911b9007e00f8029016e01dc045870305de244c4888007173e2b6c0478021004e073409282c90192033c065802500c2004cad5807d271e10fc0b940258e06244448c8b1b0b66242c07440218052023c03b801f0e06246c4618c0b12222b6c48c8b1b1c56244c60c8b9f01160bbc003836903c600fc00995ab0b4a04d403e805100420d74676823b09ae0ce402940218026078c1778077016e01040688187004a16ac2d384d701ee1df429780208083004c0f185df05de) (q (ReplayFast.packedGroup 6 0x2e4c05f845d018605142d98d550d0e050c67f4005800a003402885af00060c14002800f00fa028400680510e0e244c60c808f1f8a244456d8cd5173e02dc00385df0016180c030801300ea021406f400d800a003c03e800d00c2004c271808f0006028405b8305000e177c38289131232244460c802d1c562b6c7e2801100a60bd400a894d118a005c2ed81750212266415c80190d5e133489e4019918a01b406a89d4802f02dc46e88ef03c6000c050800b0c06385c4ae810f196612c43654015800a00340308013001e01f4001801100a60bd418280a10e0a244c60c8fc512222b6c271802d016e001c2ef801506421ea43fe8017016205d408481aa802f002c00191e1009100560018305000a00340308013001e01f4008805305ea02840478705122630647e2891b1186138c01680b724560f7c2d381a28023000c1828005001e01f4050808f0e0a244c60c8fc512222b6c00680610026138c016800b016e001c2ef8629082a2b2c9628623011604ec05881c31aca06842ed82c90ae600d406583fc801f00140078051002207d403040118eae0162007c003060a001c002800b001a018400980110102103400b400d801600140478003060a1c144888adb172602841a387d5016a070c27c4005800a004c0018305001e0c94006400f80060c143828913179e003c519801514b6000c0088f2114a9003e00183050e0a244c5e7891115b62e4c4af801314b602cc519400b8016003c0ff8165015a000c168824b049e0c1400980110a8608b40b480bf0baa1aac49880b901a635b401984f1052a3bcc89f81831035003e005801d0026006403e84e3003631f4008800e8033006c0018305000e002c009801d016e01dc0478c7d003e014400c84e90052052401f80531f06009a00fc01d0036002c03b8c7d12322c6c0478013122604d43a880b7003e0c84191801102a602c40078ef309e2020c4cc858b024d007e0018305003a023c00d807718fa244456d8ae712322c6c05b8007071a210405580fd00a6007c0a9812d001e3bcc0518b7a803f0044005401d8016006c1928003060a0034009401b800602845298a33060a1c1448987510016246458d8bcf0186257c01b8013014e231440b801b0022295200dc6ab0ce2044c3608ef3044500460018010801f246458d807702a604b40948609009900362b781308017000c00e800b015a093c12582d102ca1acc0ff82d308b22d6405a8da3015613dc0768569031e05dc84e8092801700740018305000a000c09b806e800b007400183050e0a244c4888bcf18322e4c0618b71094a16d403592eb028a28ca001c001000a002c0098003049e02b41b4856f001a150c77d8931126a3a0441888c30036063c2718cbd02ee010c2b7901f09c632f403c84d725fe003c2e585ab02420ad200dc0030016004c0068009000a024c1ae80812242005e1f0849d020611e43158067093201ea007c56f09ae4bfc2e584fd0b5633c40c683bf035a09e2006c00b0aca001600181650016004c056856f001e063c271800d000a024a006c01701590016005851906ba004c001800f031e138c056856f00120594127800504a6006c0bb8cbd112a226c5cf8e8116a238ac45e89310b4e3bec010887304c21dac9ec815d132a0a340e5800c8037002c001801309c611240b980ad0ade3e0402f83bd1659001600580130006003c0c784e3015a15bc00485df02ca078c0ff801b02ee02240028023197a176419588950efa06e456d80cb0ff216ac2d391170f61006e00180ad00160d74009800905f2006c0e3805f0cda1a4c82c8efb225e065449983951c560a1c68f401b86ba033413d40178a8608b42ea80dc801f0024001800b0486000c0b2800b002602b40ff800f045a027c11a82530672071a007c003001602041f08017001e4e3c0b980fd0a5a428c0ab83c0801f02041f083a106ba13d400980ad0ade177c1278339038e135c3b586a927b23c1c007866d0d12562c2fc81a7040e082c0a6831f065a0e5402a817b02de21bc2e5852b07aa22fc1f98d2a802f02041f08531133e416402f400f8d0e134c080400b8006024c001801f001e063c00d800b012e00940728003015a15fc04b8acb038e135c2d481010cda005c2a1402580061aa412285a9054e4164199812f0079008e05d857f0229007e00180930036002c00180ad001e063c05781ff00f200bc00f8057012e414c5b281db00461b8404384f305f9008e2d4807e803f000c05680970afe0da40758acb038e135c2d4801f0a864cec9f189350b6a16cc1a688c30ac5007e17c819b01b6005c33683dd06824f8a007c0030126000c005801b03ae071c00f825309ae025c05681ff022e009404881770072003c08080230a85003e04b81ff03ae071c26b824f015a15bc2c18585018a150c1168d21021a003c47c832b016a39bc4e88436804b000c04b8245004716a4062401f8006002c00d8093012e16a431580c5020636ea00dc003012e048c001801b04a6025c0b286b3015e02b400f81770046063c2bf80bb03fe07341068115020a0c7c1a08399072e38cc08d4023803e000c00d8253012e059435980af001607fc10681cd020a0d040df8003015a03f41f380ab20b6428c2b48115063e0c741188396803f1464001801b02ca094c04b86b30016177c057824f015a0da407581ff039a) (ReplayFast.packedGroup 1 0x20014001808d000e025c598800a800f1d5c00280030496093c056800b0c0607fc169800916b204fc2ef88311ae2026c42d8859179e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h47 h48 h52 h56 h58 h59 h64 h89 h93
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u29 := (R u93 Z1428 93)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z4015,Z982,Z982⟩,Z1760,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),(R u56 Z2764 56)⟩,⟨⟨Z556,Z3832,Z556,Z556⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R u48 Z746 48),Z3934,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1614,(R u48 Z2342 48),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3531,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1017,Z4037,Z1017,Z1017⟩,Z1795,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z373 1),Z3716,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1200,Z4152,Z1200,Z1200⟩,(R u70 Z1949 70),(R Z2801 u120 120)⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,(R u26 Z1492 26),Z2205,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z802 1),Z3955,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1640,(R Z2379 u112 112),Z3353⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨(R u6 Z1077 6),(R Z4072 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,(R Z2698 u120 120)⟩,⟨⟨Z460,Z3761,Z460,Z460⟩,Z1339,(R u71 Z1997 71),Z2819⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R Z2270 u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3975,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1696,(R u47 Z2408 47),Z3410⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3619,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),Z2742⟩,⟨⟨Z507,Z3801,Z507,Z507⟩,Z1384,(R u57 Z2067 57),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3914,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1570,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3246⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3995,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1727,Z2548,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z991,Z4021,Z991,Z991⟩,Z1772,Z2610⟩,⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u56 Z1167 56),Z4130,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u6 Z1921 6),(R u56 Z2768 56)⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,(R u93 (R u89 Z1455 89) 93),Z2156,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u48 Z755 48),Z3938,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1623,Z2348,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1039 93),Z4042,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1799,Z2676⟩,⟨⟨(R Z391 u25 25),Z3722,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R Z1215 u120 120),Z4157,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1958,Z2806⟩,⟨⟨(R (R Z606 u5 5) u29 29),Z3872,(R (R Z606 u5 5) u29 29),(R (R Z606 u5 5) u29 29)⟩,Z1497,(R (R Z2221 u111 111) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R u26 Z847 26),Z3959,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1650 1),(R u48 (R u47 Z2385 47) 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3599,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),Z4090,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,Z2702⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,(R (R Z1346 u25 25) u59 59),Z2011,Z2824⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1543,(R Z2275 u112 112),Z3204⟩,⟨⟨Z903,Z3979,Z903,Z903⟩,Z1704,(R u48 Z2450 48),Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3808,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R u26 Z1388 26),(R u57 Z2076 57),(R u56 Z2869 56)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3918,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1587,Z2329,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z957,Z4001,Z957,Z957⟩,Z1736,(R (R Z2563 u52 52) u58 58),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3512,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z998,Z4026,Z998,Z998⟩,Z1777,(R Z2617 u52 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3672,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1174,Z4135,Z1174,Z1174⟩,Z1926,Z2784⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,(R u93 (R u89 Z1460 89) 93),(R Z2165 u105 105),Z3096⟩,⟨⟨Z768,Z3943,Z768,Z768⟩,Z1632,Z2362,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1820 u44 44) u52 52),Z2683⟩,⟨⟨(R u26 Z427 26),Z3737,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u26 Z1286 26),Z4165,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u7 Z1968 7),(R u56 Z2810 56)⟩,⟨⟨(R u93 Z622 93),Z3876,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1509 93),Z2253,Z3166⟩,⟨⟨(R u26 Z856 26),Z3965,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1659 1),(R u48 (R u47 Z2389 47) 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3608,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),Z4095,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,Z2722⟩,⟨⟨Z481,Z3782,Z481,Z481⟩,(R u26 Z1376 26),(R u48 Z2022 48),Z2845⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1555 u29 29),(R u47 Z2279 47),(R Z3208 u125 125)⟩,⟨⟨Z911,(R Z3985 u91 91),Z911,Z911⟩,Z1715,(R u57 Z2496 57),Z3432⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3642,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,(R u56 Z2755 56)⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,Z1392,(R u57 Z2083 57),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1595,(R u48 Z2333 48),Z3297⟩,⟨⟨(R Z973 u52 52),Z4005,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1745,Z2579,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4031,Z1002,Z1002⟩,Z1784,Z2626⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1184,Z4147,Z1184,Z1184⟩,(R u70 Z1941 70),Z2788⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,(R u93 Z1468 93),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z789 u112 112),(R Z3949 u91 91),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1636,Z2374,Z3339⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨(R u6 Z1071 6),(R Z4067 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1825 u44 44) u52 52),Z2693⟩,⟨⟨Z434,Z3757,Z434,Z434⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u47 (R u7 Z1978 7) 47),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u93 Z1517 93),Z2263,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z868,Z3969,Z868,Z868⟩,(R u65 Z1679 65),(R u47 Z2394 47),Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,Z1866,Z2726⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,Z1380,Z2038,Z2850⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u93 Z1562 93),Z2301,(R u47 Z3225 47)⟩,⟨⟨Z921,Z3991,Z921,Z921⟩,Z1721,(R u57 Z2503 57),Z3437⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2759⟩,⟨⟨(R Z551 u44 44),Z3828,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1418,Z2126,(R u57 Z2923 57)⟩,⟨⟨(R Z735 u111 111),Z3928,(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1610 u64 64),Z2337,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z978,Z4011,Z978,Z978⟩,Z1751,(R (R Z2588 u113 113) u122 122),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,(R Z4017 u91 91),Z984,Z984⟩,Z1763,Z2594⟩,⟨⟨(R u71 Z310 71),Z3658,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),(R u56 Z2765 56)⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,(R (R Z1423 u90 90) u91 91),(R Z2142 u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z749 48),Z3935,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1617,(R u48 Z2343 48),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3539,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4038,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1796,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3718,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1212 u120 120),Z4153,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1950 70),(R Z2802 u120 120)⟩,⟨⟨Z587,Z3867,Z587,Z587⟩,(R u26 Z1493 26),(R (R (R Z2217 u105 105) u111 111) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z804 1),Z3956,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),(R Z2381 u112 112),Z3359⟩⟩,⟨⟨⟨Z188,Z3578,Z188,Z188⟩,⟨Z1079,(R Z4074 u91 91),Z1079,Z1079⟩,Z1839,(R Z2699 u120 120)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3762,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R Z1343 u25 25),(R u71 Z2000 71),Z2820⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1539,(R Z2271 u112 112),Z3198⟩,⟨⟨Z898,Z3976,Z898,Z898⟩,Z1698,(R u48 (R u47 Z2437 47) 48),Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1879,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3803,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1385,(R u57 Z2070 57),(R Z2857 u120 120)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3915,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u93 Z1575 93),(R (R Z2326 u111 111) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z951,Z3996,Z951,Z951⟩,Z1730,Z2551,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,Z4022,Z992,Z992⟩,Z1773,Z2613⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3665,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1168,Z4131,Z1168,Z1168⟩,(R u6 Z1923 6),Z2770⟩,⟨⟨Z565,Z3840,Z565,Z565⟩,(R u93 Z1456 93),Z2158,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u48 Z758 48),Z3940,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1626,Z2354,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1045 93),Z4043,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1800,Z2677⟩,⟨⟨Z421,Z3724,Z421,Z421⟩,⟨(R u26 Z1280 26),Z4159,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u7 Z1962 7),(R u56 Z2807 56)⟩,⟨⟨(R u93 Z609 93),Z3873,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u26 Z1499 26),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u57 Z3122 57)⟩,⟨⟨Z849,Z3960,Z849,Z849⟩,(R u1 Z1653 1),(R u48 (R u47 Z2386 47) 48),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3602,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1093 70),Z4091,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,Z2709⟩,⟨⟨Z477,Z3776,Z477,Z477⟩,(R Z1347 u59 59),(R u48 Z2016 48),Z2832⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1544,Z2276,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z905,Z3980,Z905,Z905⟩,Z1705,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3424⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R u26 Z1389 26),(R u57 Z2078 57),(R u56 Z2875 56)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3919,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1589,(R u48 Z2330 48),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z963,Z4002,Z963,Z963⟩,Z1741,(R (R Z2565 u52 52) u58 58),Z3470⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z999,Z4027,Z999,Z999⟩,Z1778,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3697,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u56 Z1176 56),Z4137,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u70 Z1935 70),Z2785⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,(R u93 Z1462 93),(R (R Z2166 u105 105) u122 122),Z3097⟩,⟨⟨Z771,Z3944,Z771,Z771⟩,Z1633,Z2363,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),(R Z4064 u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1821 u44 44),Z2687⟩,⟨⟨Z428,Z3739,Z428,Z428⟩,⟨(R u26 (R Z1290 u25 25) 26),Z4166,(R u26 (R Z1290 u25 25) 26),(R u26 (R Z1290 u25 25) 26)⟩,(R u47 (R u7 Z1973 7) 47),(R u56 Z2811 56)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3877,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u93 Z1510 93),Z2257,Z3167⟩,⟨⟨Z858,Z3966,Z858,Z858⟩,Z1661,(R u48 (R u47 Z2390 47) 48),Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3610,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),Z4096,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,Z2723⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,(R u26 Z1377 26),(R u56 Z2023 56),Z2846⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1557 u29 29),Z2281,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z913,(R Z3986 u91 91),Z913,Z913⟩,Z1716,(R u57 Z2497 57),Z3433⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,(R u56 Z2756 56)⟩,⟨⟨Z538,Z3825,Z538,Z538⟩,Z1393,Z2086,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1598,Z2334,Z3303⟩,⟨⟨(R Z975 u52 52),Z4006,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1746,Z2580,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,(R Z4033 u91 91),Z1003,Z1003⟩,Z1786,Z2630⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,(R u70 Z1944 70),Z2796⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,(R u93 (R u89 Z1471 89) 93),(R u47 Z2181 47),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z791 u112 112),(R Z3950 u91 91),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1637,(R Z2376 u112 112),Z3341⟩⟩,⟨⟨⟨Z162,Z3572,Z162,Z162⟩,⟨(R u6 Z1073 6),(R Z4068 u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,(R Z2694 u120 120)⟩,⟨⟨(R u26 Z437 26),Z3758,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u71 Z1988 71),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1522,Z2264,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z884,Z3970,Z884,Z884⟩,(R (R Z1687 u105 105) u113 113),(R u47 Z2395 47),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1110,Z4101,Z1110,Z1110⟩,Z1869,Z2729⟩,⟨⟨Z495,Z3789,Z495,Z495⟩,Z1381,(R (R Z2061 u112 112) u120 120),(R Z2853 u120 120)⟩,⟨⟨Z682,(R Z3909 u91 91),Z682,Z682⟩,(R u93 Z1563 93),Z2311,(R u47 Z3227 47)⟩,⟨⟨Z931,Z3992,Z931,Z931⟩,Z1722,(R u57 Z2505 57),Z3439⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1904 u69 69),Z2760⟩,⟨⟨(R Z552 u44 44),Z3829,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1419,Z2135,(R u57 Z2924 57)⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,(R Z1611 u64 64),Z2339,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z979,Z4012,Z979,Z979⟩,Z1752,(R (R Z2589 u113 113) u122 122),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z4019,Z986,Z986⟩,Z1768,Z2606⟩,⟨⟨(R u71 Z311 71),Z3660,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,(R u6 Z1918 6),(R u56 Z2766 56)⟩,⟨⟨Z561,Z3835,Z561,Z561⟩,(R (R Z1424 u90 90) u91 91),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z751,Z3936,Z751,Z751⟩,Z1620,(R u48 Z2345 48),Z3321⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R (R Z1028 u5 5) u29 29),Z4039,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1797,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3719,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1213 u120 120),Z4155,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u70 Z1951 70),(R Z2803 u120 120)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3868,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u26 Z1494 26),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u57 Z3111 57)⟩,⟨⟨(R Z814 u25 25),Z3957,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u1 Z1647 1),(R u48 (R u47 Z2383 47) 48),Z3372⟩⟩,⟨⟨⟨Z189,Z3579,Z189,Z189⟩,⟨(R u70 Z1086 70),(R Z4075 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1841,Z2700⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3763,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2003 71),Z2821⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1540,(R Z2272 u112 112),Z3199⟩,⟨⟨Z900,Z3977,Z900,Z900⟩,Z1699,(R u48 (R u47 Z2439 47) 48),Z3413⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3629,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3805,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u26 Z1386 26),(R u57 Z2072 57),(R u56 Z2862 56)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3916,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R u93 Z1576 93),(R (R Z2327 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z952,Z3997,Z952,Z952⟩,Z1731,Z2560,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4023,Z995,Z995⟩,Z1774,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z315,Z3668,Z315,Z315⟩,⟨(R u56 Z1170 56),Z4133,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u6 Z1924 6),Z2771⟩,⟨⟨Z566,Z3841,Z566,Z566⟩,(R u93 Z1457 93),Z2161,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z760,Z3941,Z760,Z760⟩,Z1628,Z2360,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4045,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1803,Z2681⟩,⟨⟨(R u26 Z424 26),Z3733,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u26 Z1281 26),Z4160,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u7 Z1965 7),(R u56 Z2808 56)⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R u26 Z1500 26),Z2251,(R Z3129 u29 29)⟩,⟨⟨(R u26 Z850 26),Z3961,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u1 Z1655 1),(R u48 (R u47 Z2387 47) 48),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3603,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1095 70),Z4092,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,Z2713⟩,⟨⟨Z478,Z3778,Z478,Z478⟩,(R (R Z1348 u25 25) u59 59),(R u56 Z2017 56),Z2843⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1552,(R u47 Z2277 47),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z907,Z3981,Z907,Z907⟩,Z1707,(R u57 Z2490 57),Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3639,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2753⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,(R u26 Z1390 26),(R u57 Z2080 57),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1590,(R u48 Z2331 48),Z3291⟩,⟨⟨Z968,Z4003,Z968,Z968⟩,Z1742,(R Z2566 u58 58),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4029,Z1000,Z1000⟩,Z1780,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u56 Z1178 56),Z4138,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u70 Z1938 70),Z2786⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,(R u93 (R u89 Z1465 89) 93),(R (R Z2167 u105 105) u122 122),Z3098⟩,⟨⟨Z777,Z3945,Z777,Z777⟩,Z1634,Z2365,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),(R Z4065 u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1823 u44 44) u52 52),Z2688⟩,⟨⟨(R u26 Z431 26),Z3749,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z4167,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩,(R u47 (R u7 Z1976 7) 47),(R u56 Z2812 56)⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,(R u93 Z1511 93),Z2258,Z3168⟩,⟨⟨(R u26 Z860 26),Z3967,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1670 65),(R u48 (R u47 Z2392 47) 48),Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3611,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2724⟩,⟨⟨Z486,Z3784,Z486,Z486⟩,(R u26 Z1378 26),(R u56 (R u48 Z2025 48) 56),Z2847⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1558 u29 29),(R u47 Z2287 47),(R Z3210 u122 122)⟩,⟨⟨Z916,Z3989,Z916,Z916⟩,Z1718,(R u57 Z2499 57),Z3434⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),(R u56 Z2757 56)⟩,⟨⟨Z544,Z3826,Z544,Z544⟩,Z1394,Z2117,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1601,Z2335,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R Z976 u52 52),Z4009,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1748,Z2583,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4035,Z1004,Z1004⟩,Z1789,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1191,Z4150,Z1191,Z1191⟩,(R u70 Z1946 70),Z2797⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,(R (R u93 Z1478 93) u125 125),(R u47 Z2188 47),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1638,(R Z2377 u112 112),Z3351⟩⟩,⟨⟨⟨Z163,Z3574,Z163,Z163⟩,⟨(R u6 Z1074 6),(R Z4070 u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,(R Z2695 u120 120)⟩,⟨⟨(R u26 Z440 26),Z3759,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R u26 Z1295 26) u58 58),(R u71 Z1991 71),Z2817⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1523,Z2265,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3973,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1693,(R u47 Z2396 47),Z3403⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),Z2730⟩,⟨⟨Z496,Z3791,Z496,Z496⟩,Z1382,(R (R Z2062 u112 112) u120 120),(R Z2854 u120 120)⟩,⟨⟨Z686,(R Z3910 u91 91),Z686,Z686⟩,(R u93 Z1564 93),(R (R (R Z2323 u105 105) u111 111) u125 125),(R u47 Z3231 47)⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3993,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1724,(R u57 Z2506 57),Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1152 71),Z4122,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2761⟩,⟨⟨(R Z553 u44 44),Z3830,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1420,(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u48 Z743 48),Z3930,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1612 u64 64),(R u48 Z2340 48),Z3317⟩,⟨⟨Z980,Z4013,Z980,Z980⟩,Z1754,(R Z2590 u113 113),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z990,Z4020,Z990,Z990⟩,Z1769,Z2607⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1163,Z4129,Z1163,Z1163⟩,(R u6 Z1920 6),(R u56 Z2767 56)⟩,⟨⟨Z562,Z3837,Z562,Z562⟩,(R (R Z1425 u90 90) u91 91),Z2154,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3937,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1622,Z2346,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1032 93),Z4041,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1798,Z2675⟩,⟨⟨(R u1 Z383 1),Z3721,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1214 u120 120),Z4156,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1952,(R Z2805 u120 120)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3871,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1496,(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u1 Z1649 1),(R u48 (R u47 Z2384 47) 48),Z3373⟩⟩,⟨⟨⟨Z190,Z3598,Z190,Z190⟩,⟨(R u70 Z1089 70),(R Z4076 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1842,Z2701⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3764,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,(R (R Z1345 u25 25) u59 59),(R Z2005 u111 111),Z2823⟩,⟨⟨Z656,Z3896,Z656,Z656⟩,Z1541,(R Z2274 u112 112),Z3200⟩,⟨⟨Z902,Z3978,Z902,Z902⟩,Z1701,(R u48 (R u47 Z2444 47) 48),Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨(R Z525 u91 91),Z3806,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u26 Z1387 26),(R u57 Z2074 57),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z703 7),Z3917,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1585 u91 91),(R (R (R Z2328 u105 105) u111 111) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z954,Z3998,Z954,Z954⟩,Z1733,(R (R Z2562 u52 52) u58 58),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z4025,Z997,Z997⟩,Z1775,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3670,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u56 Z1172 56),Z4134,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R u6 Z1925 6),Z2778⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,(R u93 (R u89 Z1459 89) 93),(R (R Z2164 u105 105) u122 122),Z3095⟩,⟨⟨Z766,Z3942,Z766,Z766⟩,Z1631,Z2361,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1812,Z2682⟩,⟨⟨Z425,Z3735,Z425,Z425⟩,⟨(R u26 Z1283 26),Z4161,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u47 (R u7 Z1967 7) 47),(R u56 Z2809 56)⟩,⟨⟨(R u93 Z616 93),Z3875,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1505 u29 29),Z2252,Z3158⟩,⟨⟨(R u26 Z854 26),Z3962,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1656 1),(R u48 (R u47 Z2388 47) 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3606,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4093,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2721⟩,⟨⟨Z480,Z3780,Z480,Z480⟩,Z1375,(R u56 (R u48 Z2019 48) 56),Z2844⟩,⟨⟨(R u70 Z668 70),Z3901,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1553,(R u47 Z2278 47),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z909,Z3982,Z909,Z909⟩,Z1710,(R u57 Z2493 57),Z3427⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1132,Z4113,Z1132,Z1132⟩,Z1890,(R u56 Z2754 56)⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,(R u26 Z1391 26),(R u57 Z2081 57),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1592,(R u48 Z2332 48),Z3294⟩,⟨⟨Z972,Z4004,Z972,Z972⟩,Z1744,(R (R Z2567 u52 52) u58 58),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4030,Z1001,Z1001⟩,Z1783,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u56 Z1181 56),Z4139,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R u70 Z1940 70),Z2787⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,(R u93 (R u89 Z1466 89) 93),(R (R Z2168 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z787 u112 112),Z3946,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1635,Z2372,Z3337⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨(R u6 Z1069 6),(R Z4066 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1824 u44 44) u52 52),Z2689⟩,⟨⟨(R u26 Z433 26),Z3756,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u7 Z1977 7),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u93 Z1516 93),Z2259,Z3178⟩,⟨⟨(R u26 Z863 26),Z3968,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u65 Z1673 65),(R u47 Z2393 47),Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1103 70),Z4099,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2725⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,(R u26 Z1379 26),(R u56 (R u48 Z2028 48) 56),Z2849⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1560 u29 29),(R u47 Z2292 47),Z3211⟩,⟨⟨Z919,Z3990,Z919,Z919⟩,Z1720,(R u57 Z2502 57),Z3436⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3649,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R Z550 u44 44),Z3827,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,Z2124,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3927,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1609 u64 64),Z2336,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z977 u52 52),Z4010,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1749,Z2586,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3525,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1005,Z4036,Z1005,Z1005⟩,Z1794,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3715,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,(R u70 Z1947 70),(R Z2800 u120 120)⟩,⟨⟨Z579,Z3865,Z579,Z579⟩,Z1481,(R (R Z2194 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1639,(R Z2378 u112 112),Z3352⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨(R u6 Z1076 6),(R Z4071 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1833,(R Z2696 u120 120)⟩,⟨⟨Z443,Z3760,Z443,Z443⟩,Z1330,(R u71 Z1994 71),Z2818⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1533 u90 90),Z2269,(R Z3183 u58 58)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3974,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1695,(R u47 Z2401 47),Z3405⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3617,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),Z2736⟩,⟨⟨Z500,Z3792,Z500,Z500⟩,Z1383,(R (R Z2063 u112 112) u120 120),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3913,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1569,(R (R Z2324 u105 105) u111 111),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3994,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1725,Z2541,Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3654,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2762⟩,⟨⟨Z554,Z3831,Z554,Z554⟩,Z1421,(R (R Z2140 u44 44) u58 58),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z745,Z3933,Z745,Z745⟩,(R Z1613 u64 64),(R u48 Z2341 48),Z3318⟩,⟨⟨Z981,Z4014,Z981,Z981⟩,Z1758,(R (R Z2591 u113 113) u122 122),Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)

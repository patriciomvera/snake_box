import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2297853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419314353) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 15436226662) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 17248542905) (lf 122060556427466)) (node (node (lf 253959) (lf 17249050865) (lf 253959) (lf 253959)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 14564335777)) (node (node (lf 118207768879251) (lf 3195197) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 6241787981) (lf 66528037642341)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 279256166205636634) (lf 5570600981) (lf 139104396091621))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 16980353243)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 57729259970569) (lf 55531981545509)) (node (node (lf 3246879176145877762056) (lf 3227975) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 32989107339284) (lf 1695823) (lf 132506789404841)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 423386749323591750) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 16980484285) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 5167947843) (lf 12913288357382577569822)) (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 16040714443) (lf 8855486620552901755048)) (node (node (lf 1319069) (lf 14630838362) (lf 1319069) (lf 1319069)) (lf 34638576148511) (lf 5973401625) (lf 140203773485263))) (node (node (node (lf 630813) (lf 140754603065534) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 117660227125306) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878649892996) (lf 140202699579551)) (node (node (lf 85771907383428) (lf 3227943) (lf 85771907383428) (lf 85771907383428)) (lf 62125695672361) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 132505178579145) (lf 68727060930637)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 16711884953) (lf 508967238280806448)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 16107315312) (lf 56627600613411) (lf 56627600613411)) (lf 17248526521) (lf 120960977551514)) (node (node (lf 9961593105864873607174) (lf 2105593) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 1153043565163184288)) (node (node (lf 100615985488019) (lf 3211583) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 7315628109) (lf 66527500738601)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 50583441129492) (lf 139104396091565))) (node (node (node (lf 565253) (lf 16711884985) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 131951596797976) (lf 100617059360931) (lf 100617059360931)) (lf 5570617411) (lf 16980353229)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 5302214727) (lf 136905372803301)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 423386199232135190) (lf 132507192090855))) (node (node (node (lf 79790579942186610048679940) (lf 2089087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174991453258285064) (lf 102266795671606) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 55530505183301) (lf 14967070879)) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 8120901705) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 15704997946) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 17248805085)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 4093911069) (lf 10201636888) (lf 4093911069) (lf 4093911069)) (lf 16711622839) (lf 712787) (lf 13429734148748914294828)) (node (node (lf 6778298403) (lf 12215001142) (lf 6778298403) (lf 6778298403)) (lf 140200551866551) (lf 52233044189211) (lf 141303419363565)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 16912621692) (lf 56628003266595) (lf 56628003266595)) (lf 855787295642878112) (lf 8389369947)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094058533) (lf 15906480331) (lf 62129453998121)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 1761367) (lf 9298240007368015970476))) (node (node (node (lf 1613957) (lf 68726792364093) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 3615931174303144902723) (lf 52232909938767)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30239992635415) (lf 7449731143) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 12214919222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 6198790635083801870468) (lf 8523595838) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 1677893651) (lf 3211553) (lf 1677893651) (lf 1677893651)) (lf 16040452267) (lf 8560262142083443769480) (lf 495453140528414758)) (node (node (lf 120407194820755) (lf 3342703) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 12396576851988690042896) (lf 130857723322570)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 11732696719070832476190) (lf 14564384969) (lf 9372026984762097385646))) (node (node (node (lf 1679493) (lf 141304358969585) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 14967054497)) (node (node (lf 30238650327059) (lf 3178801) (lf 30238650327059) (lf 30238650327059)) (lf 11879686313) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 6107619411) (lf 139104396091627)) (node (node (lf 6778363941) (lf 13422960712) (lf 6778363941) (lf 6778363941)) (lf 140200551833759) (lf 423388948615282714) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 2072825) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153025970560958624) (lf 8389369933)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 15705260122) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 13060754226330580041762)) (node (node (lf 48932092846103) (lf 3260741) (lf 48932092846103) (lf 48932092846103)) (lf 4094107669) (lf 14832738501) (lf 128108608659657)) (node (node (lf 6375596055) (lf 16912523388) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 52232641470535) (lf 69826572574823))) (node (node (node (lf 319495) (lf 68726725247036) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 69825364451359)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 16108044400) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 15906676933)) (node (node (lf 32437673615379) (lf 3162463) (lf 32437673615379) (lf 32437673615379)) (lf 252231819058266134) (lf 14966989007) (lf 132506789159081)) (node (node (lf 10805829785) (lf 13422878792) (lf 10805829785) (lf 10805829785)) (lf 16980091037) (lf 122060220711062) (lf 140203907735727))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 136351656640566) (lf 128104984289445) (lf 128104984289445)) (lf 918844288368394372) (lf 122610245099679)) (node (node (lf 1946361877) (lf 3178789) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715651750) (lf 1486237360290627659) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 14027448521) (lf 1941613)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 119311441666201) (lf 62129722695761))) (node (node (node (lf 918828892453732484) (lf 17249067249) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 126457259802696) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 17248788697)) (node (node (lf 84023517438318590189256710) (lf 3326257) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 1679437) (lf 62129454243881)) (node (node (lf 14832345243) (lf 13422862408) (lf 14832345243) (lf 14832345243)) (lf 1116994424628641944) (lf 6107586579) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 12819341473) (lf 122610379350219) (lf 141303419347177))))) (node (node (node (node (node (lf 286727) (lf 132506789224625) (lf 286727) (lf 286727)) (node (lf 1026915284316102788) (lf 1916945) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819243169) (lf 999920078253801626)) (node (node (lf 385055) (lf 2105597) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 1153043565163249872)) (node (node (lf 100615985504407) (lf 3277117) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 7315529805) (lf 62129454227529)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 279256166205571098) (lf 6241853461) (lf 132507057823949))) (node (node (node (lf 73733) (lf 17249018089) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (lf 5570601027) (lf 14832853149)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 3837319128084159971396) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 30789681315860) (lf 5436465223) (lf 136904835915977)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 423386749323591702) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 16980353213) (lf 1630343) (lf 1630343)) (node (lf 2066251531580122365960) (lf 136350717116456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 55530505150531) (lf 14967070935)) (node (node (lf 3025491222364862709779) (lf 3227927) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4058562945784431853606) (lf 138554572243056) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 128106595131529) (lf 1892455)) (node (node (lf 10404368998033204142098) (lf 3195235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 14966972615) (lf 9150634525732254580904)) (node (node (lf 1319065) (lf 15301640199) (lf 1319065) (lf 1319065)) (lf 69823216705591) (lf 66526426882121) (lf 140203773485231))) (node (node (node (lf 630829) (lf 140754602934462) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 85772108734596) (lf 3309863) (lf 85772108734596) (lf 85772108734596)) (lf 11215841098488869093392) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 11511308765289750265880) (lf 16174948557) (lf 68727060930605)) (node (node (lf 24741763391523) (lf 11274616849) (lf 24741763391523) (lf 24741763391523)) (lf 17114325151) (lf 136903761928345) (lf 508967238012370992)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 16643981329) (lf 30239724216359) (lf 30239724216359)) (lf 12685025441) (lf 122060489179290)) (node (node (lf 1302673) (lf 2105585) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 15705227350) (lf 4094009387) (lf 4094009387)) (lf 7896134315035445444742) (lf 1153043564894748832)) (node (node (lf 118208171532435) (lf 3244351) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 14027432139) (lf 57731139051561)) (node (node (lf 2214846487) (lf 1916933) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 48384015106068) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 136349643374616) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 16980353181)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 3837319128084159954952) (lf 486444291670442020)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638441930791) (lf 6375989323) (lf 132506789388489)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 122610110881991) (lf 140203907735787))) (node (node (node (lf 79791760533807327459983364) (lf 69826438225983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750325256) (lf 109963377180726) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6778593349) (lf 14967038159)) (node (node (lf 84672462880915) (lf 3244315) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 1712209) (lf 131407546245291)) (node (node (lf 3422855203) (lf 1916935) (lf 3422855203) (lf 3422855203)) (lf 69823216672799) (lf 5973286937) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 141304359002353) (lf 1679505) (lf 1679505)) (node (lf 1342097980676988962) (lf 131953878499386) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630151028807) (lf 14967087265)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 129207314800843) (lf 1908841)) (node (node (lf 6241394717) (lf 11274616837) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 745555) (lf 13429788193594314162220)) (node (node (lf 3020234789) (lf 12482723857) (lf 3020234789) (lf 3020234789)) (lf 140200551866543) (lf 51133398278171) (lf 132507192107217)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 17046683665) (lf 56628540137507) (lf 56628540137507)) (lf 1153025970829459632) (lf 6241869853)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 6778806307)) (node (node (lf 7895918115861830975622) (lf 3178821) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094058517) (lf 14027432133) (lf 66527500509225)) (node (node (lf 4228112411) (lf 16643981317) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 48934106587159) (lf 9298226494919463764140))) (node (node (node (lf 1105927) (lf 8389492828) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 102265856147496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 15638241477)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 7449862223) (lf 128108474212521)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 122060287959190) (lf 132507192058063))) (node (node (node (lf 7379382255801213173892) (lf 69826371108926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 126456051843126) (lf 97318121824393) (lf 97318121824393)) (lf 125907571876035) (lf 17114587295)) (node (node (lf 1946329107) (lf 3244321) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 12396716465226540220432) (lf 130857723322538)) (node (node (lf 6644097059) (lf 16643981319) (lf 6644097059) (lf 6644097059)) (lf 12819325111) (lf 16711885015) (lf 9372022478413690945710))) (node (node (node (lf 1417373) (lf 17249067257) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (lf 98530627489893313900199942) (lf 14966988961)) (node (node (lf 47832446984211) (lf 3211569) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 5839151171) (lf 132507057873101)) (node (node (lf 88255274378863047984037892) (lf 14362001425) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 423388948615217178) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 2040037) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 102264782405656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1153024871049330848) (lf 8389369885)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 48933703852103) (lf 1876069)) (node (node (lf 3246879176145877778452) (lf 3342661) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3825508373) (lf 15906480325) (lf 128108608659625)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 52232641470487) (lf 62129856897103))) (node (node (node (lf 581639) (lf 68726725247036) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 16644915320) (lf 7449468971) (lf 7449468971)) (lf 119310502125705) (lf 15906676901)) (node (node (lf 50029859659795) (lf 3211615) (lf 50029859659795) (lf 50029859659795)) (lf 279253966913847318) (lf 16040730831) (lf 136904835670185)) (node (node (lf 10805829785) (lf 14362001415) (lf 10805829785) (lf 10805829785)) (lf 1135011022429847708) (lf 1777753) (lf 140203773485287))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 128104984289417) (lf 138550679928886) (lf 128104984289417) (lf 128104984289417)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 204821) (lf 3227941) (lf 204821) (lf 204821)) (lf 1450033) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 981886983952629915) (lf 1089543) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825541145) (lf 132505178595529) (lf 68727060930661)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 12819292335) (lf 136903762043033) (lf 508967238281003088))) (node (node (node (lf 253969) (lf 2105599) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 15705112648) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 14832836769)) (node (node (lf 84023517546408279781031942) (lf 3227961) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 450611) (lf 5167996997) (lf 66527500755017)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 5973368853) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 17248542909) (lf 122610379350171) (lf 132507057856689))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1917073) (lf 1368103) (lf 1368103)) (lf 17248542897) (lf 122060556427418)) (node (node (lf 647199) (lf 17249018097) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 999920078052524192)) (node (node (lf 118208171548823) (lf 3309885) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 6241755205) (lf 62129454227497)) (node (node (lf 14832607389) (lf 15301910628) (lf 14832607389) (lf 14832607389)) (lf 270248416591036442) (lf 6241689621) (lf 132507057823917))) (node (node (node (lf 172037) (lf 16712016089) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 401425) (lf 3326217) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 15705342052) (lf 12685025453) (lf 12685025453)) (lf 3837283095438648967176) (lf 486445941139456068)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 32988704571412) (lf 6376005711) (lf 136904835915945)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 396364601467912214) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 139104127525053) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6778560579) (lf 14967070927)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 128107668971721) (lf 57731273482279)) (node (node (lf 102815008792731) (lf 3228003) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 16040714439) (lf 9150666052579047833768)) (node (node (lf 1335331) (lf 15301927012) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 48934106505241) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 14967087321)) (node (node (lf 1237015) (lf 3326247) (lf 1237015) (lf 1237015)) (lf 11216124826914795126800) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 6241361947) (lf 1187973) (lf 6241361947) (lf 6241361947)) (lf 12416639145) (lf 16174948553) (lf 68726792429645)) (node (node (lf 2751766563) (lf 11275477032) (lf 2751766563) (lf 2751766563)) (lf 105015911309487) (lf 1117012018962432152) (lf 508966138500743216)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 16644186232) (lf 56628003282983) (lf 56628003282983)) (lf 17248526513) (lf 1810525)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 8486430125394151096454) (lf 1153042465383121056)) (node (node (lf 118209782145171) (lf 3277119) (lf 118209782145171) (lf 118209782145171)) (lf 4094107699) (lf 13758980293) (lf 66528037642313)) (node (node (lf 4228128799) (lf 1917061) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 50583038361620) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 138548666662936) (lf 127005875298467) (lf 127005875298467)) (lf 5570650179) (lf 1135028616763637916)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 486445941139210276)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930775) (lf 7449731147) (lf 132506789388457)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 122609976533143) (lf 132507192090831))) (node (node (node (lf 79791760605864921497911300) (lf 8523726942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750308872) (lf 117659958689846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6778626117) (lf 17114587351)) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 62127843434569) (lf 130307900137643)) (node (node (lf 6644080675) (lf 1917063) (lf 6644080675) (lf 6644080675)) (lf 11732412989545260630046) (lf 8120901657) (lf 8855513644349823500462))) (node (node (node (lf 1286277) (lf 17249067261) (lf 1286277) (lf 1286277)) (node (lf 1342104577880981547) (lf 136351925076026) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630687899719) (lf 14967054545)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 680003) (lf 13429788191944442740780)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 52232909905947) (lf 132507192107185)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 1153025970829459616) (lf 68725718605901)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 6913024067)) (node (node (lf 7896026205551422750854) (lf 3195205) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3422855189) (lf 14832771277) (lf 132506789404901)) (node (node (lf 6375596059) (lf 16644087928) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 52232775720983) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 8389492796) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 109962437656616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 138553901154406) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 15638241445)) (node (node (lf 32437539397651) (lf 3277149) (lf 32437539397651) (lf 32437539397651)) (lf 279253966913945638) (lf 14027448523) (lf 136905372803273)) (node (node (lf 1297054836638056464) (lf 12483354682) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139100906021021) (lf 118761685827734) (lf 132507192058031))) (node (node (node (lf 7379454313395251101828) (lf 69826371108926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 15704965174) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 172051) (lf 3277089) (lf 172051) (lf 172051)) (lf 16040452263) (lf 1663051) (lf 495453140528185382)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 114912858317001) (lf 129758144315562)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 12819325103) (lf 14564384921) (lf 1974385))) (node (node (node (lf 1679517) (lf 17249067257) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 17248805025)) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (lf 16174686381) (lf 1053962173263995074) (lf 66528037642343)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 5839151123) (lf 132507057873069)) (node (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 12819341497) (lf 414381199000682522) (lf 141303419363537)))) (node (node (node (node (lf 1597603) (lf 2072805) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 109961363914776) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 3246879172297385738248) (lf 3162439) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4093943829) (lf 15906611405) (lf 136905372803303)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 47834326425623) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 17249050845) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (lf 4899512387) (lf 69825364418591)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 16913350780) (lf 4228243495) (lf 4228243495)) (lf 128106595147913) (lf 130307497435301)) (node (node (lf 50031738740763) (lf 3277151) (lf 50031738740763) (lf 50031738740763)) (lf 279253416822489110) (lf 13893198023) (lf 9150666052579048063176)) (node (node (lf 1319071) (lf 14362402902) (lf 1319071) (lf 1319071)) (lf 1564735) (lf 5973401673) (lf 131407411994831))) (node (node (node (lf 630789) (lf 140203773386943) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026930679425286276) (lf 140202699612319)) (node (node (lf 237589) (lf 3309861) (lf 237589) (lf 237589)) (lf 62125695688749) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 981886983952621714) (lf 1106053) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639529) (lf 16174948559) (lf 62129722662989)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 12819292319) (lf 16711885001) (lf 508967238281003056))) (node (node (node (lf 385041) (lf 17249050873) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 131954818023496) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 14832771233)) (node (node (lf 87421443301523) (lf 3277113) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 7315497035) (lf 66527500754985)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 6241804357) (lf 139104127639757)) (node (node (lf 774711505958748292) (lf 15302008932) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819308721) (lf 121510733373595) (lf 132507057660081))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 16107044881) (lf 30239321546787) (lf 30239321546787)) (lf 12685090993) (lf 999920078253801626)) (node (node (lf 647215) (lf 17249018097) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 1153043565163249824)) (node (node (lf 118209782161559) (lf 3162431) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 7315497029) (lf 66527500738633)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279255615845777434) (lf 50583441129540) (lf 139104396091597))) (node (node (node (lf 303109) (lf 16712016057) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 15704719384) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 3837319124235667931144) (lf 486445941139456036)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32989107224596) (lf 7449747535) (lf 128108608430249)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 423386749323493398) (lf 13503521126143398363182))) (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837138962656239321096) (lf 139649252048936) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5167980613) (lf 17114587355)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 128107132035209) (lf 61029942616103)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 16040845519) (lf 9150666052578913616040)) (node (node (lf 2617548835) (lf 15435874311) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 66526426882073) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 1153061708313116862) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 14967087313)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (lf 11216124826914660876304) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 10200743941) (lf 2214830101) (lf 2214830101)) (lf 12416639129) (lf 8855378520966094717072) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 1794139) (lf 132507192107241)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 16912449553) (lf 56628540153895) (lf 56628540153895)) (lf 17248526497) (lf 6241869901)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 6913040483)) (node (node (lf 118209782210711) (lf 3309887) (lf 118209782210711) (lf 118209782210711)) (lf 3825623061) (lf 14832738507) (lf 66528037642281)) (node (node (lf 6375612447) (lf 16107044869) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 50583441014804) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 6644392003) (lf 1826911)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 15705358438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 15906709733)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680279) (lf 6375989319) (lf 136904835899593)) (node (node (lf 14966841503) (lf 12214255623) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 122060287959238) (lf 132507192090799))) (node (node (node (lf 110512261243017) (lf 8523726910) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 119858981978166) (lf 97318121824421) (lf 97318121824421)) (lf 97926681079912863791333380) (lf 14967038111)) (node (node (lf 1677893651) (lf 3178785) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 8560262138234951729288) (lf 495453140528414790)) (node (node (lf 102815008776339) (lf 3309935) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 62127843418185) (lf 131407411765419)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 11732696719070832541726) (lf 66526426767385) (lf 9372026984762365821102))) (node (node (node (lf 1417349) (lf 17249067261) (lf 1417349) (lf 1417349)) (node (lf 1342104577746755618) (lf 138550948364346) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 56630687883331) (lf 17248805081)) (node (node (lf 47832447000599) (lf 3309867) (lf 47832447000599) (lf 47832447000599)) (lf 16174686383) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 679955) (lf 132507057873125)) (node (node (lf 6778331173) (lf 13422362641) (lf 6778331173) (lf 6778331173)) (lf 140200551833775) (lf 423388948615282762) (lf 141303419363561)))) (node (node (node (node (lf 1597575) (lf 6577340466) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153025970829394080) (lf 68725718605853)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 48933166964805) (lf 6913024035)) (node (node (lf 1253401) (lf 3227973) (lf 1253401) (lf 1253401)) (lf 4094107685) (lf 15906513101) (lf 136904835916005)) (node (node (lf 4228112407) (lf 16912449541) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 48934106488855) (lf 1957999))) (node (node (node (lf 188423) (lf 8389361724) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913945622) (lf 14027448519) (lf 136905372803241)) (node (node (lf 10805829789) (lf 13422362631) (lf 10805829789) (lf 10805829789)) (lf 16980091053) (lf 999917878962077846) (lf 140203907735759))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 131953610063926) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 1946361877) (lf 3326241) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 1486230763086635074) (lf 495452590436827174)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 14027448525) (lf 130857655943338)) (node (node (lf 3615787041520735256611) (lf 16912449543) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819325087) (lf 136903762043081) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 17249067249) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 14832836817)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16174686377) (lf 1053962173398212802) (lf 62129454243913)) (node (node (lf 12684861595) (lf 13422362629) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 6107586627) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 12819341489) (lf 423388398255423514) (lf 132507191877809)))) (node (node (node (node (lf 873787397950718084) (lf 16913465572) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 117657945423896) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 14832853197)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 3246879176145877778440) (lf 3211591) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 32989107339300) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 52232641372183) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 16980484317) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 15704850472) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 12913148743045081579550)) (node (node (lf 5570224147) (lf 3162391) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 17047568510) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 15369543845)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 14966972619) (lf 9150666052579048063144)) (node (node (lf 10805813401) (lf 14630469639) (lf 10805813401) (lf 10805813401)) (lf 34638576148527) (lf 8120901719) (lf 131407411994799))) (node (node (node (lf 368669) (lf 140754603065566) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026932878448541828) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 14027432137) (lf 62129722662957)) (node (node (lf 93469629776035) (lf 10200743953) (lf 93469629776035) (lf 93469629776035)) (lf 17114325175) (lf 14564270233) (lf 4169459615997977296944))) (node (node (node (lf 647185) (lf 17249050865) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 17248755921)) (node (node (lf 100615582834835) (lf 3178813) (lf 100615582834835) (lf 100615582834835)) (lf 417827) (lf 5436448837) (lf 57731273269289)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 279256166205636650) (lf 6241804309) (lf 139104127639725)) (node (node (lf 1026913085091496068) (lf 15435874321) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 12819308705) (lf 122610245001371) (lf 141303419314385))))))
set_option maxRecDepth 524288 in
private def p2297853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d445024c8b8ee22812644c9e1190f041c0974c858cca01ac03386430c5931be23185a098c315a460d466593ea183405580a90cca31846378a0d0b7e320e6248c81819a04a463fc0db13c131f609789e098f7203440787b10f02280437789fc98f316fc6114c7798462782637c9f5015231840558c6f025e31d64f085c118e718346114c71873620da637c9f50c1a319c1ba89e098db07bc1914c6b90322832631c0e518b9318607289f50ad218bc6318c611419318e30689f518c631a64f08c678b82308a632c8190c59318e05580a900ce259463180ff06de03840984c63815602a404589a5022a03141ba813098c316fc2d14c5f8b7e31762b485a298b703bc2d14c5989a227c262bc0af015a1eac3b8880a98ab16ec05780ab10e6177434489f10c1a314e225858698a30e6c18f4c4f8c8e1a22626c5690b0d312e23184cc989315a42c44c47845a1ba2622c22d0dc9310e278860a988311b43694c3f88921a9261ec573111d30ee1858816987315b42b78af0986f09040904c359342258404f80d101b22bc2587c2fb067122464ab88909127224c2228b0e95fb2bf40444c3381de1692618c0ef0671306605680ab06a63062617c0d706412e0606d8b80985b0e444f64c2b8e4e1b7a614c8a700c9305605780ad0dd61c0460a4c278c5e1a22612c2271809308e2b48c1698431c1c6074c1f8602223a57bc3bd0721223e4478af6983b0ef41cd8416983711b42d04c19982627a260bc0db0b1130564078a0898270f7c20c4c1181b60c82607c44b0d49253e04487a7117624fc4a74c0d92aa2492605c4350a1a117a5e0c563178130261b2822704c92d8e1dc8b62980f1ed411586e0980b0d941a14c03838218ac3434c0190be218c1f18b2e97bb12245ee47938a3a01e4315879297ff121c5ff86df0b721ed43d9810f01392ffe00e84870dbe1b943da823097fb174c5434bfb8a32117a5fcc7b510192fde05580af13ea174c3454bf586b62fce023812097e32fc453c870b14792fc637886f314692fbe0cf81ab082d2c363138b0c90cf0f843dc886697db0f7c4314beb86e22fa60e1812e97cf177c3454be588fe1b7a5f1c2f708252dc61a98b7097c3203c165880497bf192c23e85b697bb1ecc36f4bdb8f2e21325ecc2050dd12f5e2df8b8297ab081419a4bd3840a0d1a596c7ab16592f463cc884c979f009c0128326979b02241e68b9391722534486490192ae24025b2c46d0d9d046608c8b9313260d7c0138025064620545b24ba38a4a2e8a49cc955127122f64a0889d8112227445e4ba787420e025c9cb9302322e0a5c9c97b01ca2e4c2e9834d174e0d444b74b9392f6174c4bd80e5004e00945c98b6f12dd2f2e5b8896e96bf18bc5af41198b8204625e2c1550731046608c8bc48f071e0c03c4bc985a20e425c9c369174d04664bd80e502322e4c4b74bc78f4621325c9cb93178e261a5c9c5bb0b6a12045c94bc78b762e9c1b6896b1036260c3798b58823304645b84bc58b9a264a5e1c4810b692f063c1880e973b1e1c5ce4bbf8d1e205a5dec79917771a3c3674bb98d1e1b4a5dbc3d306892ed611386e097670fa41c94bb18cbe2ebe3e2885e975b120436f4bab8f4a213a5d4c249040a0d2a5d3c96112b216cc2da8347068a06bc2a18ba585a602725d1c52710992e862e885b2973f190c2d94b9d8f1201e25cdc64d10c52e6624085b6972f0e6c1c94b9586060cd2463c955118d2e4e2e5897697232144299884e916b02240a188b51193255c4644b8f8eb61bb45994b8d877a21425c5c5a10a6221325c4c79f10992e1e17b8418970b19142758606970700a40128b818ad2162a5bfc65509d6182a5bec3b107252dee1b2834896f318bc4264b778f6221825bac227068d2dce317885096e3009c0128b6f85f60c8a5b6c36516d70f7c1a44b698cb216e25b3c4ed0c152d9601480250b152d8e1db807896c3260c5ac898696bf118c2dc4b5d8f32213a5acc68f16b12d6e408858a96b300a401386a896af195c2dc4b55911e239c1354b53857e213a470c95311c12d463d886e6969f20542c54b4d804e00941914b4b88e2168429986ce9693206c4c14b478c9e1a2a5a2c4810dc92d0e013802304992d0645b892192a6248259fc5710c6211c42d04b3d8ad6162a59dc87b0ba2193434548ed929a23b259cc2fd07420c7a59bc2fb069e0c8a59ac44b0d512cce34786a6965f15145974b3184421c943724b2f85ae0272596c87110bd2cae2768281003d2ca62888608964f083c3684b258f6e2c8e435885e964303d40798adc963f05141c94b1d82f20e4a58dc1550c092c661eb8392962f03bc19b4b1588962c4e2de85869623083c19a4b0f9122002a577c00b03e22bba586c62500f12c2e1f5839896130ed45754b078ea61d5c156851100f12c162ec85b496070b4c0ef4b0183c2077a57fc7c30ea52bf645a8afb80ca22a644988a895f3223c06a8af7911a002a57ac4ed0ea92bce06e8af180162bbe032888d12aa229a576c7010d4d2bae3bf877d00f12ba62758ae78cb61802572c3c3109d2b8e24085ae95c311dc56fc4e708712b76109821515b7002c044889112ae22d256cc8b501112b5e21a875095ab041c2da4ad3844e1b92568ca4b0b862932567cacf15522acc3768ac0959f2b3c55186f5154d2b3e377870115612b360ab800d00f1) (q (ReplayFast.packedGroup 6 0x84c34b86d09a8720d46a0c7590d812e4e3cd879d01122e4c1e84d3f8e76175c4164d3d85020e4269dc65710d134be69786ce9a730e6c41a4d378eb620d269ac8891a671cec4164d318ede1dc440f4d2f902216923c6c88b0aca20323c2c399072205dc58347838f0a1e0a3c5c78b00ee1e3248ec955123934b634787990da134ae11383429a530c0c1e183809a4f08b41a54d2588da169a691c3cb1a4318f44284d1f81de17142d24d1d8c5218ac03c4d1b8a46168268cc6ef0da5345e1ee8103068934563478c0e9a2715ac40b4d118ee228fa687c77115492e960208ba49a1b1ee41f588609a170bb43dc880c9a1315ac6294d0785fa0bec5244d0587e219844314d038d1e2aba459c9551165332e21a84f0914f28046738a11114e28344fe883d0c1a15a42df8587089627c4419875b14121c7c6654cff811203dc45c894d1189332617e831e997f0fa41a54c7785f62c5a62cc0af0152118c2368cbe98ab1bb43524bbd8ede2812453c83d114e280433280af0152183440d89fd18aa285463b86791046221450486ed177a118c2368c5898ef02bc055868b0b76178463b4c55903627f42b480af015621cc62a868a914f332405780a912ca01ac45389f10bba1344269847b1036117a453c83d140a229c3108a111992164405780ad00d22694047806b0c1a124c67f87a91412328c680c81b13f933fe36f848b09da1d4440d8795110a2032664c83d0c1a1c5c39189fd13e215a458a4bf78b3e12a241ec83d141a19944448bf696571a3c3798c9a907b27d441e8cc9165633f64458a089993332450a8a111656282405780ad0156183467dc833106e1d641cd880b0f2e33d667a884e908702bc0568759108533962c3871519c9322e17d8353066d210e50287a9101520f64fa88431656282441e8c8a908727d46648a1519f202b4055883d1086105a67cc3bd109d33de07285b899932cac504866510ee332267ac3bd082d33ce06d858e99c70d9420d4b2b914e18845954c898896128a595cb2b0cca183450886790ba217544f08ce3140232244f08821015a02ac0458965134a01ac4f48359106620dc6518759073627f4678845905f6036c19181e108361b0438d837899e3006c24381110b7133a63dd885e99c7183464489e906b202b405582fb01b632d419089ed0736105c1de83d916ba2852644c0ad015632d44f6883707360f4c20b4c658d1e1d6c6074b2b914e19943068ce719c633a450085b3020e27842d78463021a03945088c6512ca26946448cb5140a27b467882811656007c3058479071e27c42e780db191e047440880470da627941028c0499e32844647881110661b3c3ac8ceb8f2e1d4a674cce30cca16cc08389e1021a03942d78ce7142220844b289a50c1a120424389f1003e173c1168c89140a32d44f6828103be207c06d81f7023a011c4f24ce399ce2844332860d19d233ac50085af090e27a41a98ce299df112c2c74ce3940a03944f48965134a20dc1cd8cb505f627b419b83bd0722338c1408101003d33ae6748ce714223194332860d0b5e33ac50a8665015e02ac676c87b0d1533ae23189e9015a02ac3cc88370daa213c572839b041e0ef44f689e519c60dc42084ce98cca16ca673c621114d339622589fc99c7022c4d2811101920e4a670c8130d9d337e06d811a98cb1c3463289f0914f199405780ab00ce01ac453862d19bb220c3454c8b815e02b46454cdb8dda2ef2665c0af015a1d64665880899b322146518a0899af08843704cd58f321b3a669c0470491333e3cb8750992f15c460d4c65815e02a437586f5192e1342492c5c90b0d229e4fc806700d6183445389f50ba218b44f8856b18ca2492661c43b0b0d31962dd8c52914f019c03588a718ca283263dc7771409229e4fc86790cca019c035860d114e18cc50a862d18f633044f44ca98e56203a63dc9f90c66285431a86310ae216ec62485871986306463d8ccf077a21943cb8ca90b3e334619986d4995316ec4d0809f12c21694236846f13e2177c4f080d115ba32a2667c5bb1342027c4b08ccf0b4a0cec19b846f060e2b72667c9a1013e25842cf80ef13c2177c4f8843d16421b4c409833498f731ec37a8a0898330d3460c48b7916e0222666c46d0b4931fe0728126914f27e42b885bb0c1a229c624858718fe177c4f8844b124b20744fe48a793f215c42dd85a1013e25843068a11106620dc2f785f109fa058c14c8529084e01944538955124a135a661ca011986217a645c7971916202a665c7a9140931ee05780ad0dd631ea664ccab10bd331e39689e4998b109c26b4cc38f762812660c86f17d9310e00d8155188532fe26589f0997b039419b4cbb8eb61a9265cc57118b532de1b48418996732cc4f24cb5874220da659cc09140132b605780ad195932c61f48860995f0e8441c4cad901a32ae3d58a0499530ce440986d0994f1f443a84ca58eb220ca651c75b1065328605580a9020e0dbc0974c9f85f60c7a64ec1ef166519a621d84ca8ccb19943268668993707bc3544c9997b61d4264bc481140132562398b4196820222646c0db064532163478b26908b07bc18f4669942a199432189f90cd23214317860d015a02ac6468845171a105a649c10719230d9c0974c8f8b9a305a646c56b0c5e3232644c0ab01520d341af8c88991b17bc42684d50f2e) (ReplayFast.packedGroup 6 0x2b6a712c1e10d81388e08383449c430e740f5831e9c3f093412581c7043538761e183369c3715142454e1985be1f8a70bc3c7078a2bf270ac7591939384e07283449c2304fc5784e0f918203da5a0c03b078a21342988b4108e914a62f885290bdd38364fc80170026005449f4e0b889e002c48d49138856148c2c4858701aa125427f89129c130bf440b4dfb9bf60502294c5a10b4614a40c8881702820bfc44a88ca923b206456545298d1e1a4c2944913889e244c48e888f0d2e11d2703c3c519fd381646188b69c0720645224529807614a423a800b1245380640c8a9e9bff11342c34dfd873633226fdc8c915b137e62b585a29bef0d741a98a309beb197c33080169be714e42a184d09be30a043c24def835205626f6c361008e09326f5caad0e12291a6f4c2d105aa077a6f3c22b0dd1379652c8a6d1ba62b226f1c2811b2a1d4a6f0cd950ea1377e04d853f0eae27041414ddd8e3e1b7a6edc5430a7e10e26ecc043007e16d26ebc543092137560d481569b87370c55c4dd3878621426e8ca6714a60c0c6e7c3c306fd37363f787f90ea1372e0d681129b9306b408a4dc78e0a1c3c5544dc5815201526e1c75b154937064ca8a0d00f136fe51080ef149d355e086834496fb0be415389dd85361d4a4ecc07502ad275602180410dd1274640b86d30b3a0ce24e6c75113821e524dec1db137927260f78b38938b13b421c49c18ea20a843ab49bd853a07f24dcc1ed166526c62de8c60803f264400f49ad92fa26c24d4c971135926964cc89a8934726544d24981933a268a4acc98d12b1255e4bc895692ab25a44aa49539312254a4a6c985129925164b68944928725d44a1493f930224fa4dac3d316f902764b2809c92672594499492792c6249a01ec02b007900ce4ad803292230084488495d805e355a02ac02b00a90146015805080a700ac029404b8142012a024c0a100910136050804c809700d40254049806a0122026c035009902764ae809c802f005c04e4015802a0272009c0130139007e4e8801e936326f400f49ad9362007a4d4c9d9003d26964ea801e9347277400f4959939a007a4abc9b9003d25564d4801e92a7272400f494d938a007a4a2c9ad003d250e4da801e927f270400f4933934a007a493c9a3003d024e049801e8123024400f40438086007a020c041003d00f601e801e806700cc00f491192b2007a04ac095003d00fe01f801e80cb2444032400b9222002a47cc91111f1235e48888d691cb244447248a592222292044c93f0111226649f8898915b2534456489b929a226a44bc94d112d24664a689189163254c458489592a6225247dc95311f5236e4a988da9187254c46148a392a6228a34cc9570d31241e4ab893291d3255c49348e792ae23a245fc955120d22ee4aa88e69173255445f469992861a62458c9450d31022645d8088915b22e4044406591620192455c8ab00c9226e45680648017226c00548999132002a44bc8970015225644a800a97271e645c94d258b86349268ac6f11a292ffe00b8bfe964300dc5904add80722b72632c6f718c933c600b8cf09803010c600488d804e223268cc68f1a3135761bb8d5c9a5b1bb46964d1786ce345a64ec6f31939219e43c88669807220c60140f9806e03e2172c0a505c90b9e05282e6836b028c0da42e3814a0b8a0f9c02703e503ee01b80fa81ef00dc07b42198072086210bc039042d086e01c821a88e700ec2394475807611d2227c029089d154605385508097008c0254049804601222a9c0a70aa50136011804c9aaf0a746ab4ca18bb6328262bc86b18ad2fee0188bfa8923010c248448b8086122a247c043091d1236021848c88bb00c422e4055807a01522b3c0af0acd038601680e085f302b417c4051807a0142029c03d00a52cbe0218b2e822300fc0884113807e044a11ac041046908c60208230822b00fc08a445980621162071c02d01c5080e0178202846f010411b4233808208ca22fc03108bd116e018845a88c300c42304201805e08020ffc02f03fd07f601781fc9ab700b46ad4ccb8a1a332a605c031181536f62e985ae911b1a3c34a8697001607cc446895511b136ee2e38c5a9b73013c0974db789121ba26dac6890d06070c2f24db38382106a6d8c4eb0ea106fe0df841a9b5f151c29c880c9b5b201c29d880e9b572f543704da989d61ef43a84da78ba216ba6d2c04f0261368e0fd82669b431d343044d9f82a60e4a6cec1730829366e0ce83929b3306a41c94d978ac61a226cac7730eea01e26c9c279072136460b78836916722cc0444d8f85420a126c6c64710c5362e31788629b1311b46974d87852e0c7a6c2c3a9106d360e16082bf0669360606b83a9064135fe17d83531afb0ea441b8d7b82de0c826bcc53d0ea122be032893f115d35de3198d758ae216826b9c8110d4935c60c186848d031a044074d6f900e145c4064d6d85b61f926b5c1c1082d35a632185ae912322440054d678daa039423185b691530b8c03288a911e5245e4a989169acb08943724d63856a0acc19a4d6184fe0e426afc39b072124564ab89149abb1cec2f1882c9ab31e5c4258d589ab7031c0ba80e09ab3169c23186e29aaf076c1004d55809e049a6a9c1dd0721354623186de9a9f0bec1a883389a9b013c2694d4b8f7621a26a4c7970dbd351e10283389a8b))) (q (q (ReplayFast.packedGroup 6 0x3da43178883158e2b0c1ae870f1eda2e4442787970f321e8455a8c79145a177c7b98a9109021ba42db8205020e2e5452d4f73932e283c4eb84930c7a18cc74fc8b71146012c56c88e7119239241ae82fd0ad239a42df82bb102e2bec74f82fd063a0354124814303a63bda63cc35d05fa31e45488f0d15563dc606d8c6c98f3265c50789d70c7a171c56c8ec118f214145c04f6f81b6162a7b6c62f0786296c7b68a2d0bbe3dbc7158a909edf3924387835d1e13265c50789d71e0f18cc31d82fd1cd216fc7838e731e113db64258e490e1e0d744cb8a0f13ae0bf46178f6d156a3d547b78ef31e0e3a6c6474f6f974614bc3f186d5047632327b6c35d185e212c724870f132e283c4eb862f1ede3c1c70b8f6d0b8e3dc43ed850718993dc627f8c4c9edf18bc31d8f6d95223dae2e88ae29ed321444268797078a0f0c1e383bd09260bf444189d7141e2b1c5618a5b06ba1c3c3cc879f156a3bcc45b88a311c20df4516804b0386177c1b38e1f05b610441cd8e5b06422aac066871902561b8436f80ff045a11ec4d2437d8e1e0d744cb8a0f13ae0bf47608f6915561c6437086df040a118c1be8f0d15210df61ae82fd0b8e16842d388111e2a07940eb837d063d3da60f7875d06461a9c0678ea29ecf1b3c40885a09ecb1e844274f63874a20da7b0c2e10fc93d7e1d18f5d8ec620d27adc2b7057e092a7acc797109d3d5e14b883492a3092c124828f05c91e9e4a887a69eab1a5c10486d09ea710d4286845a9ea311b42514f4f914622aa7a6c4651e713d2e45c888f08ca3b5a7a4c0b301f13d1e3478ab69e8b0ad41254f4387423d0617e8ed09e7f07541354ec5915e23bc1d082fd1d893cf634a8e269e7715a46374ed186b63042762cb391d8a3b4279cc5730b413cde17087630fb93cd6012802706493cce21784d69e6309a43cb87a104d623bc457875314053cbe45781ef1e5b25243b44f2b8ad21682794ce9b102d3c9e21584749e4b39a415d4f238bae2b8a760c35b185e3b02790c53d09e13c6678c86009e3f22447794f1d808e2fd408f80cf01f5381e1e383c5116e24844618ef31dae168c231842b1c0e1b7c23a800509261a6434d87469e37011c2534f1983521822778c713008e3bc278bc22f0dd13c5607488910ae6205c21585a09e271b245a04f118dbe2a8a787c20f172935ee17e8d7a9da33b441c24f0d8e322eb2785c6930d22142457842bb85fa0c841c0837f01aa065415d4f079de63c1c2808afa9e130f141e183c71de6381c22088b7115a2bec0048921127a18fc2b485a5102e161c34b844708e935ee1cf8d7a9e0f212c77987db0a122bea782c3c3135e3bca781c1e5064530be17e839f185d3c0600386989dff227c77ec0490951000e001826a9df70d747344ef98b66041c5154ef784d60e1a77ac3a3106a0a341bf4e198f423862779c3c7078a2b62778cba30a6212a24dcc767137138761818e1c9ddf03942d94eed870217a44284eeb8c2232d2774ca2314a22a1c53b8e8f1545002e26b892b00ca267c0054ee79036270a772c81b152906460c880bb02853b8e0cb818d023d3b8634786f30d513b160c98ec49dbf0ae41354edd802a251276dc01513452dc65b8896e9db30724144826a9daf169c2d080bf01ed3b5605985750b453b4e17a880e9da307941354ecf804a008c08c811c9d9b041c0964ecb99923884764c1e515e13b1e4e487689d8b0bf47108321113602d4761c8cd02853b067108afa9d7f206c5564ebd916632d430c861b1c4230a275dc0dd06493ae62f18eb78e4620b275ac73510592e2e31d8b8a9d6714c42d04e958c762f1a736c81b144532867368ca11d66206c5438e9514a13ace40d882d0bb62a1a758c35d05fa0e8465a88351c92332473483210a12079406a8c29118e22ec0a18eaf84d60e12220c8b308822b62756c46309453aae22584a69d531c7c5d64441985211044484ea791d22b62752c4810dd1224e75188170d520c244494ea38d261a444484ea18ade03ea74fcc491d3b14142c54e9b8ada15bc4484e9985b6106274bc1dd0505381e1e38e069d2b345c08385b30b6a0d141a386550db60f6c00a82329d27012c1244e918ad22a4a747c107178717645e14e8d845a12247324e8b95d62aea744c89d116e248c46180f701aa11d4743c44b0b153a1601a803904913a0e05080a504993a0609986049cff112c385858710222cd273ec2b7057e091273dc81d138539e640e89fa9cef109440b4e75903a2aa2738c8470c0a0e6c7384e738ade03542c444418ada11042c34e7182660e02702c3371b06381407c4ca193d2278465089f49cdf112c3564e6d86ea0da450c4b5596aa30a2735c2770ea539a617e839f01ba0c82733c1a3082d399600b80130081398e023824a9cc32f641244e5f9192239c1358385016a050a72ec0470955396e0f78cc89cb307bc35648b595861e6455a42bb857622d272bc53f199539563cb8b789ca71a54728c69715b5393e3d486de9c9b10ec2c54e4b903a2a52724c35d1c430bf47104e47903a2a7a722c3230b0320442c086a89c871e645724e4183ca07ac61c4e3f90322a7271ec56d0ade223a71dc81d147538e6083812a9c6f036c50b4e358af22252719c52d15f938c63b58065129538be6e98a309c5b27fc4e38afc9c57041c2d94e298aee205a713c20d0412) (ReplayFast.packedGroup 6 0xd401c89c303de0922780c35d1d5a392417e8b4d0b9239a47808f1d15293c062e4835d06f618847c48e5b08963c027c4c62f150e270c7c1893d0baa063c51180db17e9324e17e8b4d136e29dc0f78ee90646160464988169f0f029c05287e29ef7011c7034f73815602bc41e86889e0f1724734893c9d3f0f147b24e9d903a1d1c1ae870f103a3ab474e8e9e9e030e6c7808e589d5b3a0c0f789fa9d3b170c31d863d06ba39243878ead109e3c74734863b05fa2d344e18e9d1e0d3db60e1836708293ab62e1835d1c920bf45a6870f0f2e1e643d08e691d5a3c760f78e5b089639fc1cd8e590c1a3c063ac88469d5b2a8c4e18ad915f6153c2238ead0dbd3a7e1ae82fd136e27bc53b81ef0646036c74f48e591ca3c04547881d155207bc78e4f3d86b60d3c5158c7914b13c766e282fd06f6379463c8f3c9e0b062c0da4f0191ca29fc2de8569109a1e5c3cc8ab318de3c22472c851109a1e5c3cc879f11ca371440e87471c920d7417e8b4d0e1e39a478081ef1ef63ba47418afb1c2e3c144d38c7913753c0653b89c313f63c442e48e1708c6153c742c4470945239640e874706ba21343cf87990f2e21441e283c71ba61c3c17e85690b7e239462e85a1006e118c2328f1103de3dec7418e889cf73a8c40b4e759cf602ac05786650d19246617e8ac1158629f41ae89190c5e3a14546881d154e07bc1918e750baa036c5144e7586ba07bc3898a07131e273c1bd8f831536172473f8b350c1e324e34886931efd2466560835d14fa281c4e78dc510a2374c42683c7078a295c48c8a8d18f228a461785cf1de222cc45b88cf118606d478e4c79838617546494919909a1e5c53e8ac10b8615a42d0846308da3c24558437d9dee0bf41be862f1e0224645638c79151e174440e8aa90b5e118c2408cdb156531e63178633153a188473a81ef18f2177c79eca2b1d170d6c6464c79941a265460186830abe2d8c7458846923318bc38789191eda213c5c887970f321e8455a8c79145a3dcc2ef8ae3152124661ae8e4905fa2d343878493123239a440e8f3d03de3ba4741832315f6036c2c088a1102e012c3488693049200e47bf4f3d86ba0bf45a6870f0c5e0dec54385d11f062a5431b86390ad6205c4fd89c30b5e16cc231848101ca2a8c7898f3c9f07300c3108f850c0a06f40ab80c9173d3cf63cc8f3d0da93c4e2b582fd01aa04fc0614e7b815602bc345491986ba0bf45a6870f092615a42df8817123207bc77486910d263a0c7bf803b006e169248cc35d05fa15a440b8e690b7e18cc48c8e791cf63a7e319863b0c7a0d7472482fd169a1c3c783884f0f423a7a49ac89f009524662b480db1846162c2128505089e187448c89349e032b04561835d131e273c24982fd1c92207455381ef0e120c8c06d858101aa224c45088f300963a66126824905660b92742c35d140e263c4e782fd0c6615a454d8621103a2a9c0f787091cb60e6c42388170eb21a443498e59089a3dfa1bec4931dee3c4c74289d7141e2b1c1ae870f10a2374c42683bd078e0f1452d87970f321e7c45b8ad9156a228c470837d145a012c0e183671d32387a742c37b1e023a1451581c31f053e1631086430d0d3e0e506899510a221346f283bd0f2e2aec1b3841508320ee458382c516f93e062a8806512613aee17e839f1d753dfe17e8e211cd20c8c57c8c289dd311343ae8e589d0b124c17e835d0e1e2d344288dd3109a1e643cf88e5103a3ba40f78e830646160406a8e8511263bca472c851078a0f1c6e985690b7e205c2d0842b08ea2d0449180a1014a239470f4f019e020d6c17e8f7d903a036c6368aa89e030d6c17e8b4d185e21446e9884d078e0f143cc879f1ef63df440e89c313f63bcc45b88b301b6173446188cf064606d40f2811b1d3603ec78088169efb0d6c61782fd169a38842e3881d1d393dee1ad8f6985fa3dc274ec9c313f6036c61185691d3a385a789cac1158621444c88a09077a0f0c52b8f131452070c2ef8367082a0edc5b18d1d0abe1a32789c4931e262a34426835d185e3884503898f139e0bf47b48ef31c2e036c2e6832303ca3a6c74e85889ed31e5c1e18a57077a0d744c88a090a421e8c5588ab9103a120455386e91cb608bc116839b16fa39940de84169e270f1c50382fd0b8e21342b485a1102e10ac7894ef79ed23bda49ec8ad15b224f431f856b15f63de62238f778c1e161a7bac5d51c553b5e2e18ed69e131b7c40e87469def371417e888313ae283c5638ac315020d74710859d190e28b40e18699152217546498a5b07860cdc5ca8ae5040e2e440cc82bf0112381447780bb1ded1a661ae8e2115861c3c5408997141e275c17e85c30c7a18ec3198f09109e2d743d088ad15b223342b48e69102e2bec2a78447124a128c2c5850908ca035472c8699028607541c34f1589d613942b34c8786ba38843878997141e275c02385cf185e381c643884f0f42036c5fa818f115a23540da4e07974614bc2544bf797ee047a643c84b1c2e153c3ed85071cb916765408ac3158e265c50789d71b8a0bf44288dd3109a0f1c1e28a5b0f2e1e643cf88ad15b2231446a859d145a070c1b38e07152217546434e07956a283c4eb8a81158e170c2b48e07102d1676387835d05fa011c2e78c2f1d8206d42a7811f1e3a12a478a859d03ca205c0e982489ed3)) (q (ReplayFast.packedGroup 6 0x186430d8afb07023a7c5c8819515b11f5e1d087d71482206c69b8a3a8faf29044d5896b13c6290c3eb8ea11dee0d7c50b85d51df13bde4d5896b13c60e8417e8ef7064218ec06d8a370baa285a750c62f078628c452089ab12d6278c750835f142e38ac77ccf89146d3abe3808a3a9d4318bc1e18a31078e26ac4b589e3196a3d7c77b86190c3618ec57d8a3711a238ac2d981b5142e039466fc5cd19bd1f5e52089ab13c625ac78045e9839a07ca001c59d05fa1f5c7508f8b1f1a17a42f085d30006259c1ad8b4c80070bf41d08f2d00060d6c4d38a1f1f1e18f477c400385fa0e8479680028bd30e8417e8f350bd2328605380a51d7a2d263828f3c8bd30e8469b8b49069e3b9c1ad8cb51ebe17a430c861b15f6328431e863b1e292d264e48ebd13922d24001ccb50c363d7c30c88af11de0e8417e8eaf06fe3a7c0014f8d9f163a841d082fd1f1a17842e98f2d1f220d6c4d389671f1e3bda7c8c2fd07423cb45a68f8f1f213e4e06d811c9f230e8417e8ed1134e3bda7c7c63b1da2287a7c6cea11f1a3e2a650ce6d111232847724f8d874220d43ad83c31d7a3b9c5a483bd0c5e0dec65a8ef70c1a184431d88890d0e06f40e0881b14a22a5454383690c0a355c0ab4f8b9d42263c5038f8b0bc228a41ad8ec69f17281c4c7862f1d8e0d6c51488890386387c3434ec7874232d441a86190c36388445789491d8d3cb676889de9d4321447968ea09e7b1d6c3f24f2d874220d43ad8ebd16923b9c7804ebd903627ea750c851077a0f0c52b83691112206c1a18aa713920d6c51481c3083238e620a82c7054a0be23ebc59d0fae3cb471c899313a6282c7508ebd06b628ac2ea8a8f0c7a18ec77c4ebd9c723cf475e4f898c763bda79eca0b13a6264c1d082fd1dee18ec79e4f319da228aa750cea11e5a38e41a78a5906b628ac3178e2b151e18f431d8a0b13a6264c77cc3a1196a20d47af87610c362bec78a4ea19d423be22f4c3a105fa32d42f483809df33cb471c8ebd9416274c4c98eaf87420bf41c08e9f1722065475e4ea19e5a38e4757835b145632d47af83c314b2282c4e989930c5e3a8431d8e2b151d3abe7968e391c420f0c52c8a0b13a6264c31783a105fa32d441a8d7b0ec2385c31d8a8f1da23be271cc3a105fa0d743878cb5106a3d7c79a831f1d3e35ec3ac876103ca38e41bf8f31109d38e66bd82fd07423cd44258f8718523b1445d85e91d5d1f5e2ce8f2d10a21f5c71c4f3d9da22a3c2ea8a2a8faf0d743eb88509e5b0e84560898f140e0d7472d8e49196a20d46bd8f098a123c1e4578f2c9c73264c4e98a0b1e01324e0e18c928faf0f141e183c7109a1e643eb8eeb1c71387e3068cb48faf1e7c3cc8e2105fa2d341e283c307421c3c65a88351af61d843eb88ab1c2e238401a8e1e9e0321343cf8ef7996a3d7c750c61b0c32385a72fc5bf1e5538e659c81e51c4238e410d88df05fa0e841908cb51af6397a71cc0a1014a282c701c70f0495324e1b38e388b3b0df4701837d19261672745c5350acd38ee34a8816992718bc17e88191586324c40d8aab03de38ec54885af1d423a2c5164ea19112070c1ba86870d1620b428a84b50a6e159a74ec4af0866116a71dc8891926206c55581ef1422265c4cc8a0f13ae18bc31e863b0c662a7c71d835b145a070c34386230c3e01e41438f151d761c147804e3b90362aac3828997141e275c7834e2f9cf62b62649ca0f13ae16ec2f085d30bba28b45488a810c7a18ec74f88ad11aa036c1ad8e69036a2fd245ec8bd0c7d321e21b853d09152c1e343868d0a72159a2cec37d10321674508899911120dec4288dd3109a0ef452d87970f322af41b48ab5068608bc5be8419082607041dd829f160d2d062e98a8a923323440da48e5909a1e64557459d90322b0a1bec37d1482290c4d5896d12d627944f18a4505fa220c2ce8a3511ca18bc2e48e9f103a28ec2258a3f192628e431b86390ad62b6440b858b01aa3a8a472ca43148228d46e289ab13c638bc19488e5146e31e450b85cf06be30bc428884d1d3e0f1c3cf88b3116e207446788c3147606d422580db02363a842c548e59486290451a85c3109a1e5c3cc8a3d1e763c222cec37d148a2904521859d0c5e239451b85d1103a28ec48c85ae927b24b42a8491988c6120466d8a3c91cb26ac4b589e3148a0bf431e863b0c66207451d85690b7e205c74f8ad9120e3a8c06a8e730b1611343508ebb0c391676520859d146e38bc42685d112da27943cb8799147a1204374822f045a16bc388c64f0c9639922cec49313c60bf42b485bf0b3a38ea34cc0cd0b15167640b868f0d22168442883c716810df61be8dc51dee0bf448c8711158e2a042ce835d0c5e321c516869903862a442ea8c790d0e1a2c52d851507860cdc2b380e50a6e16da388cdc511ca24f474e8a8f1e7a20745548abb14fe1c4450689950c5e324c54e86390c6e282c4e989931e0f3c1c78acad91de63d92783ce211cd23c067748afa9927188464986010d1213940e08b6315d6211a74ec62f0b2218cc54e86211b6a2aec649cf150c0124f66e28e9d06ba1c3c40e82491d5a3a7c6498f01109e2b941e38e4906ba0bf45a685c91cd224f45d1852f1c0e128c023844b14462a1c63c8a509e030d7438782491d5a3a7c72482fd169a14cc78086391e0d3c763ac8e588493) (ReplayFast.packedGroup 6 0x7bc4b1895b00423ba47ed8b349fcf1a44349888e9fcb0044007800d0e3a1cdc4a98b2b12893f8e3b8898c9fc31e643ee4fdf805a00ac7664fd79fae007a7eec7671fb71a443498af09fb326147ebcf9d12a53f562b485c118b53f4e3e1898c9fa3377c4c64fcf813a1f044c64fcd87b221d44314fcb85822bf27e4c75b003d3f1e73981f103d23f1606e8fc3889a11145784fc1834a18127dfc02d005606e408181269f7b1dec3bc80789f77083c34a833901e622527dcc46d1a3d3ede39a84d29f6b11bc2388ada9f671dbc4024fb18ad217047b74faf8aca13427d6c43309213eae2b2868c853f0e4c14f83989f53204c18f4fa787d20e427d2c6050c160614287807895df07a45774fa3874e1d9c41a4fa18d260bfc40b4f9d8d1e1bb43cc8f9d0d9d3e7e01d8fa09f3b1e64426852f1f3e00ec4278f9d03361bb4347875b1f0e1f6c459892d0d4a14bc27f85509f432bec7c54f9f8f321bb4347875b0fb612543524f9d857a34b27cdc817066e0cd434a80e71f3303ac56e4f9787420c827cac87b17353e360d281109f1714bc7bdc19b15b13d2e19b82bd06713cd62b984650b493be6113836d04c5237e067830106411ae6399804f099d015677c859d11be1ae402a4eb186b6272235cc5bb06f620bc44583c3077a1ae452c8f431456177c2ea81c306ce371420c82a5077606140c0812701ca3ac2762c015002e00fa758ca8f0ad229fc44585a30b4a18bc231846d1b6a2acc40187f70dbd1ae61d083c5078e0bf465a8f350d723d2c30885df1d8a27bc75846b987420bf41ae8c1080ab16741bd8ef9105e237c44583a107860ef473a86b91ef63e2402a8a589ef71ae42ce837b1df220bc46f888b1cea0e841e183bd14a201567c680551f151ae62ce837b1df220bc46f888b1cea0f0c1de8f8d0d72296402a8a2a8d733e342ce837b1df220bc46f888b07860ef435c8dc51d8a292c7bd8a1c9f1f070c0984f7b86ce070c20c8131054a06041dd4efb8c6e2f1a46fcef90742167417e88df1da20f0c1de8f7b078a0f0c1e383bd1e96177c77d4f4b996a184417e83a11e6a277c75848df9df20e841e183bd0b3a3d2c7a188df1f123dea46fc88b11bd3d2e1e183bd0b3a3e347a58f7b91163dea7a5cef907860ef42ce8f8f1df73b144458f4a9d8b0d741d083c505fa1c4c2e48e491df632d479a83210c2218642c28d0f1d893e3e77c86b98b3a222c73a8565196a183434681c312d2014435c4f8d9e863be27c5ca2b14463e261ae8e5a9efb1ea437046b9911639d42b2872b09a61ae422b880f05ea01e40e08e1f0d193dee52c8f6d14553d2e5258f6d14393c7e2e785c5151d3be61e1859d05fa086c40c8a5b1df20e6c78f85e11da228b278fc88506d220b440d871d0e6a2aac55a8a811e2b07bc2258ee09df3206444283c314b60da41de8f15082a06cc06d8f1f0b76177477c4f1f81b60da441687351502318e2e58bf49127101c5e0421b8786167417e88930b76086c1cd8c6313ae283c4cb8a5b158e0d7418f832103ca033460880d5145a177c2ea81c306ce37145408a91024e15a40728c5d0b4a18ec2328f1e98c70e6c2dd83c3077a0bf443f8f4b132a283452c8b630c52158c7688a2b0bbe17541b38a8f1b6a0d143178c629e9721fc1cd85bb07860f1c17e835d1c92396c5a6831f0642079477d80db01aa20744e1898513f627f451183b716c6177c2ea81c31a3a13e42b18a77150e1a24614862f1e95343e05380a1095627ba10dc5bb078a0f0c1e383bd0faa0bf468789d7141e265c5638f1511160d747248c2f01b6086c1918aab03c207947c58f8f1efa3e3431d8a910ba22a043898f7a9efb1dbc55e4d0f877a21fc6878995141a3df443f88470ee22aea687c87f078a0f0c1e383bd0faa0bf41ae8e49169a3bec10d881d1386237c06d832303ca3e2c3068d0f108d3df633d841705ea3472798c633150d224e1e183bd0b3a0bf44498995141a2b1c43f8f7d07362d8c31485630d1a070c7984f7d90fe29647b68a2b06b63df2449c3c3077a0bf41bd835d11260e6c6088f891422296c516888b00ab070c1b38419054a0eec0c281810d1a04c42b280549f130bf41ae839b1822396c1e1881d10fe39d44c28a23076e3e240e18d1d1f23158c3464f8996c600ac016897112d226660e183670261224e1ae83c3077a0bf44498e5b18223c5443f881d11bf29447b68a2291270d741e283c3078e0ef43ea82fd073e0e7410d88df13ae283c4cc899714222aac78a888b0b9a036c19181e103ca3e2c30688931f1e3e247c6c84d178e1e5c7c68ab49f1f385c77985051d36162a7c6c7150dbe201436085650ac610cc22c4f8b81b617347398c230b123a6c07d4f898c5e1a0c343856503663be65fa8a809127222c449878291bf1f541e183c5073a086c1de887f1cea20744c28a5111be18343108d1d152a0bd42b5841306ce323c51148df90fe39d44238b9d1127070477c421b86ba0bf434d81ef0e122d34191824901aa1604449881711be23cc349868f04353e0e17a84169e7b15ac2f84f2d8b9e397278aca5b145a222c7b64f0185ea202a77cc4170ffa1a3277bc1c308291f5e3218f828437086c172824481f7230446880fb036a046a2cec59d000629043eb8ef69d430e8417e8cb51ebe3a844284ef790a226ac4b589e307420bf465a8f5f1d43)))) (q (q (ReplayFast.packedGroup 6 0x256c01082990756241445785070d522be6349869115f132f60f7835305f60c8c06d8cbc9eff0f2c19b819910a135062828832997b07bc3848cbd1a81372605a81409a830d4c17d88331946264419189690386222c2c08ffd0d3932f61a981ef05f61c2418f8831200102e64b88fcf133a32f405c837d1efe40141a98d410c1a08e417d882112c600440078021001a1864308861b127e37244aa85e51fc6304406d864307360e9c1918605185222ac0a988db03e6071c0e68335102e0ef48308959072214848264dc986fa00b4015800d06e2070c2ea8127022a3724821500586a616ec6a0897904720bec4b1895b005a00ac01087071f46186430d844b200a2bec80c88a112d201240e185d50956049c4be8ba301ca348c808cf4b15b13dfe6a0897906a60bec008800f001a407c4aa85cf1b0240444c882f71efe26147d1901992c6256c010861901b60c8c2258c2903d238f42c54f7f86a60bec037802b001e00bc3968f7f0ede09843ac8205106a0cd41cd83bd07220b34142501185f60d4c7f18d8112c6256c0108f5d0c32304457d88311fb240363cf90109ebb0e9c7ae4fe3879603ac19b4fd98e1a258c4ad8021109a213c3ed819b079215342a78afc9a830044007800d1fc6007c806901f12aa350439387331fb13506018802b0022003c006802f09a6133c2a58463203226b424089531f3a1e6437a89851a821f6a80cc5692032171c2d2501f86e23e3a80cc0e501de40ac4b4500d86a60bec008800f001a16ec2ef85d112aa25f460886190c360e9c80c4fe386a60bec0158011001e003401782f70e723fbc1308371040a255419c80ef135a1296018802b0aca174426940b9997a0df41bd8fcf133a25c4018802b0022003c006802f094a0bdc44580b912ae1ce42b282610f1a133416a86dd046d129617d896312b600c4008800f00420034017801f1946261425289790e1a20dc41983a9074e1d643b086c1185222ac38d89530f3217246a28e731c7a38ec44a44a58022003c006801f19462614018802f0e66329436040b98172261405fcff91efd02e611c835305f6258c008800f00420034383883710663e8c1d487590eca30a44558afb12b2228c806880b100e152c39089530d1e205c05c832303d21a8c05f84a3094a173c02440bf92c6256c010846b08ce223c05f83371e96407a05cc68f11760bec4ad802101720c74354843f111e084c0eb8335057209b27bfc031005e1cb43604cbd847225c41be8011001e00344d283b1197a25547bf89911102417c7f18846a0bf036c2e690309eff00340078011134a0ec41a982fb06f63dfc82f506192c6256c0108e3d1166071c0e483c91ac6360c161505f801a003c00889a512c6256c0108883103a26142e680db18220c8c818829503d2211c3ac905d102215b42b78e9b18421a9444a88a1089a22ac02681690241417606d85cd12c60084647858b02e2141482dc3ab1136240a825c6a1102d3dfe3808f29903a261265ec37119792f8e4408be2997b0df41d8802d0056003444181c31f1e105409385d507ae04521bec9711f9e2674016802b0022003c006897506060f0c825905b13463ca41a9896903860df44b68371197a049a1bec00d001e00444d2881d130a3ca44b4899d13460d4c0e1888307860c0c4b1895b004208e438481ef06fa3ff41918337066a16040728207102e40ac34889791efe112c73f85090d593ff6018802d00560044007800d0b7616fc2e481291ffa26b21bec37d13393ff64ab85651ffa132a794c011001e00344d189a5133a20744c280db06b20f0c181896312b600841918dd3109e2e4419b8335038e06646c180e715b23a8c794505b801a003c008904b20b320644d2505786ea3e3a82ac44b1f61412e4ba8fcf209625c2829c6191065412e4ce904b07420f0c181896312b632d44278dd317223bb4828cd7b05753e3e016802b1f1d412e016802b069a0d441a98969132a3f462f08f8e9f9f3f3c825905107b20f841f1809d001e3f42828cfcf209f21ec430504d84fe02721fac02d00560fe41fa8126a0973f3c823504987fe1a1a41dc3910ea60e6c3ac883aa08f21ec42f503f82a640fc3054fcfa0723f3a822c01100e21d24278504382a61812820c1530c0e40fe3a78398a0730f8c43d9038a07b0e6c423503b90f6218a81cc65310c540de06d8f969fa73e544d64fcf9fa63f3a81ac3b107213fb607281071fd940ce1af8c10a0630044007800d0c1a188449f902f8ad61622816c86f180140ae016802b0386177c09450298b7e3122813c86d10bd409627f85011899408e0b8816d189140860f48e9aa03f0f2c56c501d8c762e2280dc11d1e0a048280cc963004215a40778c5b066e3d2c7cf85a49d17070c34386890bbe3a2a80bc7c7013940561d08834a027088c1ed8348a023360c56c500f8792360c427500d92c600440078021001a1e5c3d4884f109a254c1e48f9f0dde2eea805c27f0ea540262cf85b91359401e34e8832a00b0d344b1895b0022003c010800d06e225547d180db18520c8c0f48e3d102e400e350858aa00339640f78fff8b0a0c8a7fec5ad0d151a7640b869d0b0d3fee0e184189ff31dbc4c64fef805600bc7f74ff78aca134a7fac70903de1a9a592c65116493fce329809c9fe33f7c4d64fef85ee099a7f6cc5f12f93fae302893e9fd3) (q (ReplayFast.packedGroup 6 0x24fc306899d175202fc05c86490c0a054c0d28975068a0d942ce483b801e00440068acd175220744d280b9196a20dc4a1839b21160e4c166809d1a2e054c84c4071801e0044006881d134a2b345d480b900e232d44ac89431076259404e8d1712aa308c7e94965801a0044007881d134a01c465a894312b22ea405c806d0f8225944348def18e22eca41dc7c3059a20ea4b2c7c10cb621a2038cacd175200340078011103a269405c803100e200bc3068611127e191c43489650c0a180416a8541034a13c482283450f761b0412b8232959b2ea4008800f001a206c4d180b906960d0c0728ea1001a003c008881d134a2b344ce8ba901720d0c1a6834b01ca206c4d180bf003e258c010810712aa036c2e68f5d02363b1c30d861915f641064688ff9836a3fae0c6818f10a13b1e008800f001a206c4d1881d134a02fc00f8ba901720d0c1a685cd01b6258c4ad80210b1220dc419881507521d8460283231c822512566cba901720d2c008800f001a206c4d1881d134a3b1c083895501b61734835893f0cae40ea4b2cba910d22594037806d002201c43028601159a150482084f09d8f0044007800d1036268c5d480b906860d2c0728ea192fa16fc62e862f21120044007800d1036268c2df881d134a02e408181a512aa036c611906b0c1a3faa5d4c3bd0022003c006881d134a02fc00f80b912c6256c01083df07a6267475089748fdf21a43f78862817f2ea4008800f001a02fc4a290910faa20744d280b912c600841e98ec712e92ea64458011001a003c7fc89531036268c05f89450dfa420c4be85bf212215a405c909b12f211b42d280e5068a0d2c1b3820504660b1c4aa86d31752204c768509b8022003c00690831ff220744d2806f006200ac01785650e56133436084910eb21dbc04d8835050a422a841d08321230044007800d1036268c1ae80bf12d9420e8418011001e003440e89a5017200ac63c90912133255449f909781b641aa84ac3672127041c5db50918022003c00680bf128a420c40e89a5017200c40158071005e222c63c864312aa036c84886c1094a1d643b7897910662fd430681b30c021a242ae84f0a123003c0068011005602e463c895501b6222c05f894521063fe4357872b12f2011c08e80e50b7212342a2809b0aba08cc405834b07fa0d1a847c1070baa2e7a846c3e910d1420e008800f001a206c84189a29ff300c401787151ff21b02845c00d001e004440e89a507360e841c88942a1130d9c0894125824a174c089508785aa08ca842c367038610425d4c39b01720044007800d1eda105c4aa81b3008e048408f831d01ca2ea2841c5c912ae1cac25250818602205a83fc233069541f643c907898ff25e4016802b12fa17942b4846d038631fc2d2507b837a1a1283cc3df10c141de1ef899ca03f16ec4be85c7203e25a283ac1d1038e0c7a839c3070ade205a838c8e111e92d6e2258b5b184141063e087c320820272613c1b3184d3fce3288ff2a0df184441b506d973e24fa835c56b0c221622834c6cd0b41419e3cc86d48dcf0894373500987364022832c27f0731418e455906191b607ca82bc52f0d9d405e3e29016a09b20644ca5043859a1d4a815c5d50b652c2e13f8b0aa03320744d24ec983d63b22806c63b08d21682804c39312853c2e4b1895b004231343568f0b0d513fde018802b0e723fda802c851172222f27e7c8911f153ca606d812099df046c0d9868692e3172c67740b98022003c00680b9132a25c482c4eb58022003c00687350e463f5a6afc5d30b6525c64b889850172206c4ca4971817226544b88c3192d22be62f090569323221c75a497192e2003c0068011017226547e7899d1322262457c88ff12892be61a882fb005600bc1b9872504c60814444882d0ba630c44be49919f3a264447f896d06e6241639b8fee91ff036c0f78b3686fb08c437440b986fa25c403780310022003c006802f0172251447f8985120a269457c86eb0e1e1c4c37e86c11322255c4c487590ede3ca43da87b3050a02741eb8d5f10693ca600786e104620b1c3c64af992e23f3c4ce837d0022003c00680b9128a23fc4c28905134a0d4c17d896312b600c4010802f1efe3ca43608af912a6083c19c83350792256480287970f461e643a98ad9132209a439589790b92402434b86951122035473983230c32186c0f58afaa013256c01088171d3607940eb500581ca0044007800d109a1b54317846320112be601789711f9e26741be8011001e003405c894511fe26140188905134a3ca436082fb06a63dfc4b1895b00421c5438c801f12f23d742e49005109e21341de83c9201a186430d8f9f15f22bec4188ad906422e8c2c284a2a01b3d744b1895b0022003c010800d106620dc3b0895907360ea41c9839115f609fc56c85210c6e02740a9893ea00b0df4008800f00e200343cb89590ea21d4c13f82310dd214f4277809d09160f5c32c8153072618147fec39b1fb3183441b4f2985f60d4c3ac8833106a186430d83a715f23fe44c84af992c6008457d892f1efe2be43ed8fd9197b2e8c2a84af992c6256c80649058022003c00689451e5223fe1bd8cbd120a23fc0f7870906a60bec191831f02da0eac1488299049a3964225889f01b6012a482c1ef0e120d4c17d895b00420c8c18f890515f23fd2482c16d12c6) (ReplayFast.packedGroup 6 0xc40388985159a2722018cacd00e22614008800f001a2694036899d013a0fd44aa803112ea0bf40178f71128900be0388985017200ac008800f001a00bc1318fef044e0814482801e80630044007800d1032268c036899d07ea02e45db89b5034a00c2482cd2d12a50276826806d013a2672036c0b907be330403681ad068902764418acd07ea01c44c2800f001a004405c803107ba06f41a1841508320e6c1d8825512ea396c4a2403180220034007895500e226140108acd017200c42e8897d022615a406d8bb70b1625d417e904b064500c64418011001a003c4aa8021159a02e4018809d068a039406d903119dd027644180b907b602742ac905f0d0500c63178b8d017200c4015800d068a0d0c08985ad0c96132c04e8673058e10621fac0bf004101b605c83df198221bc1a1886105aa30c2010c071130a25e42258011001e003448289a3159a2be4010897d189a183405c802d0056258c4ad81c31312049c0728fed0c5e3c2c4d28cc1133a3f4c49f806d07360ec44ba82fd1cb60fd44b6406d81723efc036800d1fbe3fa60ab86049e1701c44c28979159a1bac2b48f0b1fbe25d417e8b39202a1a7c40b4fdf80e202e41e98d2b1eda222c3a34f0b905e01c44c2844b0ad2162c007800d00220354626816f017201bc036839b077620d41e98d2b0ece25140f78f0a92c701c44c2897908960044007800d210e00864bc8af90dd60044007800d120a268c05c89631fbe25547f4899d0b2201c44c2844b0022003c00680db0042162c072856b20d9410e06d89709fd302e44c6c3df1f29258e4bc8af90dd60044007800d120a268c05c898d068a0394083895512c63e544ce49638b22008207dc2d520850086038898508962b3405c832912c6008406d8b5b0b1e162c08d8509102215bc7f5816b166a03ec0f88afa931b01c44c2897908960044007800d017201b41de83d307b60f741ef8157013a2674428862f131a26947f4893f0c4218127f4c56b0b16036c2ea8968931b0044007800d131a2dfc49f856b1fcb18442c34fd38ae2422a482caf912f22b34007800d002224144a28071130a112c3758011001e00347f28ec71cb2007c06e80d50ebe3fa2763c1ef18da204c59a4af992f201c44c28011001e00347e989951d8e221c416844b15f2174c843c955170225f2763c00d001e004440c89a500e226144828945159a02e4037801f1d8e2624092c9c912860f4c5db8343045e0be4444800d105a10640cf81249d8f0044007800d128a01c44c280b90d8621f440c89a513923e744a1899d07a621848438342920b01c44c28011001e0034750890512a63b1c00f4fd392f201c44c280b900560044007800d005e1c1c848896d04c6088c1138fef040a254c00f8d2d1a321a3c7e9899d08da1b441a289ad0f2e043c04e865f10d142464bc9091159a01c44c28707089601c44c281ef0022003c0068e591dc21d644c489590f52393c3708463040a128c122854b05b62022848c011001e0034848801e887f10fc34886a8a1330bfc447509180e22614383844b1cb201c44c2844b0ebe07bc59a88110b16035406e8fe897a703945e9508b8c66168a844c55d1009420e5d185529b9701c44c2868f0172003410282230da234b43cb899d10d218bc0d68fed013a197c6e54ff381720fa4430834310c60b547f950779b96218a822c63310a13be6435886290fb01c44c28011001e003443e8875134a3e744ce4b858172176c7ef4acd801e0034008834d159a265405c8b85133a0f7c43a8345208a25541ad896d1df206b4431504581720d341ef834310ea3efc77c8861202f003c80b90869df302e41a683df068621d4111886310c230c62a3809c970b30c4007800d00222b344ca80b900da0f4c1ed83dd12ea055c04e8819134a32d4306861112b22e1449f4c31801e00340088acd132a3be44a2835b18613be605c8acd132a0d3403889850022003c0068d2b1df2254c822801f1f3a4162822c34d1fdd402627587ad0ea13f4e015802f04c60814038898501720044007800d003e34b483b4ef980e22614008800d001e3a844a987370e76007c4bc8ec798ca4162750c0b9005600bc63fc7251df10fd663f80b9005600bc1fb83f50682097263fc071130a02e4008800f001a34ac1a28953020e1a3c4be8bb38ad2205a566c34d01720044007800d159a26245d98d2b18fd2ece1a680b90022003c00683bd07be0f6c1ee899d013a213c3cb8bb3044e31fe1ae8944976702e41a386e901ca118c244897d175315a42d24acd90420d34008800f001a256c1af895492b702e40158c791f1e177c63f40bf8bbe3e3a038c011001e003440d89a3017200ac03885cd0b7e25a463c89ac80e32ea4008800f001a20744d2806d00e2026405f893f02b2184465a9009106d02fe008800f001a20744d28071131a13ac05f88330c1a1b663228600817f003c0068011103a269405f801f00e226345d983a909d63d74566820512c6256c0188021005e1d643b088310d821d444558e730dd61e5c36c89530da237be34a869711292ece2758837106a18343ac89658c0220ee2a3875080e30044007800d1036268c40e89a5017e007c038899d1eba2b3410280b912c6256c010883b0c36186457d8965013a0ac411789530dea1e645ae86d51f1621324b2c00d0022003c40e89a50c22))) (q (q (ReplayFast.packedGroup 6 0x3a44f490a1099610ec84f845f0b42107450089a1013e258442688510f2e1e7c37482052099428636d8b8d0695427e4d0809f12c220442b9884d0d521e843cf81e715b5427666380af015201ac26884d30866117a845c0af015618bc3424cc798b2280405780a90e3213442698463087615a405780ab0b4218bc342860d0b0d31662c880af0152427462c85bf2116331c4f885690b42118c268872b17a22822663c9a1015e02b404f896108da306c2d38f67102215d42b987970f321e8c42886d3141228140cb876f1c4e331c4044c598b22316484ec6c3015e02a404786eb0df63eb44f84c598116023404786331c1a02ac31780af0d0a15a42df86211422183431d863d1342027c4b08587087631642c48833106e05b4283829915f62b643d2909b8daa0af4427508b93fa422c73a50918d52204c1914fad89a23eb4269508b9106222c5088f9d1411421e04488e3042d41de3bc845520db1d442a28438a0bf0bdc403505d87722baa826c475123e248c448889d03ce0ad4122504b8b92314a818c2810ea92c0e3a482ab16061e1280fc27f07220b5c3a94f65856a3d9280bc833106e1d841d28c28a01710f42c2832706420a5c0e5830115e1400616b83f301321f3a7fbc51d030a01e271ac5771c693fce0b981589fe31ecc32585489fdf17bc79e88510a5a064c05a8161058222b445b8ad9119a225475181411fdb0c2440b4dfb8bee17bc0c981651bf53f7e3908fd7844a1b8261fc765187d3f3e1d083a7079a22fc6144fc787c6218a7dfc86f1f7b1f1c7d2c3e110c13e3e4f480150026005c4d44f7b91020bdc4074b5b8b922d6a7b8c56511161a3279cd073060a225278dc69f1f512f661e18ae5066a1e5c5ec495593c2005400b801312a93c2e17d8bbe989f21b46274ecd883e3ce2006c00d1f491c4600687109d8b00347624ec7801a3ef2746c00d1d1939960068e649bc700346f14df1801a37c2049c00d012537860068de081230034048403f801a00fa04ac00d0129010600680409bb300346ec4043801a010a4eac00d13a91e0e00687829a3b003468e4785801a1e126cac00d1b291e4e0068792973b00345ce4b63801a2d8a586c00d161901e6006807895d700345754b09801a2c226e0c56918970bec40b4c199cea15a42df8c19015e02ac054808d0116023c2ef89e101b6308c2c5860d0876313c34489631c1a18bc07485a11d8e312a4fccc490ad2162c306844b13fa37044fc8c4f815e02ac6274dc1a0d62074508466580d601a40338dc118de023c045808d1c1a15c4332862f0b76164405780a90bca278406d85a10b4603a47638e4d09993b1e06d84930ae230644d0809f12c21bac647860f0c26162c20f8ec70736211c40e875913fa21f457789e516661c9c5004ec79342027c4b08321064e0bfc5778e0a98df023c045808d1c1a15c431785bb18dd3ad60c2817907293a867e38c489cb718cc4264dcb8e4e1b926a1c17702ad34fe3cb86e89a6b0a741414b4b801a2d2a64fc17b082d309e1a98c9e970b14947bd4b4b8f2e1e644ea895295df11342228aee933b0af47e74995969611bc26c8430930b159438f84cc92fb169429785a292db083473e86d092d303b42d1818f0235258e2d18c27023521f62b4858b03de00ac2228323064e204c18090230d4e225414c88aa817307846a1407186ca0f4c695402d801a010401f82fb05fa26a465f8942805707a417f8322804303bc08d401181b6256a007c7371059003601085bb00e20d340068f8f12d1003600685c112f900360158995069a16ec008800f001a2e144aa8d3f06b6255c69a896c80570d342dd80b9005a00ac1ae835f12da25a4766901e80e30044007800d00e2268c01085cd12d202e42df89ad005631e2038c0210b7602e4008800f001a01c44b68ea106da254c69f89571fee1cec00f887d105901c60388985004216ec008800f001a258c40c89a5111220b469f89571d6a26744e48ff3128534fe2dd80b90022003c00685cb0b7a3fc44b4496386d202e2010c0b90042258c1b3896899df1efc8054c318f76218257cc86b10c12b363d487509313069408949798fd61a224bac7211769258e038898500422b3405c8011001e003406d836906ca268c4a2870903de0c8c1938813102a0bf43538589053220c482e495b8e163b1a482c48d0b711296072834a87eb03b431a8c5c824b1bcc236844b1e3503ee1cd906e80db18e44284031821e0d2a017c0db064d008605c802f133a0f7c1a28343004221ec4308863035a405a010c0b9005e26741ef834500420034018899510ea357469f907680630044006800f017200bc4ce83df1a56254c010806d003e0d0c018834480db1ce47f7403180e226143778dca805f01c44c2803100420044007800d00da00bc39c87271fad01be7ce801e80db00c4038898500422b3405c806f0022003c006894500da007c7ce898901f6265475a812481f70044007800d128a01c44c2806d003e1c14018875b159a328c7fa8813200101b6008800f001a25140188021159a01c44c280b900da3ad438f89a312a61a3c4e48ff512861d641e9834304660b54163888b0aca202a05fc0fb046501b601080bf00422b34038898501720044007800d00da250c1e98bb70686081404e89a30e1207bc12282db094a222c08981bd083102762ee899080db) (ReplayFast.packedGroup 6 0x28444d0809f011a022c4b0808f00d618bc3268643142a3834308856b0b12161c42684451fdd01ae63d883d13ea199450880af01561a142e889f100d61d6c67e406b88961c1c6108b5b106a20cc35686910d26186414a8c3480d327842e6883d13ea199450889a1015e02ac04f808d0116258404780690ba21a14317864d0c86285470686110ad6162406c858720de20cc79e85ef109a214427d8c2c80d327846638c7b00d2222c50489f113ea31ac7e5900b142a199450882dd106a20dc3b0861b00d50b763328a111eba036c045808d011e38342e6883d1342027c4b083a9074227b4302860102aa428416e88310ec216245028c291c7a13b449950a1909a1e5c502875309da4282805c87b18f53f2e3328a111d1315ac673c611191d31ae2e686651422268404f808d01162584047862f0c9a190c6358a1498f7173441e89f50cca28444d080af0156027c046808b12c2023c73a868918b217443178643142a27c4635ce0d0c2215ac2c480d90b0e41bc4198f3d0bde21344288447185b0a640c9852d1f9501ae2e689a1013e25848058b4e80d301a41cd87590cca20d450840698eb220f44fa8665142202bc055808d0116023c034806b0d1101a60348bbd141101ae3218c811c1901a64f0875900d201ac33287d50f2231ec2e6883d13ea2844046808b011e036c8358e0d0c8618043a68c6b10a240541de8c2c998f0d7c4f04c7b85ba31ae43d8a1485bb27d4055883d015e18bc34285d113e21c346378665142220cc30d86110c3231ac16e4c6f8a4a14cc3ed4c6b8b9a06640c780db06be046a16ec9a1013e258431f893b12822bec44e82dd0f421f72332c8830cc930568018c8c93f313b43004665903228344fc87591cea30544fe866513ea17542e889e113e2315e06d8b5a989f0a0c3ab4c19809a0482332c665142a206450689f90eb202bc0558ce70d1218bc73a85bb103a28144fe877114121c048578c190d4e0c445d94c198ad216842d189a1013e2584347842b109a21443d0879f032e2b647518cc701d23a22332c8190cca2832569c71b15a5305663d89f998d63054332c821015e02ac67386890c5e39d42dd80a9011a022c0478c4f18b220745028e0d0ae2315c60c866518de27c42d18c1b13f2039450080cd0f76095c0934c15903a28546738847073602bc05586890c5e02b44fe8c15215a190c4fa90af21632f6c40550af9cea16ec05780ab19ce1a2431789fd0ad2168423189a10152027c4b08a09215e10ec225844d13e2177c26689e106be036c43e89e5109a1c9c3cc8a00a15f16ec2b485a108c6317c0728821015602a42c58b4f019a278409385df13e2306c5008bdb04af1ba436f82570e8d42b673a85bb19ce211c1cd80af01561a24045808f0cc617542e889e113e2112c5a750ab8ad642a62258f6ea14f220c42350a58d9e1b5434b8216a14702bc05586850c86079c4fa4933838a24ca850c281126530463838b34969f0d7c60880db169d427e0b88320a1170d2c12b83449ee705541cb4f038b7e20f26c8c3a91b220c9a73dc08d0116023c30886471c19320e2e18c1a990318444194c7d82aa1822636c5d31ce931664fa864d1ee52e2623188a78b7e2ea20f3c5bf03ce27c44538f4d2116316484f48a7914e039405580a919022e2262cc8a701ca02a405580cd02522784639908a9713428464188a701ca31645008c6d0e36279463e869b134225845c48c91112a22c42ba80bd102d324617f8f029713229c0728c591402320c636871b13ca2e2463ec0ab015231f25c4c1e713e231645008c8318da1c545048b891cf61c6c4f286eb114e268404f8c9101da011c45b87a105be214c15e824a992327a407280ab015232444f04e7b98b228046418c6d0e2a282438d89e5114e03940f389f1134202ac054809f12c203bc07a80f313c204a40668e7b21463d345c4909d15b5428e45380e5015202ac07789e102520334850d08b213f18346244e7b86ae39ea84ec3c90f42214a73dc3051e0531b645381e713e231b44fe4cc793422584079832f1cf531b6072844b18d9320e62c8a011906422c4268797211615a46a885a09907229c072860d015602a46414c6d815602a42b48c810b15229e663856918da079c4f88c591402268405680a9013e02340458961011e213431d863321161694706860d114e18842c38a110876111c4198837109e1d641cd829920460ef47cf83c90d82385c4f489ed072230244de4cc798da3164663504d826204bc0628114998f1e5c2b48a011aa21692636cc59140231b438a8a090e36279437581e713e2268404f808d0116258404785690b463f4c2d2897d0c7a422c706860d0c42161c5088447092a20dc419829920462bec70c8ad898db3164453908b18bd15ce1ae8c6c83cf316450089a1015e02a44b08493198e27f4453908b213a1bac393871f13ca282482685a70b46213423188110aea15cc3cf84cb08ea10ec48f86a903ce2242826cc591402331c84e872713ca02ac05480e5209a31f61a6836118f941360728a010e3e282439389e50dd6229c84589fd015e02ac054904d13c204a485089e901ea03cc84f843b1e76132a84fc0cd213e162a850c0a9015604a4066872713ca1bac05790a1099610ec0f79090a09b0394500871f14121c9c4f286eb114e422c4fe8493015e02a403580ef01da)) (q (ReplayFast.packedGroup 6 0x99a79cc04f04c93c0e16a8c6c9dff043c2d94c6d80ce31b2774c0670cc237d400a80131f1e010401f834a97b30c0c5ec49139022244a63bc75b1939000e11c80028b3b21242ce47cb86a231da3e4c7c901361f2a294c5710a51086e424821a9d67204c79c4e9787523f3a02ac23900a92d3e2e68b4e800721240014aef804e2bba73dc6fd164d39d601d8fb49ccb0bf47cb4e41804e3902713c0391c4d136e26d90769c670bf481b4e2d930e38b26f6c7051dd1377e2a38dde9ae71c4c6f649b98de626e269ac7b51fbd2e160538b849a0300ec7c54cfd8f761ba267dc365202533961468f3e99b30b3474b408f8a7a023a663c1db1a6932f60648f8c995b32ac3e08aae9957019c00a8013002e254a5f2cbe518f52626064898898f7019c0098017002a27525d2c067174931b600a8e6498b30784611c43b0d812ef61e18b9495bb0e6c6134a15819e0c8a046cf650119284621a8458941b0fa41a14a0981b60d441904a0185021d4a4fac227020e0d1a4f8cc291c7a205a4f6c21f068527a611b89e5803203824f0c5ff0725268643c896187b2218241ecd730b0d19a60778b0e8ccb007424541e787be3012092c7a5109e0af405640af852a2bf2056c68f0da102ae3af8c2881531a3c3798b26813f1d647fa408f886e1232046c7a10fc5022e2b88633183501a600c815680cf019c03480af01560234045808f0ad215ac4fa883d1c1a1754321868480cf27843348125142a01a40f385e1141a17544fa86651422177c4f88b8b15ba268404f8961177a183430d80ad14121c3462c8c2313d23d7461488b918da27b41e988b30f423d9442787e3057a019c2d2846d093a280469589e506ba092a033c117015602a403380e501ee049c05880e093c319a403481e70bc228340928a150baa27d44f08c7590a231ce0cb85a298db258404f8afb1342385c74f88510c7a2b62611cb8b1342027c4b08c2298b3268404f896106ce27a4611cd23108732cc7ae8afc815b1994508866900d2079c2f085df13e2049450a85d513ea02bc05680ab111636d4317885118360ef45008417108634e25dec125142a01a40f385d513ea19945088bbd0c7618f46118a09111602bc05680ab19f530b63cb8cf89847049450a80690baa27d43348add0cca28444d080ad013e2584419883705320e6c8118c29116632cc74f89e913da0f4c8424bbd8cca2844334806903ce17544fa8125142a2b744d0809f12c22ef4504901d106620dc42688510b460a6481187a1032e2bf25dec125142a1994508888b015a02ac41b8c1d10a1079e3348add024a28540348665142202bc05580a9011a022c0478e751112222c5068a0903ce27d441e8c790d0a428c4f4862f1c1a18442c480cd177a04c2334cadd0cca28440928a1500d202bc05580a9011a022c04785bb1cea22244458a0d1412079c78185c913ea1a1485189f118f218bc70689e90c2215ac3348bbd9342027c4b0834d05f63dfc41b8f5d0bde213484e83a91c6519a605780ab015204c409780cd0b5a19a42c64add8cca284430c88330cca284430c80690ec2141c504888b1cea16ec2ea8c4d13e9281630d883693fb1864223858693c3049450a8069011a022c047863d0c7227d441e8e0d0baa428a092c87b00d2045c4d0809f12c239d462c85bb0bc2177c2b48a0d13e227840928a090e1a2494502843d0b1227f4500846d18361694317819901662fb44f48bbd0f2e1b546a2820f15ba223c2a68efe977b18bc42f49fd8cca2844046808b011e1eec42f862f0c8e383427dc5ef1066135427d412593c231640348e750bbe27c42b485bb195a04946728a00824b01a473a85df13e232ac09249e18cca284405780ab0c1a39ec3444125815a02bc40587591a2a2ef44fe406ba00e113a034c06b00d227842e080af015604946398688824b049450a89e100d217043328a111cf6308a092c06b1cea01a42c880af015a02ac6168a0918da1a24317884d0f2e202c4068759024a179438f87390e5628044f28c9d13f9049603489e10b82177439487370e3a27c44fe89e5024a2802636cc7500d130b64f080690b8215a43328a1118d62e2c03589a1015e02ac04f896118463d74306861b0c322bec3448ad90c5e1e84426406b80d62224506406b93c201ac1ac8c2d13d101ae4108665142201ac30c861b0c1a01a42b489e10b82164405780ab185a27a462d862f0d0a17942498c6d106203bc4be89a1013e222c43d8a09142a31ac63d8291196622dc44e88ad114624c446a8551036a1f9408f870f009932ce3d083c9109d31ee4d0809f12c2019457d893115b215443d08f650fc131b607785a518b61994508809f12c220d444582fb14123d2c58b87631f3d31a644e89410c8100be14b802e985b20843328a1100d6186430d80690ad227842e085911342027c4b0888b10f6282450a81e7171617942498c2d18d21e846358ad911662bec4968763197a20d414887e498d703b431e85a298d31994508884d0c7a31a43b1883505221f72634c9a1013e258461ac06515f624c456c8cbd1eca1f8a616c0ad01521bac37a870f196524ce2998eb280d731a4034c665142202bc055808d0116023c4fa883d00d228342e986850c863834308806b1a0113ee3ac875080d719945088cd918d901a64f0806900d627f216ec75b190101ae2e689f50cca) (ReplayFast.packedGroup 6 0x4c28f0c2212389477e36f86e90e3608c28cec5d50b5d46262d785b30912041486451858e361b82708c1371c2137d643c88608edb01944a5876c90b3216432f8df510b6215c7748031845e0d2c01885ad1bcd37d642c865f0cc237d4086801307de451a6fac8590cbe19846fa886107de31ea6fac8590cc21f1c3dd8df5233a256242cd18510b22fb28c2c019235e46141f783f1233d46168d788690dba44aa42cc85910d2462469391cb0b7121661f783f110b246748cf8c7b012a46141a086e8a3bb041c8edc36706912be63dc8af883cf088c0f351d980a609728ebc223069147563289026a3a70bac12e51d184460d2a8c2c017090646128e7c7270dc147360818348a397121c0215189821e46228e0c01712b100c6018834b225646248e0803ea39317342e48a1c80630fc401851c79e061b928e2c71b0dc9470e08783dd069546ae24483dd07b646aa8e0c4870dd146fe1b28b74a37b0f4c1c951bb844e0d9439091b6a3732d8c42351b79f1a30928dac2c9101546ce0098017130146c62a381af05ae00528d7c10d0b7146b624491ab802a467a8d4c7bf0f7a43228d3c7b30f6a43228d2c8db1155468e3d8887910c946863dd8958a33f121c24480130085467611680150f8a36da4d6c017002600544d6519b845e3a342dc5199883a135a8cbc89f00993a063068e80a32b159c342519386c24646023811c99a70d84669518f8dc208bc5f2518d85460be28c5c537091546263e287c72191461e6e2812ea30b37d42dc512d8c9244b28c1c371038604aa8c0c2c705f145fe1b98413082a0bc40bf80789d0b4094742517d86ce2eda8bdcd0d10c21edc86448018c2217d23fcc8010ff20aba8bcc6050c0205342728078a2ef0ecc6c951758e1e1f6a1c1c38707060c2418583a507462bc270dc6e11c361b92776c3a105fa3bb465a51738f3e18dc42651718c2e2bf28b7c27d002945b637486e10e32122a8b5c7c710c145a6116821f0e891ffe3ff8686a2cf0ebc1d68078a2cb1c645f25163876a0ecc03c516187a60d0a8afc46d0c6629d28aec84f1722253a8adc275072145663d687af0025417682e8a3b0dfa2a8a82ec6ef0e1228f2033c06720b92c0e0338b029fef019c7fb502d80ce40b2006c06700191c4603387109d8b019c7624ec780ce3b1a746c0671d19378e0338de29be3019c6f84de180ce378200ac0670029004e0338012802f019c00b4df580ce37d23c1c0670f0534760338d1c8f0b019c3c24d9580ce36525ffc06717fd1e4e0338792973b019c5ce4c0180ce30025b1c06716c52c360338b0c80a3019c028405380ce014a597c067165d01e6033807895d7019c5754b0980ce2c228abd157155620645545157903a206c563515580ce0e441c98279029a01e28a9c6ef03e22ccc14c831ea2a31c7c3d9847f0dc5453e0338c6d0026005c00a80430dc5453634786ef0d4933362e18ccca2970aa4100514986d6388a76dc067002e3b6a8a3c8611e060d2a8a2d13510260ce28a1c6870d1614542b3497980ce2bac3a9460780ce0ed41d9838b00f22c3427286068fd31fa44bc4edd80ce005c76e4f8d80ce0d1c3728f8d0dc145062a0860b16ae180489fc179224d36660d78d98a27b006c00c845f00ee080289dc7550ea20b44141513980ce00540098017128544de1678282a26b083c37f86d2801f0dcc443800e89e7026c13f84f2a26714f421b84eea263188c302512f803a13a4142512d80ce139403c8623028e181209ac7250dc1034e57d889101a604d40614b458e4e2d12895c10d069544a60fb8de8a24f06948674ff1891215747f851258e2a1b82644c5c90e0e3222891c14d072d448632590769e731ce479c511f835e069c302511d9116417a88dc195070d44660e1868a9b9317d42f781951b91445e3db885ea22b1ce4407511385ea106a888c56921fd443e0d78688a21b019c41f8f011a39442e0338807100a0bd42b18d1d16c6211a884c10b0121441e0d580caa20b1d642a58804a2070f5c2038b1ea2030f145d550ff8606205a87ec0fd012143ee41288230d0543e62b38682a1ef06b40d78344a1eb019c33981c11b2a202a879c223180943c61108262a1df0ef420c50ed845e1b82875c1af0dc21b7c874c5431749439e1548390a1cb18f442881970b51438e2de8c1a97d30dd45f450e180ce1cd42b285dd13221a0c1ba837300a23edc268843317f5437e23690dd8de22eea86dc50f09e143665358a65146631dc53350d794ca07bc51950d58c1618040bc8156a1a721d486650d194d61d6c53250cf8192055a866c06710c63e3442f50cb8de21bb453e50c980ce004c7624c558d1e3152863c10101c204c2258c4b1096e147a862c27b0721430e08285b2a183088c1a150bf80ce09fc3c250bd8ad23c2a85dc205015942ce1f790b2a1731f0c7d250b78cbe42d63e0885ea1671f0c43050af90c6217c16b87c1215b0f8c7e750a386ea1052850c2d70f9941de23e85aea017206455a88731fbe402c42f82d707c63f3c809c7c11579402e40c8f97152215a440d8aab0d1e19440d78fcf07de0fac803cd07102d3f7e40c887310c2218c32886531f9e1f0c55e4fcf80ce005400b801313493f2e26784d10a26117a7cbc8731f2e2e6a7dac7590ea2370a7cbc0670ba619342d9885f0b5e3e360d58b2e9f1721cc42f4f3f809e))))) (q (q (q (ReplayFast.packedGroup 6 0x4af65288f9d14ad4ade39c845ca56706f47b852ab94e22b2c8f3c3a1070947461e18b10a2b345bc3a940a997f602a222dc2770ea902a622d80a925661ce403a80770a1a4aac42dc6091baa006489d40a988b605d4566871f0152302c78c44bf828e054425f80788153216c3cb87af22b21eb478191e7002a3b74655894d069602a47c740c78c02031c3044acd9ea62b343a150b187423e2242dcc0b0ea112fe7358090818f06a4063445b90b64adc22d84bf17f619243228abf1996117c30480750c5e0e3c44582ef2161116e42d92b717f605d422d807523a24af2962ca1f0b862872961c7b505de48e28e8c6451996192496187430c12449c8e8838ea5871824893838f258308bc1a552bf80263b14636834aa57b18bc90ad215157d4ae695c8850a42b4ae490a52bb94de0f0c52d52b994aa0f0c53452b797f6482a955cf5308b61464300485b88ba12fc0ba88790fde216c3dc928385de202a42dc65b0cba4a121c7c01302ad0e2e5fd868282eb1acc42d92ab071e0e2c0ba85190c1a118439a881924f548a6322854887171acc1c54ddf859e0b24157438b90b64aac1c5838f886a1d5491e8ad7071e182c0d78dde871705d428c8461098248b41c592ab086610d442d860d08764a0c91492b70f924a4c1ea80170caa152295bd2ad252548a69149293951649f455d5229a52616ba90bc60d24f52bd61a98a508ff309e43aa438b82ea1464230871f10b64aac21a8433245a10ec37592170c16188c0a9838f071601e457a92290ff14ad6549927718991fe63fc82af236a1fcc2a48016a42f216c9558435086648b495a81af242e48f456b87ad002d4ad61f583ed002e196c3db854899772ab45628cbb15954ace396873908b54a0e0d79282a5632aec6fb8aaf147e483c52a523b94ba0bec91d52af9522296c3e58a2ca41b489c90652ad8cae16ba955c17525531acc5fd52a7a47a09e4952c7530eaa13ac3e852a383564322950c3790835216e359885aa53f499c93e929da4c62a4a94dccb514d94a661ab8b10a43b006c276921ca52f291c7688a2ea52b188c03c5293835e19545d2801705ae1ba2948c56915214a3e17e9032a50f0264943528d996a29a2945ca6101de286a200c2d710bd0ffe1ff84010d154a060ef8092a4ef17342df8a1ea23321ec88c4ddf8a8e005a42dc85b02ea4a042fc9277035e2fec00e8ddf002d4a265378a5b156a3c3c52251b585ae46d2943c09b07e54a1600b924f802a493a941c099034e332c305485b82ea188442d5213989a2a2a42dc17517f648b460583bd10b6484c940c17517f6302c00d921da43a182a93fca91158e49f62b485bf0b0d216e00d921d0c1a182c0d7885b10ba196c00b82c9101649ee913927990662af290ec179034e055a0bac6b302e92c0690e8ac482eb2c040ba8c0b0eaa0e3c30452758e6a1c8c3e84b018d662c0291bc01324e92c060ba8b01246d494e53882fd0641491e5548ac9158e491c5595237981648dc93b92531bbe1802929cc0b24a549de16b875082eb1acc0ba527596e6260292ecb1b24ba1802939c0130a7e31f2938cc7d12b149be5578799157149b62df89aca4d71f3c63d504988024122508c50d142149a68938602a4cf29b42ce8ac8a4cb29bc2ce8acaa4c716745305261950616f45494ecf9d9e259a92fc59d14d1497666584350129496e1a98a5c977711b45dd525986a6295292bc0170026376292ac0c90225494653d8a3f154a0044513437d8e4a0df2573c013003d05d6580817515ce302c92a4ae7981648dc5739250a4ab485c30052538c12276600b801313b2117a928c017249f004c4ac524d9102202a0bacc0b0c020f8490b40c7818e05d2925c0c9197a05d409852499b8620d2923cf9d158149162e48a7aa4871174230801b13b148b625f851308c116ae2d5848aa42718bc90a4b01a42600749168b010d6e46c4921801502a606bc3018ccb09ca0a0422c87530e321cac3e8524385a6490613d81dea3630fac1f68014960348b4909801d0876302c22e84af0c0206bc8d880151bce2c02913cdc315792c060d7801504f62e948188b01244d48b6359922ca47f29b48198a1aa47b0b5c1678752a477291c564835d148e2adc5888a5ca45b007422f8c0b00ea48b291cc88b1015489e3759226a45b48b491bc1af034e180a916c019245905d60ba815698832a4c55b8c41150548d617e8ba682f716fc545412d825a04bc0bd80e0a46715a454652318ad22a2a917c56914c148b60ab8608a457340c64d522983c2489e68186a91549489639a872908b9488e6818aa51937326c51f52219572239455f521f95562ad45958a44a43b291c90dcaad18ee2ada90ccab108da29f2681cd031549484e3599212a42f18bc1de921590a22afa909cc0b0db1484617d8334a41f0bec588520d8d4a2a92905cc0b0c014826359845ea40f0ed403c52058a261162901c34d06a60d1c7c74f9b829a06041cb4e539f36205c1e48e5280df01bc4a6520180f213946f051ff835606941cc4115834a032408a51fd956a184454b51fb80ea01dc1dd51f9911644628fbc6ef015947d61df83c115b147ce0cc811ea3e3193c32591b3802a46ca7c8c88b1f2147be28985190d1947b617591eb87b610628f4c2f70e4209928f3c7ad0f5e43228f2cc4d0b0e15ac5424be78aca2f9a8f1c04f0bbe) (q (ReplayFast.packedGroup 6 0x494235bc6b708aa43168b390c500f14b4e1778416a4bb114438e8729095e10d44a987372681490e9218608a44b16f42e08a1c997729dc2e58a2288a312bc21a84510c0109561b2825518091ffe3ff868488a3191c25784350c1211444a98f1902ea489400d8dd502e6350c65d925f157d32ee3178645002e0bac65d522582ea12bc22884351e32182400d8d431baa05cc4458645082e0bbc00b4cbb88220d9490a4451895e10d465d86b312a610cc00e817524ba01dc22892250e7a0ec41c8828524e30b3416886e8a4bb12bc21a8609029a32ec78c817500f20ecc1c882710c8a005a924c0e518bd489665d83b1197622044235209858e0aba8adc3ad218b09c497f4f539576395e53d8aaf151649146304d4b83de290a65dc6b3103d31f614d839093c314e42a3880a92a73c644b292dd002d215e175934a895f12bc65d8600895f02a44f088571cae3c64257817524e2254c32d801510e21acc98c8823266e0aa422e873b040521c64388d0c92a712bc42b93190c5e254c9104b0b94aa2a2c7ea8a2693c3215c25780a902ea278492e915b2689278672b8c7d1e32278432d8959218a00524f0ce571e3218bc91292711aa60e4413d80150a86151c374922090af215c0548cbb0719254e91284ae90af12bc05481751032215c9a6860090af05d42578d8d10ae05d40548d3d095e1acc4f08c7d26324c7a42bc175015234f4257872901521cd47a98c7d129a1cdc4a2871d12a610ec59544afa49212bc054817524121acc6a5885708760e34286916326a24adc58592d290af12bc3598d4b02ea02a4924920926a210ec4b2934f18fa4c8c3a88857108e4b4a9a7c175015227849044d4b9a9605d40549249269e48229a8d0310bfe4caa9a7c38d0a1a0e342ff839904f20ebc03c4d4ba49202a40ba8d3d2412492405481751a961eac4f087509a9718bc6a5934d8a1a455295bc38d0bfe4cac317839904f209fc03c8181269a4adc939534d92a6007c5e88980a69327849914d4b98fa352c3a8438d8c120e343aa52b7835a032a585c65d02aa2c2c9395249a4921acc95b9348a697087416c53498d6612bc9a0c6eb244710ec91152498d6602a49a081752692395c78c92490722354c4ae86452481492605481750d664d049a48e571e320ec455e924907360e4413d864500294d269a19344a68f1ee443c9282a68b1804302850d029a01e29a1c275075a0e429a0c0a924ba49c672b9270a67b00fc020834d06a60d244d444af815205d499e8da919de1acc56684af0502005469dc15307312b3638f8721159912be99e84af0d6602a4904862f1a76007c4c08b4b10994826300850d2411352e5ed89809a77302c63e44af9b5205d46a587bb095e34ec245533f95762a9451f8a5503de309a99ec6b30152117c22e8c0b00ee1c9c63e8f190c02080c4ac8645267749041158014a67309d40ef533790c6218432d8de90f994cd60f78a44a6670bec52a533181260254048926aa65f222c6da532d84ea01e2995c28107314836681920ca65300541149240a5a7268c049809501224b4a920d24100294c9e53c85c315114c96818809526471d4496e87d099771acc60540a98152206465d532194d20c0c52a4113a606044a98fc093012a0244037531d9f3a299298dc22f06854c5e63b8a46997702a4359845d0e461cec39a845f00ea302c5fd931702ea10ec375931d1976436698d859d21b14c761b48345224e182298dca6f156a2b0c7218a5a994f4b744b28ca6a4d349a42d953198e2e1c8c22e531782ea02a46c6c8731b1902a635980a8a62b040c86453138c861802962c80308313c7e9628f1f0b8e29ca988cc6d21920d22987ce910b154c360e091270c094c2e5728a54a6130d7c51353078b3a29aa982c0c9007d4c0e0d681a50c053d1e7a3884ca6032adc54192e715252596275896484e709cc97fc2e9055d4746181835723a14bf68b79280a5f71d1436c92f319f62dec8b492f9a2de077a5bdc03f00822dea41dc4eb10754bde11480bea5eb0a941dd4ec39a0e29c45628acb14ba4aac76180b50641476604c92cd0cb2181267dc3650026088c67d82eb01fe4762979c6d90c924b3430246d989d61b62940c7531e064a043e84ccb8c0a182432d8ccaa5e30dfc0c98142a5df2a2462d8a24a5db29f45148a572432347a975c6951d954ba63f182930fb549de93b8a8f0b8228aa76fc3851dbe0e02973c46d0da94b9612d81269d873d7c41a8837070a0dfc28483c111363b0a6cec1771b39095612a8410a5c7292c60d8a52993f060464f52e18b1605bc2c3520b98b6289a4eccc7b1bce2752054cbfb0152026478c8ccb09ca482242dc0f31ce902a642d80a8818b031401f485b97f6302c42d860081532fec0548175241618bc32386450c86332c30489d90e7e4afc90a49d98c5e117c4ec8075224e4b0490a52dfa4de213296ec75105a21d5296dc35306be286296cca6515ca29427a3cf470f32295c6e98a6a9e8f299c6e98a5280df004c0374cbb955a3d1c65d406f9f9e32ac00a806f2365216e5fd845f181601d403b885aa5af295c96ac35306414b4e0098fcf195600544a6801f0eb64532968ca91170228b2967c1f503bd4b3604b87d1097d4b2e0a88090a5931d6c80a4d4b9a9636a4618865d10ae33f43a982cd18f54afe95f92c784460d0c1a5836b24a9) (ReplayFast.packedGroup 6 0x48f475a4f5382aa490c58d860b254e48f427284eb00f23d4c009522d8152431404a80930fa249ea862c4ed08721d442a29322a0db4884862906ca44340c414081df09d61d4c16a87d0a18b0554921860b247a13ac1eb8012a0db4314275906d0129431699184ed012248b4940440f881e2afa762c4790871103e13a926f244233e420749598c0a18040a684e100f1103e55d86b51d8a103c13a926f0f921bac91b814d02a601e44ac90c50722077c1cd8205043a005426e86010c1a14542a48463106e1b5455a50c5829a01e40a9827b002a137474e4959829a01e492190c507220e6c55e895909c24952862c14d00f20a1486280929d8b103c399827501524d0c1d68ec4a4ab3f643004ec5853e054c0aa86eb072209c414d927f21163b1401f84e7087205d48429254a4ff054c0aa926f109a49bc427819b15723e1c4e5898b155e49144ac8a55083a005c6598d450a42139c45b8601112a1834739524382aa2c6c14f9208881f09d420792218c5e4b7a207c2752442103c91dc153246f0a7c91b5221a4de33e2207c6b5081d2b8690484c4881f09d42078aba928b0eb46a99338881f1d1493780a90dd633e45709237029a01e44a281c5244200549209329109a0ac41028d53157a37dc1cd8837109e18340cd855f081e16ec2ef85d11d9e2a2c31d8aaf0daa1b4401d8a03147e29544098fbb116d103e341840f0d0948862aa84dd2412147a4a2d26f19f248dc9108944a46f00341c9522182aa05340498079218b138474ed2090c0125164a2828517892b863a280a900ee01cc8628ae0898b1a24262868695c349bc67c829f02aa4d0c4a2d1c115c2025213ac72d04ea402489889452366192480491312366054c74e83bd07ce48ea4a2c94504ea18bc9108279246e36644268797075e480291bd009226248841408279002e2de43cb92370ea248041de85ff075e0e4a910ce550ea5251613a872d128a48827a9c1ab1ea5488680491311db6488480491311db6054c30584e5225a09e4921522182a626f43aa922109ca45e44de922100f206141cb522185520e5a76dc0131db53d4e0c180ca985b15a4666494584ea44c4804872b0e5a1bac7a989452442054c302920904f20a7c6168752a443005400b8013135a170c4ab4945928a06240a986050c16183427284ed2442265c5078ab5148a2a04548927f08da31242b488a71ce610f4066900d01ca389c06586d5134a44b43cb8e6aa443183441b839b07ae45524a2ccab18da005400b90c9002626b44a2895708da48843cb927b8ea648b613c9223a41245e2910c84f0daa0ef41079213869626a2904c61f2529476e2ea91f89ea71cac7a95131a47a3732873d0e703f93d4e8048f53077a48f442789050f2e06ac3a8903f811e16e27a9cdcd120a054c74ed03f22620a7c9004dcd8f5e42fa482c01721922412678c3d323b512be1ea92d284eb12bc13a862f0e563d4a257c64304e90b9645988f105c9075e0f282ff0412075a228c4e7002d09d6228872b0e5a12bc99785630c0a053413a807899db0d3c5b4c2fb19192b362ea81c30ffd1ace7808078895f11443959313011e1cb42dc85af01ca16ec2ea8abb14f628fc51380db2325114630f862300f21cb4228827584ea0ef41e992b084eb0bd44459167256a105c84281bd053e0e4492a8275053a37541a544518c3e188c03c872b0e5a11442d7808f02ea1ad492144518c3e188c03c82f51116459c9a7867b0baa0f4c95041758c16055413a82710086120c21a40a988a21464260922102ea12bc81d80a8886b005c0a9860a8153130425784510a3218343598e9d26a202a400d84350c1605e4893815716d233b4566843b08c21c9c94f4ced8a323a7421a860b02f2449c00d815716d24822261c5af0baa33c2260c4510c4233b422885190d661184261845f003613049168c0b095e182c3118157033a22243454ced88a2146435984c32446302c306862300f21fe493d44c38d66114428c845f00361184260922d181612bc3058623098637340ab819d19d937360ba84510a321acc74e84c3255a4d4a261c4510a321acc22f84af0c46302c305801b08c2130c260922d1d3a183421d9351224e055c2d78099033a1a2c9098dcd2645484e445873f24262fac93b535188a21464359935126a7302c31180790ff248229a8c4510a321acc257846109823a742d74dd59baa08ca9a7c6230cf619e47c18078a55b2e6c33c92aca69b49bc55f534b8cfa105a95ac88b05ea459c954c4170826070c1bc525d808600fc2db524385ea459c15752218e2e1c8c2304ccba2ce0e52257c4af02ea363466544af8d6612bc66584510bf218bc28c8bfb268a118496e9220a4471ca439a8460a41b196c32e916b002d4826306843b252537561669208895f12bc22885190dd61acc230871f0e72488a665c4af08a2183421d8643252512be25784510bf24b749a246b7a56a2b22257d2a908a312bc21a84511032180492e84af086a254c228801b08761bac35b92430d6648346658dd500ea1182921c6b724ba18bc257843512a611449a286b3248648863919220a487025c92153458c8a192400b520d8e4648329a0c7231b891ade25784351e32191400b895302ea11446c68609029a497431786b70e4a488235bc6b7244e10ec3758aa5266f396451f531987220b1420952ff869a))) (q (q (ReplayFast.packedGroup 6 0x2b2c53884c1202a32d43ac860d218a259465384e523b21ad441d91b3247a422a59cc0bf03f2065455b8a47159629c45628ac913b6266c50982fd06ba0e8419080dd01aa20d465a87610afe38ec7654109832a02fc5628acb03f229c455b8109047229741818ac913b6496c1d08321184e3d7c65a80d50afe223440b410983f202fc0ca8ac90bce04222d8c61b0c3230a212ac6430ba216c2084cac514e22b2c52e8a4706ae3d7c55b830316220efc4cd8a13196a0e8480a8b391af61d840f28b551d8502fe05f8c950e662acc2608195158e07e45368ac10f3239ec12a8365109e21341de862f202a1d6486286b50686422c8b48ceb16f613ac0848cfa9cf702fc559819515821e640fc8a6d15ca296264ac0bf032a07e42ce8a6c916b03fc01f439f8d2a1b3a05fc1f9032a09541cf873324ca167437584930e6622d498384c112e627ac5338799109a18bc7ae884f077a1abc35a8efd192a498c2df80bf06860d2c0728d2f19d613942758e7b0c1a186c97990c9056218647cf4e7b98ce0d9c50d4ceba646329c30580990c46433a05fc0bf235e08a49524c95907612e62dc84b90b6522d69838d071bee16744d989eb14ce28cc52487991cf6083c6598f7f109a1a5419c86d50b3e14bc64a439f84aa06540fc84c10e8a33ac78486af0d6a4314194874504721bac45a83bd211620ec1cf8fbb0f2e1d4465a84e50c1a4bea7ddc23906520e7c45a83bd109a18bc65a860d0c02259430284e5259a4afa41dc10d021e00fc97e84eb107643521cfc9d7141e2ad45408ac315221e6474a839e916b0bf445a4f0989821bac52f8a6714d61e6435786b5218a1724427884d077a18bc84580e51b122984086810f1286435427592fc9dfb27e4862860d194933ae0ca8745047209540fc86eb19d6341c45a92bb07860f144d7896f13ce295c5298a4b1ebe1e641d09015196a1724819861b109a142470b88ab1f3e2e8c4518efc916b213c45a83a1202a1d6410d4ceb83f2341c0ca874504721bac4b989b313d629bc52f8a6714d629243cc8353109a3d746a2884f19663dfc2e48ceb0c3618644578afb11ee2e14710c2e30fc533ae7ae87991ce620dc41983a90ec211044558f9f174622543678425094533462e1846d19a2362212ac1f9032a497c6758a6924de2134317884f077a422c55e8cb50c1a181489380c9034a350c0b9825499d729a4937930a96bf0d4c525419583f206545658a710e562a0c3968a4715922adc4ed899b14261bac17e83a106ba2d7c2e483211cd24a5c06a908f1d22205c4fe92ea988347e45174b5f948e0d7453883a105fa2a0c55b89db1336284c6e28a5d041e17247248b39064239a494b8b0f03ca033407281c3025217545498e9118823eec4fe88aa832b07e493f876f0e5a06545af8ac6894f227449884a696bf29b417e83a11486015410d455382de3c2210dc37f109e09a4675419583f249fc3b790090e561cb43ea86eb0329063e0cc818e832b179c10d855316be06544ff89c7156a28f41d08cb500aa0d744278851172241420cac3290bce06544d589e3148a28d451b83a1196a0bf474a839f0f2e1d4c1348f25070a212c77981651a4a23240c8439f88da213c5b286d5078a0f1c34b9086832b4a543cb87a30f4a1d4c134805510a20bf41ae8e211e4a2d341bf838713ae283c5408a91073e065423685c31d0a2bf28d7c1dd017d3c961d082fd06fd37462e18c6096bf179c5af87970ea609a47928ab507423742792cb5f1bee1e8c8d789ab13c6291451883a107863c946e951af9bee341c02a837f07424a222a9c9b313d6297c5338a3314c211b42e18e95235e0ca48f987970f4a1d44276922f114e439444e88ad126223142a9832901ee286c0588d1722b2250a8f9ce950b8611b46c4884f109a1b540cc820d179946be74a846d06ba27ac4d989731a0e29245888f7f226a0f2445b86b18d2e3eea10dc5e70b221ac44eb8a0f156a29bc5228a8104360d74944908f145a173c023884f10a22e443d288bd1fd647ca358c6b1235e299c1d082fd211e4a068198a24a35f1ac49408643211e4a8494a87970ea213b404791af0b72043c8ac803ea543285c94fc3a1251d4a5602a884ea5034a043cb87530ea213b40478643235e16e44a1810f22dd4a06519835d14be2134427819b13d626cc2c885e7211e286c2e780471e8a22f45d1846b09513d161068f448d634a043588a66a503190c5af87970ea2023c2d785b90baa32f470f860496bf213c572805514611ac66838df714662924107833901ca1ac43cb8751011e190c2dc46b181ca21345af86d4831f063c08f4553808e129e25384a909fe154a260c6b1098149fe0fc872d157e2af455d85e714d232d451f83a100aa0d744278851172235ec50189cb057549ee1d08a6883f31abc0fc5273a2ce46f292ac74d072d41b6937884e82270d2c1a1836702253d4e1d682a107213ad69398b1a8bf3196c88b440f950211b454842758f6e202a0fcc81d015209d420781f90bf243144c08f53107641b491e81af236507e6818828124421394275875303f201e43e8814d247a4caa2fcc40f04ea3ad441d93230bf213b4836923d035e32ac9398015003e48b63cc8b78a0db20ec99184ed0bf2139495b93489d6b02a413a840f20da43147a99325245a1394275828103f21d4c8bc80790fa2) (ReplayFast.packedGroup 6 0x289c1af907511be2d3c22288e5133a41b2214c0bd0aaa02fc6818e450e7a124c375860d155e2ae45ac8e7b19b6289c1af80db191e00ac74d88e5123e10a22aac0a9017e02f439e90310aaa307c8188c9b96c6429a2aac4e50aaa326a87ac0a9110637442e8884722c61f5a818c621183d3e161af8a1a9ee709e47b94ec5859a077411b4e6b9c1229b2722c0bf017a1cfc39e8e21183d15562aa93229c430dc402786211106070c2ef8beb098a3e143228649209a47b486442bb857621426d0c14d1b42448a15dcb91057537462af8c9a994f15443ed4c4191ee388261dc54b0fc52b363218da693730f6c9634995843a474a4c0c065126f24dc30e46b78502077a2ccc61f0abe1a0a1a4ca8d1f3a2a42184c36507a60d2205ec0bd0b321ce454183090c5e2b2455b86431ba22a4a2ccc0bd017e1d0c18486450c9215948d98599148e2ab464e8ab68b330bbc3ac8abf0f5e48e2184c0bd0612329c55f43099cd602f44c08a71159602fc5568ab715921bac2f383090e722a0c2e4844b0b322b345498e45265d166653882fd074240cc517430991162ab455b868f1592276c4cd8a130dd61d0c52384c50aca070c3418c41145e17445498e91102e16644dc8309132a1adc814844501b230ec61449958d1e205c184830b0b32186c6148c0d21ea26544474e6b817a26045388e1f159530ee71e8c3b111d260605e8e6b157e2c6c76289f922ce26043b990309cd7183405e8acb18e202f47358abe988316ec2e68c40a1eb11142be881706160c244474ec5963627e44c082811a7a0e5c0d3814d1b2a441a735c6232412365473582790f5a1ebc8d98153072d39ae13c8ec51cd63dcc4c04e67835e399a810d123029a3b2e16783929ce30bbc3d790f4871b1dc48049207108e182478c838d25ba0ee41c74e578f120edc4234e458a963d426a1d16707aa105a359ce45102d02f67658abb1d9602f435987390c5e190c72b46b39d9602fc5528ecb155e49fc76586b30dd602fc05e8739183e18845348d03089630843ac8e711ba6395c4288a55077a220417b83650832355c3028847033a350a738c75914d2262c4e58a0310fe0bf4738902110960f1468086cea4ff3b2c05e873914f51ace60f862110fe1acc5ce8bd2a19f2284867520789ca1dc48dc5021902e40843544ecb9d96307a8f9c36523b327b46ab8b7a9d971dc4310887f1d9646e226cc0a7014227cc23684a88863112c3478b350b323e8c50281e9185222ac6068e3d09b2205c180889508ce10c2765c5631d9546be3ac90149873163c2c380dd187145a63cb8b64a20f402400a87af22b109de0fa8277055d433e02484aaa1170dc40e1841aa10f32d44a15081a4ba04042d9503189ca40c2834d243220e004a762c4ed201244c421a4d89829a182a359c14d0c0902f605e80bf0d661d645548a43193a2aca359c0bd157602fc3a186b3183f02fc40f47f3a06234f427291668fcf13b4762476ba2ce455205ec76b017e1d0c6c480bd147a2a8c3f387710c4221fc65388470c9219141cd8f89195644c453347e7956a222c3f98c1f0eb21fec3f38851106a43d460e4c1f911615943f986490c8a21346558797250507e678d81ef03f21aa205ec0bf0ed61d0c60f80bc9ffb004c76e4f09a2aa45dc9034c1f8ee21ace310887f0aca211c7658b62817b362405f876b0e86307c44585651d96270c4fd8983109a2f1c42887970f4a1acc78486230382190c7b88a870b7615a405e86c90b41307e6c480bf0ed61d0c60f868f0aca3b2c4f189ab12d621343cb87a30f4a3c244288643017a28da67dd1671ac1307e1ae80bf0e86362424986eb19f6190c7fe8c1e8d6736543594c1fa0a21a3c73d8b59178e214405e8c1f15213ff605080a513e6092c2df856920d22132586d177161939f673e884f056a0af412247f38aca3b2c4458f090f2e1fcc3d687af109e32ac1de81bd082e3ff43444ecb8ee602a47655051841a1e940564fbb8a121a92784c56511163c243ba8f009e1301e40e08ae09dfb0e4413c80789d971dcc2728ec38c3e147a6a0c7651a82453273dc03b00721b4a60fc68f0b3226e45ac81ef140a1aa457d8c291156111448f8c1f1c7a420444a4e3b86ba3ab26c4c62f19f702fc3b58ca7103d33ae5869178994f1dc4310887f108e18042728b629937139428f4a058752281205ecc5f0b7e2ecc2b48197017a168419780891cea243c18483cc992b186c8118836983f002410484730da5166622687650d4910a62978599085211ca5f3c88b1673070c5f3476b817e340c3ea86eb167220bc50189cb13162a9451f8ff503de1d643548507088a22043b582871c922c345348bd38762211a3b5c35d0ed6251c4a488af01ba324460f832296ab15942e8868296732af405f87430dd6340c50189cb13162a945578a3f06ba3fd40f787590ece1d9464d896d088a2ce45458bb305fe0c046c88af09673179c2c88b550f2e2ce25aac88b0aca17443218f0124121a0a59cc84d0d9e213c297819b117920ee1e9839083f31614193419581ca047a084c5c914bd02fe40e80bf16721ccc0848acb03f229c40ca8ac5156e276c4cd8a130dd62afc17e883b1ebe405465a87590ec20d945aa87970f3a1e6c3a9826925563c940c9816515f92d565418ab715262b242e1930117a6362241dc1f9032a02fc55f8b390212)) (q (ReplayFast.packedGroup 6 0x1cd47dd8e911c110d561aa80b10e522aac347873514de3eec2aa8a9086ab02c439a8fbb0e521cdc1aa8a6514760bf41d08ed114463ac687a912288631a3c704435581621cd47dd86eb0bce0d544b989eb14c226cc52f8e9508610d5605887351f761cdc7588d0722464a2451b8a4d06aa287a891c8850e6a1cdc6e2837503861784097868b209a06ac9624eb18e6e43d435a8a371d62287a888c35b108943d61b487350e6e37140e185e1025e04c43ff80ff0c46038281dc1d900813c3e2b48a3686ab0f0c1aa8f0ea027006c0884e139c2616927ddc5d31dbb2e7c2d7808f15d13aee05887290e6e1cd43758aa514f6112c9154e6b85460aa420b4ce390be338c43142778ac6187c6da40b1816209dc55d4ce38fce4282574c601227e182a4d1c0ef06aa0ce22fcc1fb055d09de13b881d016202f44d18ae90bf21f0c7e08eda934702c4306929b158d17e60588277017a404c2fc91111db517e687a80bc84ef02c455d8e6b016202f43e087c31db60f8c13b886f10c509de05e80b11cd61f043e18edb155217e439f8ac1158e1d6c67189f90c0a18040a8814709ca1d244d1807905e234e413b4ce381622aa42fc8ce29cd702c455d80bd204e39aa740c0f3066d39ae05885f9017a21a47358ae90c0a069c1f08eda9cd72aa4671cac1158e1d6c89144c587c20f8c76d40b1816220742624ba78a8213c2570d0270c4221b467144c58bf21cf426280b1017a2b844379207174d338e30085412142218a5d3ccc11cd52b86058902701791316058881d016217e405e873d10da188426290270f821f0c1c786048e8b14147dd46b58d1e1552058c0b1157a02c405e8a6910f6218c1de82fd251a3a045d346798a8a150421c80948983026404b87cc821721ec5f640b195c213042fc80bd01621d1433c86b525061f0c0858ce31f823f3a671c7c31f82005c89c8cab002600544d690311dba249c019801f12220d7480a802d06422ecc3b080d501ba4baa3a7cec70e92188c8a046798f8213ac22dcce31d3902c657084c1017a1bac11c87330d5e36c494187970f8640ec4cb89d7141e2ad45378a811f9e17248e98679050e123c54889c508da2d9422d8e850daa1a5c34a874f040a4b3c04880b1111e223475d8c28a0774a0c05e8ae10d5e17e43998db10f86480c7e0c3e3207519e632b8b9b1f82023c3058601034a19e45cf4fc18b724ab47e05203802e3c0c8649139195640c44828013002a480c17e8321135a249c019801f12222ecc06a80dd202a1a5c34a87630ec22bc26d8c7c11b61474e904912d0c0145060a386028fcf15148a0410b8fce12e486481a50216043c01f860b046a1d3c0ef501389d61abc3a84ce389d62702570c5f9017a1cf48e98ae1156a2aac347885f240e404c67190a695c302f42fc873d23a61cfc9419279240e2fb49508e6b0f864a540de8ae1098a0bc43068c71082d4a8616b83e3252b44e46558017002a26b40098f8f129a0c0c944c569177d481e903886299c7218c16b8ce2a507474c42f80bca4ff13ac4e652798f8215049139253a2461802903c2d70cae12e459791412191474e43d80bca32f06840d5812e9f93004c00a8fc9129943fe91990ff14ad448e3068832a2230f8c43450f587c221a222dc60b08b605444d250ad87c242b2862c2f10821429e5378a912222296a83ac60d24f11fbe6338a908bf302f432380bd0bf21fba7c0c6050d120e3e0ce8173071d17e605e8f81182a0f8c1f085f8a07f143c30545f98bf24a12818c3a122713e0643c80bc9e1336548044e6b9a062a2c534911114a927461ab820f06062742722c5bf152113664ff84d913dd388600a8017129931866308a7686631b4c198881698c32a8c6308a869ba3299c5308a5f245e306a6d0c3ef10c1338e1f88fce8caf195c0d581a70c1612e481f4c3983821a2260fc371083130563d5885e92a713b44a94b598cae217a4cec101007d2596447919691f30e6c1d892528a470bf453844298eba30a401583231c7a1a8c2c540bf8eba30e205ec0bf00be2ab405e8ac51592276c4cd8a13183e1cf439f8e21145e2afc41786eb0bce10a43ac8aeb02be148a02fc05f017e02f439f873d11f2307a49bc39d206523e65528aa3154e1e64375888308521d64575862700ce1f740e092d905b6338a214c8830c4202a46e891b880bf017c2148aba91cb1a3c472462795d6189c4ce48e596662bbc35248a5951e15562b48e088853017c55980bd183e02fc39e842915d615545478aeb0c421a3c2b483b91b4239aa2aac6430ba2300a214cc1f0c42017c55980bd0d1e02fc39e80a91ba243d45478569218a25949798edb247a3c24735405f80be2abc375805f1c8a02f45588c1f08522bac0af8a25130e271c4ff8759105e179c291c35f01b61734291881110263052291caed0d4a07c4472405f8dd602fc05e873f0e7a124c2148759126e017c55c4061914a246a02fd26f0472155402f80610fba1f6c66d8d2d0566148c2a8893111f20b8a4cecb091b4124de05e80bf0e7a307c72284290eb22bac0af84930dd624dc2aac79916b22ccc8a68f870fb6336c0f884ff0aa924de41786eb0bce281c4c789cf14522ccc8a681f10b9a23962268aef00ca24dc73945558a463e02214ce45183e02fc05e86eb0aaa340c2148aaf214e0e6c55c926f16b23e1c73d8cdb1a5a) (ReplayFast.packedGroup 6 0x20745638abb151e116456491af0742282c4c982fd13a6407410d8835140a3d743b08e1688b329b41d08db084ef1a3c5548abb23a62b243b7888b14da207456383a10d2e1a5417e8a8f0ad2274c505899323e228ac59c8a7f04ee16f44fe8e9515e627e4302845902661b040f0832501aa2244779923495e7183490485891ce60a1c579520785e207ec79f4db190f620d43ac8db1098a218a8f8c0db1f62316419251ed8bbe06ec34351e78a6614943f051d390ee30528c9c6b5114a29b28a2c0dd0b112cce3af81f116652e0e2b58b829d4316fc75050179ebe405a668c6fb19a143d62e48cf280630fbc0184fef8b9e464a669c71319a520062b5880097631f5487a4b598f762d646188bb110be19847f7512f8f7621cc42f86470ca221840d78fef974a1ba463d82cf0eae48f4288913288531d7c2144b83804a3fba43ecb8310f9034e74d80d29d4300a47504ef18b9e3bc2340c88b0d01274637e89d0a0d3055483449138076244a742c5bd1d0901564248054a247448c81b42e5814a0b92261c487098544361ea9318a2170694925406f802e01ba018c7c700614416445910ca1c3221c8704ee98cbe3ba27e4c20f22892c0e1408b02824b1bbc09242118d2e0842738c0171f9119d633a8e708e9f19243a750518de6414287fc88b22151f5e44187d6871b22041c650f58d864d320ebc69703ad436617e91e6a1a748744fc50a786ca47b2649c5d5192532461ae8c909d1b08bc7464e579102395a813c647204d3c7e4108f1e8b57150c2d550498c9a47c2804c09b225d3fce0ce8ff29fef0ab47fb4f3f86e23cfa108c79d04221b427e0c79b15b13aee1f891389c3f1dbc80446b590321ad26c6d2ef14a5331e288878e8d6b206c35a4c3d8aea30f25ddc5e1166f0ddc41646ffa5ba331c3aa46b581621ad455586ff0ba6222481b882d145a0da41b980db1373296c5229335166d1bfe35a8aab156a02c45488569111226e45dd8a810de21bfc9414bbb91122aac34785dd105a0da485349b995561a3c75d90068dff16f45dd46b581621bfc35a85d313722224416834d06d20dcc90349b98ba616cc8698dbc8d6b1bfc05888890d6a2a8c5538a651b1a29dc37b8fc11d764adc70f89b925593f0653b8aa70dee43d494d4d8d911217747e0882d155a0dcc2ce46b591121bfc05886b514ce44fc530885f1f821e5c95f46b5816240dc37f86b5151236345c0ca25244a29e42258b80a06f22242f083751059363644480b10bba3f044168ab706d20dcc86c46b591121bfc0588d8d06d220b42ee8ebb21961ad26c6c8890dfe02c481b90cb209220b41ba91d32536363442f83ff0a764a82824c8890bc2474c7ce875b220a3634929885ea06f222437f80b10bba20b41b992b51f8322242ee882d06ea0dcc0288d8d18023f041f0904907fe133c2ac801717f53eee9198f9d1d211bfe44290ff069a0da4870837306ea3eec68386ff14ca40dc51146ff9a0e4ac437f8a331436004452f46ffa5121bfc51b52b1947a28940088a78a1ff02c487f8a65110a20b42ee8a5f0896174c53085e1143616ec5c0401186b6004287fc0b1110a20b42e985e10bba014c34090ff15462894544905514f143fe1d082fd21fe288c7688a3aa1ff0e8417e85bb0d1e43fc2aa9111a22228da340c2f704ca099c0ec914b0402106c1558680a20b3a445418a93145e3ee452e50ff943a2eec50f4fe994ee15a47dc4f518026005c86a8ba700ea143c7f44cad997a18125ddc68f08961bc45dd8f510d4a1e5c882484598ce286a28ac51d0a2a203a37fc3a11089195e37f8a3a86ab036c51340b1816220641aa80b11b1a21cc42f82d70cae3f04656435586aa195c55b8a67016243fc55187310b3943fe32b8ab514ce0d549648ab09fb703547ed50af869e0d6c50c412da192004c09646578162206c32b4f81911217840e1837522860264826465786aa02c47c090af0cae12e42eb90d30b5d195e32b80b0a15f4b147c0835501624ac487f90af157943fe05890f50162341c87f875b0d1e1cec5d992c7993a28da87fc68f21fe29aa958cf8101621bac9588aab15024b1c54852b19f0202c495890f5a1ea2a92963cbbb0f2e3e2a958c6eb06aa3e04058887510be1e5c958875b10c64b14929d2a10a82494a962cf811d7602c295fd0df14bd4ac65468bbb14f93e0605892b10e760d543758fbb256e45047c092831c3f387c89f4f81a1f61b642b346b59f021ad454652b7a5062afc9378aa521bb0d247ce8a7d2432437295ad2b5227d4ac61aa92b0a5373e04556929b25b13e063478f9d0eb6303c54149b9a282181436c85671f02025c4dc52b5a1b22ab45238a5d069e2722958d2ab24ca44fc956c59d262e2ab2955d30715894a96561879915954a6e553879915594a564448412a5072b0c5558a8115962a443cc8bba8fdf1fbc51652798a3a1e52915ca9318ce28ba903d0d9159629c455689c9148d3b7655593351665338e96c8aac95cf0054573482b8a16159a32bcedd1056218c671885f0cae42dc16b8904a407112c54151d3951a48cc976514189ca187c300513f965a29c2857c875215d43d643a886310be0f841f187c11c43004c7104ebb90ea2fb2596d31d14d50d561aa80b10e6a3eec058872915461cd453c844b15123ec47588a2486ab02c43948ebb165a0d54556868f14e2)))) (q (q (ReplayFast.packedGroup 6 0x1b8411581dd1a76453a2aac6e51e061b7a0fac72509162cc40fa448f8a8214f436f44778dc2151437241f589160104372417582ea191c9674175904205d42aa86430d6905d640d881903ea190c2e98dbd0b66086c444817520ee43842cc90c907aa11da0bac6430b66086c929808f0c3e48248b3817507220f4c1ea9297120a070c1ffc5370d15086e0a981ab246d07d640d881911122eec0fa862f0c8a192410d85dd0ce24bac037894512ba209c88691670c3e1a340e192ec8437206c10d83d51c4226b465590bd1f1d086e40d881904361a0490e92fb1b9a19e210dd0cb25d6086c91083491faa27120fac889103620640fa85dd18c243842cc847707ae0f54037855907fe1a0c416860d1dba482223bd167246e490c32b839102a605343e4878b08ed07d65dd881b03ea371424791230cf2362491187750cae44c41eb8bf08cf328fc85792508caf3eb43b5448f90362eec40c81f5243e195c6e292eb1f022c04607848f0cf20f5c3f941f59036206434081f5077a0f5c98c8679891e19e20fac81910361a0486583731776222491b924302a6053491081f522ce01e4178929483eb187c7d681f50c012eee44483d306d22edc1a1902117761914324931097770da41e9888917763ac40e185df0b32459c20a5021859a0b1c1cc841903862622758c36907a6222440d92371776356c81b81c30bc23ac486e8130977748dc4c483448e6f221439b8bba9f5b01dc30f91789dbb1bac76e8759254e489a4aec8890bba318481b8fac928b157c339916724c2408403c447792ba01e44a2915b263e11dc03752eda5da0d247ea9325938a28b276ec8331dba2ad298eca9314ba1f2c5175319a0da2afa23bc55908ee114491453178c924b4a8c8c55d0c8a203417a840324121a225f8c955135a255c7c78ffd01de170406d83512321195e5f8865714ed4c066b58782a247448c32488a48d03221439b86811776014a32bc65715454bf64c48398a5f725547fe8e210022255a979c2ab040125669048958a5db2a4c52e8fd5145d4a0e3b79130a4c30ba46a15221911240dc1ba81c30bc2413486ec74104b61062452c3750386229242bc2791d8e1d5210dcab715263a449308c1b150507d602992eb157e1f2460786eb0436459c03c910d05e2114413381f5263d086e03b84dd043601bc1ea827b10ad3fa644481c30bc21a1a607cd03244e3fa45518c0f14f13fa61a489c524de43747f4501f86ea070c2f0812a960715a4526448f8c3e459c24783d707aa01bc1de927f0f2e213c941448fa4123dcc69e848e86930d2454447f3963627e498f90cb0fe634f43ac8d3894130bec50449c5944a28a47ce8a228cf32c6c30086d922f2123c00a8b03203e0aa4910448fa63e13b44fc861f08c227344e28679091d4a0e55b8a931506437c55650cb956a2aac8659282a5d729746998a52a5074a0c55a52d3a222054c921932b0121444604b809922214b3e7e686b4a59b0f6443152c783de1aca962c0db06494afe4c589cb14062bf295ec983138627ec57e52b7808600fc2dc52b594b60bec52d8a2d25630d44646524b820e0dbc92542ed85da088c132524ba496388a765cecb072d4ab65168aab148a0044540521f95562a04225921ea543043c864421b8402086a94ec0651236113a94bc5af0b66023c94b457b8af60c8286dc60b21b618120cac1950b7143061f290c0a53707ec3605297997a182a944c2a90405494e2d7808f0c012ca61568b28a4972e941a34b298f2a49e45944c238eb2308a65fcc6d219232fc7c751f1853e0a121cfc46f073d475e44f8c29009607ac1264061809a018422751d38cba0fb4431511189da10d26c4c4eb1b123c227ddca8b0ad23eae9998e139a06205a1a4c349150d34ce95e8a5a90b703d442d48a58bc2413210dc26704c60b1c11b405f843618bc2aa8ab314da192432286471db62b2402f88a50d1e2aa455d8b2d17a22b02596c88b05de1dbc3d788068e630dac8eb4555843615543988a670d1e36c2398c6470c8a19243178819165a2ad41d08d33156220d43ad87309a6732ac54488890c5e48741778a251faa294c1b4881b07b6340c33a8418965b1a3c5968d3310362a1c4d88a769a6722242ee86710b3a31861b98d32965b1a3c75f45558aaa474a398c81b1545155610d86470c8a19242aa8a71103244e49178a610e62297c23685bd1766341c1b483db1c251cc6537867110362cb22aac8190aa91ca62ee8faa8aab0bf410d855517662a42338d21d0e6a492a2aac6490c8a191c317872918c219c42aa8a870e624a72338c889206e3eec1b9882d0ce217740298555135a0bac20c8ba504c93eee1d082fd0b3a4a5a630c2fd1f76205a394d21d222247c44d88c610e521cd453b4c61a496489440d8c60a49717742b2800f1f5b01447d6521d911240dc0e183750bc2264439b8dc5209a04c409780ff2192038417783db193d44461d082fd243a1cdc2aa9111143d487634d83a105fa15544d68a1f243a014c3409110a43b17745f0800f0eb24b1a340c3730d02003a5f0c8850e6a15945f051f190362a1a8e9ca890aaa299a4c8c3750bc6264262dca2f18b629728d7c57f0641255e0098017002a255a8c9c81914dd38563b7923c9b63206c5324af39c2a28ca22ccb0f04ef1b2c2d2421b8d6a02c4559919304ee2b04536868f1552) (q (ReplayFast.packedGroup 6 0x2c8c3e38ae0a03f21ec323901ea62f21b455e4c1f8372307a988c7b91b414bfe21b848aa1b71c9459841578026436c86a801302ae13c2906cca314dd455e38a86dea02f10ec2c749c58026271261ec82f22ad16c67af85b1202d0efe1818d45073e30f4906888f042a0efc079833ca43f1e7490f52f5841e092a976cf3f03b208da967cd032642205a953c43715d14a5e6518aa4a52b0d4c526526b86a6295a927c8ab1852225490680f31e95490e0a18384a46f0c045d95225853a0a12910cd031765487e10a80aca43b089c8c25217807600dc5d489baa41b22cc44780f312f947c601d80372383229c4dd51b78e1a1c3c51a51b1844211da86ed1b123813abe6e38ac121ba2a9a6e3cdc71d5e290a7c0c2af15822a9c3838a7c855f3e041578a7ea34329fc2258aa89f031c047c04b238f722c8a8bfcc6d19fa4a1235ac013002a1ad28adc725180d216e2b488170d2e3cac42d8c5e82fb104c20c9167055a05f41dd514fa04229e4891c70715451b9e39386e6a223047c4ef4ead9d5a278a87dc3d90ed543763848a409dc32aac7708a448cd32a445168a5b06be19a26dcc3711b71055e03a84e10122055a865cac3074229aa7ebcfd714cd42f66138a549baf10dc6eb507580a21332834c3e10f86219281fc9f90c02181427281471b2a12fa0cac463093a06526d1c2f11b45408637786fb14ed3f3637a8fcca03f0fac43142f385e6099c15588089faf0e8455a4fd5882a4bd420c4fcd8e1a29e27c0c70d14ed0abe3818aa884a30bc42088251055d3dce3e38fd695bf2b7c00b4edd844a46126efcae909e2436c03a91269b9b10dc36f4dbd87de45aa6b2c9890695196e32d8bae8cbb21d432e8fc6980f1efc7eb4bc589161552598c22706da46da594c48f086e1552585c725044e0db409a86e5165e34aa580c7bf0ead208e08988230cba0fb491d49d587da17fa411c11302ea21d41ec8fcd22d64834618865b249d1b6e1f5916a8d6b468463d437d845e1b8a089c37d0c92044a2ffc097177517ee6038014822705d4089871d110e0df462185fb002a27522fdc7b505de2fe46b786731a85044e1be86490225118628c846089630a6c142411382260df40ba88190c86191425887250e2e1c8c5948dc518da432497d8cf1114912c63228d3b0aaa1ad43228b3113a9044e40c817509621c5c392837d0226208c413864524d64cec944910c822705d425887250e2e07fc3c5872306fa190c322926b07aa456c0899331091649c45e24113a41205d41be864524d612c438b878b0152006c2fd86db086e05d41be864524d60f5432184b10e461c946e2862f0226229458545fb87aa49c421c85ff09c2332a258c17506fa310c69d926b072a2f144ac85551602007499d822b07320e4440d85fb0bfe459c3c5928906e60994258864303e92c060ba837d188634ec9358395178a1554021843308f610dc1c8817506fa40dc4449167075a206c100878b16023b0c33692ff1059310e2a185470dbd2ca667787bf04fe1d5c2ff8b291d952eee8f8839896631efc13f8757178a13b402149d58c924d14009804092b30b2c16386e0872b0b3416886e086fb05d41be83950e3a22143d9855d091e203440282a71d39116e5538a291482004453e439586fa116c1ca86010a6a43ea1cac37d02ea206440d8395242d19e62448dbc8ce340dc44485dd09a23184028445b903205d41be8395091e2cc43004435a44a31321cac4eb0f7a116a1bec17506fa1c743388395003a301c00a815321b50e560ba837d0e3a19c4621804112b2275433c8435086e0e5233cc71d012e09c469d8390872b27540ba837d0e3a19c462183950dbe155437287970f6a054c33c839293ab05d41be871d0ce2310c5dd804112b20e5444282a51fee201c3cb87b5002e10d40a98437246e1b9433cc3bd07ce08c439b884f263919c63d49223097709e43ba875286fb0df400e88190cf205d440d922721b6054c99d84bb0e4a1c8c10180770ace41d487d44bb803a436c0a98015045609ec99d881b0fe634ec33882cb07220aa4444903704060dcc132882d0976014a1bec8190cf205d44ea87170f161c9462181ff2662256403b915b075a49ac0a9927306f90e568e58dbc86fb310c99887250e2e07fc40c878b0c16181421b920906fa09c46ef839493ab19e440c81750fe6310c0218bbb086e187c9048435012e34ec40d878b1112456c8b3917f03fd19e60ba89d50cf21c8c6b29223104620948a181a1002a4cec1558cee9acb4b4c35a467993aa05d49118d6525a619e4155933a93ab05d46e687230e2e1c9440c8fad2446159c0398edd1ee603844ea87bf2352407c97d4f7396363dcc0098ff719dd27564ea84ed13993b769118073012e444498b809120d2068407188230bc21a2a6e6c81902ea3eb49118dcd1d630f5c98b4dcd9a76490c33c80410ef613b400b87bf1399310e0aa8c431635362636e8808988740fc6214d6587ae34ee2aa8ba5165e1b82607c1831d9641a2020c04100861b925ddc6010c0a054c2aa843700852b7e2428ade9663206c90b4b0186e60894175825e938b005c00a92b688a3026c04c84510c01251617d8a50920b2a0c5238a2f00222ab233cd24325a633bc00b8015008619e23f9c6e50dbe0b543e747c98e4a359235acdf10f7e005233cd1c713b10df63e7837c8ce3) (ReplayFast.packedGroup 6 0x31b435f8dcb0cad1afe17b888b0aca1ce413084cd101e1afc5b546579956005c00a8013003e4a143cc8017002a004c5e8884f0c5e18cc1de893f16f63e3c57286568f1b0bdc39c878c96d7146c22f46578cae250a057c017002a004c7388835015e26a40389030815f39c441a8017002a004c4a68dd9003e328c0b8856913fa01bc76d8017002a004c4a68707124e2444019801f1ce232cc41a80af1cdd2da600b8015002600f4636826504c20d341b2837103c23e3c5b48954904f1ad48d9412d99f20d2a037cb6b00de1ad440d8cab002a004c00b8fe5003e253409684b31ffa07bc5c7900a825b005c00a8013195604b48d389ad016238342b88fe5007a432463689570e8211b45f58b6d12aa347c7c7412d9112005400b8013008600f481b882d06e6206c7e592fa80df005400980171fca01bc40c804110364c7a037cb6b104e3f9400b8015002600f440c881b00de04b4391872525f52dae41285dd0bc2432463691d316d62fc28e9c017002a004c8d98041234e26b400a801700263f9400f8cab02ea38348dcc63317a12fc68d38017002a004c01e8c6d17e2206c1b982008d6b005c35a51a78ba641625b5c36916d5416600a92569fcb005400b8013008600f47f28faf12ad3f9600a80170026469c38e81751c1a206c4a690590ad6112c6ec8fe4a34f005400b8013103625342258dd9234e38342b588191fca3f3a8d3c015002e004c0218c6d0dca05d289ec71d1c9d3ebe2ee8fae9bb316ec00a8017002600f46ec89ad0b822554096913d1bb226b42e0837512a946460f7820f04893ebe39a8fae9bb3005c2dd8013002a376289ec0150026005c2dd8dd924da3b6a895c07304f225e2894cd3f109939462368cda973317445cc4b2181e62c8436a86d30f3a3942289c1850c59040628985190d1100fe08281010bf600fa88fc5ad035a155288dc5d721f7120439190dd8b5e310c2aa81ad0b69434e06c858897072e0c42650ad8ede2a62754cbc31d5204148d34f99902a0d7c190457995a6121c113871b08ee487489580411a4e44a4950457785f6205c64583350af215dc7cc44b39112177463040b793ee02c4509406b8ad641bc4198587053205b42838c2900ca246c4a590ad00d60c4c259881680d7001c05b806aa15b15ac2c3850708961da2838c007016a200479e852b8a56135a823cabf01622a62748ce910162355281dcb9525160cea813cdbf1509408e835858b1b132a042258aaa97f325645fc4d5f8c9e357a235c20f08d61e6c36a475d94d6299466d8a6681571d740554cff81b6172c2c54c1f94ba2adc1078b0e8e5f1c8c397921a9813119c2358ada8feb38ac1a383450c9e192c5d2456185f6344a259cfe70ed111d67d0876885e7123c278429d913a248c2b48c5d0b4233fc00384748403099413182f1040109465da8ad307ba2cba0fdc47b08a6133207ec04f06e2353417b91e91e7e31b40dc80fd00e60aac14e82a903f6094420d91970356049c070913d0ac21b7425982f28ac313343fa8ddc81fb013c17b837123d23cfc1108561037230246a68079040203f481d847b08a613346c48c1f083606ac0c081269b131fd48ef40fd86e2037c07e456180ea01dc2b0820108ae1e0c6c484cca03f0dc402792ed04c93eb632f85ae817b02c405e4d558ad615a45424d4d844a0bac1324c158136025c1758265174a104207ec0fd037235525abcd2b044e3e32591c579102d28561af830114292b9e29d85470d1527762b58aa08cbb16cc08289c48cb70dcc323c88910590ace0e382b3051e086483882e28c0f2bbc2c544018c22319a1dfd01514c5069e8118320831b06340c5833682af480c556413983de2a92058c0b10c8e21cc0ba865b263244bc411865d02ad02c605881390f82191c8234139827221ec32380b119d2069c42f88630f863b6c1f6805e827302c4323887b216a02c443d81390c8e3054323906920721f9a1c1c77513ba201a09cc0b110f6191c6748ae7034e474c200885f10c642e488f90390f2e0ef486985690b7e44e4009801519563e3c493891100661bd418188170d2a1a5c7af85b11d6a22ec1df888f010604e413583828803191c30390ad10c5069e3238b9b080227140d581a7173e2d5c30585d1011d2b9e3238fad21f5181e32390270c42407c431860721ba004c86a91410e9246e2303c6270c0e211a570c5591a991f9e00b8ae681a740943ed85070a1249f2058cabb0c8e21ec88d8b2301621f9c42f40b1a236191c43d8b230cb602c42908ae1151629a4557810b14aa464418185691406272c4c58ab9102e16c47af8eb50d2a1a5c44780f3114e034c36591f5067946463db919110c92c8e59190392509055e3238017002a055a8e9c6470215447e81c89aca23721ec32392cca0a70fa44314f5185be22ca68dcc6f1a361f6a75ac76120a52b8698b8abd22362c8c3238eb515c22c949424eb5a236409c59186470cb63ad47a8511b8c8e218c86ec621223d3ad6323865b10c6188459191d31d6a437280fc647204e0b5c4314b238c8e21ec80f840116462aea80fc3ef10c510062008b9a9647191c591886715712c8e591901f0c8e21ec98c82b107c221943cb898b1396280c5348a5515162abc18185bf0ad21bd442d88171ebe16c434b88bb077e09ac1e0911a96472c8c55e53198f8e217a591c647204e))) (q (q (ReplayFast.packedGroup 6 0x2134317828b00823f3c00a8013002e00b46558c7b0f52007c7ae8c6d060e213c864830508d60f24426819b077a249c0198e5b0c7624fc56c876b124e244427c8a0515f50c16037803d1ffa005c00a80131286015400b8013002a00b46558043060a213a020c03d1ffa01bc00b801500260c1c020894300aa213a020c013002e005401e881d00de00b46559285060e4324427884d077a18bc19d80410e8e12e48bb89ad19d6396c706433b805a32ac00a80170026010c3d489d886630c8c18f816d0532416a183c015002e004c0168cab00860c163cb89d883c7011c253402d802a005c0098305128601bc76d803d1ffa0d748648c6d005a483c235402d80de3b6c01e8ffd0dfa004c00b8015005a26941ae90c918da0ef40f182fb24250c160378edb007a3ff437e8013002e005401689a506ba0bf40f1c81d129a1a3c963402d805a46cc15d8935002a005c0098dd900de3b6c01e8ffd0dfa00b48d98927122200cc0f1884f10a22e443d289a906ae083c94c833b0842204c18383051d660cc40cc841f1cea22742c3894104ab184431f41e3802a005c00990c918da11ac01691b300de3b6c6ec8955109a1e9400a80170026249c48881e318be0cbc42d41e380de3b6c01691b31bb200f47fe86fd12aa2f1c42687a5002e0054009892700660f2c56c820f06ae4a145e887e70f2e0dec49a8921118624444d689c50da641cc12a88151d3615b419c847301f2011c669824b03c60b9212ac06f1db600f47fe86fd005a46cc00a8017002641cc10786d3109a1e945e38043124e244401990c9102e3acc233842712ae37ec12a893e938b2444019881110261a5c34a84bb06722254059906b0b1224fc306864322f1255649a8015002e004c6ec806f1db600f47fe86fd005a46cc49389110066212c0cd8f5512aa26a41ab820f164e1ad441388130d2a227419c8895128202cc835863e9353005c00a8013219231b423549559bb201bc76d803d1ffa1bf401691b31eaa24d448b8015002e004c4888033219231b4828820d07921b444d488110d2a33c444a895506ba03547398f450b161864023844e926b005400b801300de3b6c01e8ffd0dfa00b48d98927122200cc8648c6d06ba281415d837b126a2714426819b169608341e482b50da226a4122881119e207ac4aa88ab16a318646474b4b921622dc1e68b21841e209a4e2c02d2366005400b8013057624d44938033219231b43d187a5116e0f2c235c46b13510aee0378edb140a00f47fe835d002e005400989270066250c81880551dda0aec4274935805a46cc00b80150026249c019884f10a22e443d2862f116e18f41454827978e1e8c29786d48d7f204c17f8301112a389c45b87a50da111ae1e9834a8843205440886fd164e212c94c402d802e00540098421129a1a3c0378edb007a3ff437e835d005a4b1a210c017002a004c80c80b11c1a184435f8015002e004c0588e0d1bb201bc76d803d1ffa1bf4837906b02da184441982991222249c2b585870a0e22bc4a48c29181a231c45589170d360dec65f8dc90842113c3b4846b09ad1afe00b8013002a421a35ac20f06ae1bf4368881306720cd40cb86950daa3d5466880ef01e639d444789351e8900be284802f185111662b886331bf633142d0428b938a26b2135c3871a520a2c135403d802e00f422c86bf135900f635a87e705ee00f4710872d16d100f622c89ad0c86383401e89571bb2209c2ea90ab12a9209e22c905913591ad622c89ad002e005400986b516962de44e246bf802a004c95b46b58d6a209c65546b588b226b400b801500261ad482492b68d6b11644d6803d12ae01bc76d87990e1a08e400b80150026249c4888bd1109e18bc1de925d16f617547c7895506b2351435a8fcf1f3a3ad417d8d81191a3d7483146b5802e004c00a806f1db60f241ac870d124e244440e82fb191a036c819894d03e225c43478cdb02e21d147cf403d802a005c0098043007a432463685d10b6e18bc8248b451956189c5e8801e8c4f159439c84d088b301bc76d8dd9002e00540098927007a244401990c918da02bc8d980b116da38347c785710c4e007c0168353102e1ad465586950d2e116432b81e112ae1afc4aa80ef1b7628542d28f4b0c6a39d235fc5df17d5116605791b3002e0054009802d016238342b8881708b21a3c4a64459815e46cc31390c918da2db47c780150026005c00f802d016238342b8881700de3b6c1a98dd90ae2005c00a8013124e00f4488803318da1a5432b89570e66098c1b8895501de116232bcb3f0dea15c460d846d199a18d459046278c4e1c846558017002a004c396894d0d1e02bc8d980b11c1a15c401688168c4f0bdc05791b3016238342b890c918da2db47c7887b00de3b6c00a80170026010c01e826504c20dc44aa80ef0c4e255c6668b511955189e2b284cd101e1af497940af80de3b6c6ec8017002a004c01e8c6d0d7e255c0578cab0cae1bec23682f70c4e09941b283711f1e25540778c8b1a5e212c2d346278d7e255c03780af1956376405e808b1c1902be35f8957109216440378dd9002a005c0098043219231b43728c7b237e1bac390871b0f2e1f3c7c7801f129a40745728943015e26941d885690896161c3068883108e1d643ed854b0c4e20fc3318db4815f348c05746bf802a005c0098043007a) (ReplayFast.packedGroup 6 0x44c0a883730e4a2224259805321b604d41334151911204440ba83730e4a20b400d80b10966174c0a88c430b561fca0a8c2f1241212cc00d87250f9218142478151178904d68a5824e822305d4392811105e602c400e836d03ea04d408986df08f608949a2837300a6138413387c985e23a72270c7252296222412741f582ea044439284e10f9208944ac847b03e913860ba872505e602c408993450f9e026486a436d82ea1c940588b0b176a026404b87ce822305d439280b1012246c411086e10f9e0b2c04b811083eb014c1b98264822305d404882210e4a07d42e98b45173e014c088836d04c907d60ba8725012246c425981f485e702c42708ba71b9a0bca901c4870dbd2e9e2a087cf174e025c59451f590c62ebc98c91eb87da004a169c3e920a621842a384c10f9a451c1688fa707320ed40648158846b0b4c11a51e98c9a217a8e9ca1b14be28cc0088a64a39b02640de864f228506860d09142a34f4c9451751878cbe445a676ca21149e33b451c517f8cf641ea8bdc62916c545e60d6917aa2e315ac54a511f8ad628e2889ca3114320044525510f949e43e654a8a3911fe2882592c3c3162d2be604c80970fa500ce5928af9262200ca871c2fd14653be6065809095f32be48248ef8a19321840d7885ea16b0f8c20b4f319e622a52855c2d5058e201a791c5d70e46120479190878a8e347a738c9eb136602226edd14300ea05fc87c4d1190c60f8c0094cdb8386222c20d4549a622418a28ec809081a201227ec51d1fee39c207fc34d1bee0d7c1a984fd111621ec523859d1466344450b81c318fa0eb48b383af1a2e45f41a180ff0a92056451f92090db20d0c0098f03217d15261cc81dd059a08cc5dd933d002646a424284df0aae336c2a4851b1bb531f62088c7d20e746041a144fd942e070c27e8d11083210541529181068634461ef83d3148e167451944fd942e070c27e907b20ca41cc009855d1a22041c51b908700ee01cc17a862d083610640588ff7077a291c7ac8f00a10f41ec52292091472421c07d8414a10f0ef41ef9045148d41ee8438d1c9a23285c0e184fd0c1a2914688841507a632d45194d11942e070c83290730026157427e8ff71a220ef41ef83f7148e3d6491c4d11830a285c0e18d11083141ce50b84fd03860f740819073082a10640c28d11854a42aa27ec1c320ca344427e801307ba040c20a8419054a41ec2ef8dc5024e0604855d17d077541ee0e18f71230d13f652281c312d6278c2ae868d0d12175431786450ca228dc7878a39148e18442f885ef106e20cc822833b09fa064c74b4d118386419483980130aba1a2429f85471a2225043c3907aa10f0edc8894d119a22211c1fb89e0a0f71d4451f507383860f744a086290ac643dc344506585de47aa831d04917d941660e185df0d19074634b881703a21b4a09bc1370701341685b90b31a0a004a256c4ad240941263289048a0a3105420d82c905f141263298012a063150c80cc1ad002540061b591cc9c37007470d4ffd93b22afa7f2c7ad0f5e004a214d12d1e3100ae2e680db06be1d7c015858b169e2054214402b81b60d7c01586a3142a0c9c0b88fc29f9f1a3c3498218888722442218afa9f9740545384f8f8ea615043aa4db78f7a36da7a9c1af00253c7e1b28bb69e130f948324b338dda2cca330c66100253bb63b88a989ce30e4c7a9817900f138a617d92b0963727e458d80909c43350441a8837024a1d9c8b84e0d85020e5a61cc88b1871376634a8e28805b0f8c1f0802c9b77004c115916f0f7e0b626bcc64f20f535be24390dc9a3f16d488f85ae8b8b3c7c5478a2b0b8a29fa0cfc19f0d0933f62e68a2699d717345144cdba3521d4467784df0025331638c8cbf98861552235c7bb08d633f265cd1c91456172c53f4b87970e2a52627c09b0f7a313a5bfc51122662dfa655c1ad209931ee3de87bf002531b689b82cf17e30f5c009425984b2106a23bc07905e2422a127cbf118da104c175824f0dc211dc3e74c6d83424a1c69d4bf18836105412790010dc12e1e3808a9a8127220c0de910f082902460488092812b233c0da4093812a024c0094b7f8e921b7a5bdc7a90ee620245b6c50b0ea106de44581b696d3320455041b785ee06da3bac7730ac620120dbc7210f52201c6b7880d0aba34d400981b70eea1ea43ab8b691c9d06de39087a9101a15744038d951a6a004c3ba8d6f0dc206dc110809705062dae8b383d7082d2da689691329697070c5a5442982e210a25a5c5df1b712cbe6bc86e893b3089c3908f7c938b0dd42ed882c935b184455049a98c222a724d2c7b50f66004a4abc6890d0e15942f249558e2216e24a6c36719f20d124a1c633153d25064418b63082924fe5bf84eb0caa18040bc87bd1b5227047848aeb24f10dfe23f8ddc83ab0e041bf85ef1072075421784fd051a384249ac84d1591249e54a870514712446555870514891f9e43d8fbc8ed70a6c17c4627803a01dc28d913a8af3171c65c44b990ee193443244a78bbe013c313446b99b21d5a233d21d0af2089c5698b2f03560d1a213c03700722c3c4d7433b909a0b0442843078e3a1c942ce430586e22e1a145c0130ca242d2021c56b0c66438a020ca5d1cb62932019c3f10025005e2258a1c8027007c8d98015002e004c021802d22fe32aa00fd285060e)) (q (ReplayFast.packedGroup 6 0x3a064368b009bcb41244314dc794de0bec40c8a6d06ba08e440e8dc721ae29944b989eb136637946f683231c5205b406a8e8115da396473786931fce3f0c14891d69d0329bc11c881d21ae2064536835d05f629946f6897313d60cc26f2c81d21ae309a6c6c8e30431110e75186a70d4a07a42214d878ba2437224ac4950936161a2bbc3530aed216e2df885a8caf170c32b42d381620b4a358c8130d610fae2c883ea9a430bec740485986522162607c5c9181d11ae3dd846a8ddb0c0c59245ff829e17fa10dc6ed243d05563dd8750829306b410d4091829202420a7c14f01210436086809081bf037c04840e182aa024200dc01b01c1056600d815882bb006c0ae401980320562668ca2120de28b2653c5cd1edd303e2b58f7889ff15ac30784ff0b0d042e824810a96cf21ec5804b07a3063712580d0b320c524f631a874f81ea317a3a6cc8115091d262ce8a628b472c2c514449183822c1a16cc27f05b10fb600e849080df21d485c885f10c61f041f1806e87d7363497185a3183603bc50e428b90e61abc1f683eb05151abe439886310c21f0c8244429a3fa20ca1d1c799164d09f620d8d87082908ae56592a5109d052e6038bde81a74824214400d8296206c058822b0eee1dbc0068ec702be1d6413e80390746034c548897b152627cc5478a8914c21bd43cc884d18de3ad47af8e17109d034e3ac876f0eee3b1c0af80b1001a08ac0a5827d00720e8c2f3805f0ad216fc5eb80d314e22b2c05b8ab71d6a3d7c2d886f515f624e4497874918de19040cc85a5185a1aba3a4cf2b136211c4357c6cd194d034e5eb85bf0ad200e45c580d314ce2ad44ff8e9f1d6a3d7c7168e171a41034e2df856917162f5c01c86f50f322d745e88f8701a61f6c3ee819b057a22cc45b892d185223842a882e119a211b40e882168747263c5038ac3158a2ac45358a8d1d2a20d41d18833220218643578c2884fb1ddc3b7800d0eb209f456190cb10691abe70b8d211165052e3bd92091d8e4c4c32180150c0a13b40a5809084fb09f41158777156a00343ac8fd7106909f640d80b10eee0034763815f0eb209f44b989eb14da29bc53886f50f32213441a8eb50fba1b5442782911eca3e7a13ec81b01621d643b787770bce405456589d7141e2b1c95286f50fb6213463786d5109e3a7c1e388bd116616fc812846d1279005640d822b0ef648240068ec70eee1dbc3ac93130c861b64896874d0c0a00540b9827d0c86181400e80b109b632f42ea92530b5e1a142a584b722160dc4932926725563f2c2ce8a3314ce1e648ba44db8b6616e42e8848c84fb08a435d81de8457136c13e84eb0e921d3c00a822b0d5e1b823a7c27d0ef644b213ec4db00321dec904800d262609f43a7875719b22c0404c864521a92c0600e916c8e9f136c3de874f002909f613e8b008197032c00a44db8ef6482426d809113f24d142768b010d5e0e5226dc0b110361dec904800d1d8e052c30286d90c1218bc32186490e92004c357855521da118c26d8e5f1bc9136e5498a4d1ba62982065d16f1601003640d800d0c5e3b1c0a680b10ef6190c90486490c8a004c13f860909da1d2476587851e123e6c1cd8ba509b62b245498a5d16ce024492480ca96cf49040f08c2689b70034763814d0ef64824304862f09b52c6e765801289b71d345c68398801b3b1c0a6877b09b6003470644db9d8e05345b3877b1636136c0488ff7181d136e58d84eb0c1605e40aa807909b60242791c5690b7e2e2a74ec1c30bbe1a125efc0130f7a2f92586c5d117bd03261e99035136a0ec48868413082a36743b5829b00f22edc4f680c901220a147f9877d161a254a235c9c108d537368f091de90a70f246c188529b0f0b248c64d5786ae1ad47e4913501ea204440986b11266360c45b4c53874e361c41a4b0b8bc220645858a7d1aae2a342de811302ea2a6c56186110ad6206c6298aa69aaf3e5c089817515362c2c53e8ab11aae37345d38a8c9b9b010c5624d5794ae044c0ba8a9b0ad62ac417d881b177e2a9a5e2c62f1c552c2e0898b0b02262ac45e28a5705f6206c553868f1a252f165e2837510ea0f7c1a1886310c2345c2a38f02978b044c2f1881b09662e9c546837510322b0c5538ab11112070c5e2913f07a631f41a18419075a46025e2c57108612e9e1ba87f5820e1fd25acd06f1535283650683e910e6218c43086530ca23c0a585c17515351fce0728fd2822722245858ac50fe62a345ac836f10363ae49198aa714fa16f422588191586436c2c386111536044c9834b5994ae0dd440d8aa71d7229f481b8725148237141a7895b9fa203344ad4b0ba25e2ae24f8c5e106ea40dc0e187230e4a3ef481c8dc520c641323f9d11b13e21fcc88d887513e31cec52b81f514820d3c40d8aa710322b0c39d8a5705f629f44f883a921963e8c50389cf131e044c2258a9b0c2215ac640858d102e1d947ed49f19f46281c4e7898f063e20d441b832103d2142478d816f13e11fce5ac8ab88f9f1c8c7ac8bac8e770dbc2ed8e2b15aa1f3c6ab873a8f9f176c56a84891c5606bc92547c9a3560f743728cbf0682466a39dd1cb0b5a349a397ca5709c33c2c558436d8e762b143978a4685e7386c100424f9e462eb2088c11102ea07d63929036822304440a8c4b30d0104d62e9800e8223044400c81750162) (ReplayFast.packedGroup 6 0x1e345798804959b068c114c82f103d00562e88d311436034453381a314da207453785cd01b641ac5318acd0c862e7c231847d08f2043c0868ddf227208a48b7801525f22cb43a981e114d61e5c64686f519c134c61b387f4975b174432685af0b6621ec8664b83975a12048438ae281a303441c7c4811b0d0b060d1835314d903464998a71058229840d18a6d12e627ac4d98d23071e207453785bf1e4628146a0884314d60344337438f94c2068c53685bf14ca24cc53882c1065229840d18a6d12e627ac4d98d3114d61c046b4882f1b8e341c9178a3306a637046ff869114d2301c5ef81bd1706351c6d8858b1f6203341c78a1a9b631a847ff4d47a052161c7398fc49707068c536870113d626cc143875f03e2034c356832314c616143198b829a6324cc53882c114c219bc69880d194de159444587d5034625cc4f589b301a22ce482c86490c1a01ac5314d31834629a469887a921fd24ce43d87e712652f962b881a314da25cc4f589b314ca207453785bf0c2237042c4927d01ba1094837883300d60e9c3b0929c858329a41608a6f103a068c5368a610b7e29246d88d1706ce2f7c1ed931a8cff29247408a68858329244178a61058219fc5388be50aca222c33782bb037a2144317868a97cb068c5368a4914c21e04519867f14e23c8c249897313d626cc5358eb50e1e28147ae8065185224c42a88e19116618f462f8793832e214233fc87b0f2519be2b2888b17f226945f242c194c216ec2ef922f14921e045198d4714de068c5368a1b1b62036c2c4861114c602c45388fb1087618340288ddb077a0aec337867f0c0a13344c48d2725820b026edc84f10a21e5c31790ed0dc21b7c8b28605045a11ec9654db194c248bc52487811466351c6b4c1a3103d351e50d81a314da27ac4d9881d1f0a29944f8c70901b616247d8850510f91e061138c2506ca3e320d1c1a31b61191e1b48646834719e453581a31032483233cc6790f021c74443800f105a206c86b837506d2286c7148a488cf317742f08a1b14be036c0d189711b61068e306878103461c7438b87250e46371433c91d3018f17844448fe903860dd44f8812f0d1a031c0d685390cc519e63c081a30e461c7430685d311122064537861114c6190c33c86831bb6159c2859268834718340d18a610ba62064537861114c62e7c414c6430ba6222498686868347068c75b85e11ad2286c02985910f022924683835101de206c41491d31a8e0bca75bc1a3206e2224416881b06e6474a0d1c7810bba2064537861114c6342453090370966286c40d81a321ae38a26b4c329034534262408d688f03206c7b68a491d6e34245338781103229bc8e98681227d1e061b48819013a1e027b6c17514c629941948a670ad63aee34790069d6f05d46848eb714cd35763fa8a489a1305d45318a6714ca342480586111d76286c4398d5d146631dc4c88a6a9d77319c75d4d0994be299468485bd1d773e5c5304d0982ea298c40c8a6f0c22342452f4eb794c629943478a711d6e297c378804314c2176c40c8a6f227e003c86b8b349d6f264489f91928d97204c36583389bff07a47bc8fa096a7070c1b38418926741245d7903922711e4e6de9049175e3aec4314789a11e286a3a2c7451bfd069e06e81a68e0724cc68d41ed8e061d7c0f68e6e8f0344fc53746ab8ad617c42f790710282021426b403d85ee159439c878d101e1dc43c08789173a1e4c61c81c10a8e399c20b82d700790e3e1b891e281a329bc5368a1b06b2164494589eb1366317c31e863b00422b641e48b53207500862c8928b14da286c4b989eb136600841c78a64804315a42df84bf1a822bec62f863b0c7a1d9c4198835052a008406885851d461aaa010c3590b7e15a42c58021088a06d446788d311663acc7a544bf8c36434a1c7ca6d14360d642c8928b065225cc4f589b3103a29bc6838d41247e317c1d383a90c7a18ec57d901085830e3c89c81bd03624b2c21b82c0871f14f4160c6010c1a323a15dc1a314da3c8c1608a6f13d626cc5e68a0505750b060d18a6d032e18f462f42bb877a0ad416081a3067618cc531862f0562207c0d18a6d14de3504524897313d60e3c5358f5d00ca24c44a5875914d20aec306883718ce0e6c7b68a1a8577450442486050db2254c15d92cb097e069469387d092971f743f0870d0aa10e3e524869b034629b45378d410b2225cc4f587d5162a01944a58eb70c1a18145348e1f05760e3c68b89569d6f35043b488329a83186493e850710652c561438a691c3e034c15d484592e627ac7388e7511c6085c68c482b9a82049457e472994924c44824886310be0fc43db913883472064537881b14922114306861114c605d486d81a306d2222406391d30bba3ada063c88902ea17847f48eb9038619146e281310d1a20ac06341a394922064537861114c605d486d860d110a1c740d1836f0bc220b20d1c71d110a206c02891d31f5e17742b2872908fe1a0c5fc81a322712116422881914de1644917881b14ca2c546518a6a962b29944c88b1514bd3f6e31785ad22513f2e38d8e3184a23092035c06b20d50a4e222844b1f3625cc4f589b31c620a64149831f2132475a7e4c35d0e1239643548e3105323c6a7dec315102d3e6e18080d506453de640888150d653d7e1ae81ef191a323c409802b1fe9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc06d8a1b0d7e29840588a710c3205c4536897313d626cc5248d0706a63c8c7bf900f15b2314c57d46bf802a4c4c321908f0baa18145cf92530b5e0694261853d2272377c982800d0f7e456233fca6f0c22298c0588a710c3218340d1881f02e229b400a897313d626cc33f8a491a0e1afc1a983a711362bec46a8ff906463dfc8078ad90a423c8c53093130c8618143ae8cbd224e070c2ea80750d0e1a1444585668ebb005450881e1034629b452f85c9173e175450d8bf514661b24360800d14d119fe33f8a6f0c22298c0588a710c3218340d1881f0d3605c4536801514be17244b989eb136620d41d388ab1852226c46a8ff90f1228cc6488bf51c7a286c2c5875d087a1b0c44a83011162205a3c4c01514be068c53683650d9238c4533878906860d144f6822301ca29a4616800d0db2254c530910922711e2605786d914d11d765338a6f0c22298c0588a71034629b400a8a5f0b9227ac4d9908f14c237447918ccd0c7a039445987a5129919fe537861114c6068c40f8a6d002a297c2e48759106219fc2b783010b160c94190843b03c20d7439fc6c10e5328cc364c71b017919fe534875914de1844531860d12a620c430c8171002a297c4b989eb136619fc21e857d0d7e1b2439488ab112a0bfc40b81cd06491ca63ac82870ec60a5c0698a6b064e3f94883834d0ea622d489b83448d9305c40d18a6d12e627ac4d98a1b1f0a48fc84c802e8d7f068c5368a491a0e4b5233fc1a314da005452f85c9169e162c50d8815245e423c1908353149112f62318c8882e305c4532881d140a29ba0b8c1a314da005452f85c9089605c406e835305f6427c2c741718346005452f844b01ba29b42e48a490b16163c2b5922f02e2298c7cc8788861f170c53042c186a60bec7bf42bb86ce336a149c7a904533df41c18cd881a31c8488e40af87b60f7489c403d946627645244015815e005401e8a670e3e29ac3938a330e32299437581a314da25cc4f589b321ae0d7440f8f79105e3d7c6e38a1b1d1e2922057c015007a299c38f8a6b0e4e28cc38c8a650dd6068c536897313d626cc530922f0b7e435c1ae8ded1ebe21f440f8a69143603344178dc714920d9c68b85df038626640958045097a46a4730403d802a02bc519873914d61ccc53281a30d8602f453180d114e22eb401e8a6114de15c439440d1802a1ce4535873303461b0c05e8a6323721d743cc8a6108c621343178da6815f005437581a314da0d74068872b14ca3274347823921ae1aa428386c3017a298c0578329058229c477d896d12e627ac4d982290662205417f8301088a225435f89290c72214426b8dfa8453068c00a80d10e5608a2068c0af002a068c53682390d8602f453184930e7e207453786110ad6323c9468a1b0bbe34c45b38af2815f005437581a314da0d7436180bd14c6124c5248d07041e2c445878197015e29ac6e38c7717ca337c5308bad14e102be0d18a6d06ba1bac5248d071622083c5878197047226cc3ea872b14ca435c347915323ee34644b682450a620b9201ec1a3002a1b0c05e8a630ad62074532868f189619fa010c841007900563eb8a71002a29840688a67034629b44b989eb13660084537881d14ca48bc34786ef0b7e3a5440b80af057627c464e81ef0d52111422686bf10fa18f406e8bd105250aee0d18a6d01a2299c3eb8a71004229bc40e8a65002a29840578125245e1a3c2df881706020bfc6258a491d2a124c519830f108a0aec63585df14350c3e0d18a6d12e626cc0d981c31436036c6538121088a259215dc3651106429c15d913921ee0f74345855f12810aee2ac8ae70d161e343178bd114d502be0108a6f034629b400a8a6101a2299c40e8a650d1e48bc6258883149216fc40b87d714e23e141ae830f0bbe345c0e18a330b16429c21d8ae1015d0086502849301a2299c00a87d715e62984445922f14e220bc01081a314da16fc428884d0b420aec3648dc080430344533801514c21f5c538882f09262bcc5a3888b245e068c5368e950aca25cc4f589b30c5e18cc31e8a631ce222cc56c890f1672286c0108c8f1a820f343068c29109e30e41438a690f2e48025a3c7a5109e0f2444582ba95e729c453081a314da25cc4f589b314d61bd43cc8e9517a218f47ae8a051d6a30d23ebc01514c2124c0588a630fae29945f2881d149229bc308887b16024a323ebc01514c202c4531857101a2299c34d868f189619fc53782c114d61ca6868868f102e2e3c1888834858321dc3944015802a0b0419485d101a2299c5d68a710fae20746838a6f15e63dfc66f888b168d337e502832914ce25cc4f589b314d63d1c3cc8cb31eba3ad44278afb10862e1441387e3041e22a25a3c01505821f5c0d18a6d0ba215945a385b316721a2c0728a1b0366337a5a3c64b0c9e44e45968a6895e7068c53686f50dfa29ac519888b0aca0bdc40787590f0620cc0e0860d1ee12b360e1888b06091f5e00a83290ba203445338a650d1e341c5668a6f0fae344c5314acd81a2299c5d68a650ba244fc445856515e629a47f281bd168d00562e881a314da00541a68d5d1f09005652485d101a2299c0d18a6d13d626cc6988a1b002a299434786ef159a29bc3eb888314c6036c2e6856b191e205c3068613060223943038759207a0c9a566ca49002a2b32579c5651116) (q (ReplayFast.packedGroup 6 0x59c087834b044e28fc693834502720da402a85ff14d1059e09c86e707161224231837d1b863a34009834b06860ac40728965020e0d34375871d0e42289c55d8a3f0b9e011c7f784a9023e3b8c2818ba302cd04e6373838b0912118c1be8dc302723a34009834b06860ac40728965020e0d34375871d0e42289c55d8a3f0b9e011c7f784a91722214408f8503031e059e0b3890e82731b9c087834506d22aec373810f0696089c51f837d040a345c09c46e7a3560e2a371c64b0c9e004a23fd06f15310dfe6239203021a0dfa1c5c12d188e0df46e1882f07160394083810d144e480c4ba86e90dd61c7451f8801040a0cfc1a08abb008e173c125811f05b606cc44584188717370c3ac85b9071616d209cca270272334a1c5c64f0c9619b49618012825b370c4d2838b1516043c32785b91b861ec455f89a507162a2c08787970dba04b21c5cdc308fe26941be90db092637141c581030bc20dbc0dd812e896f370c38e882f0d0240dc400925088ff370c3d88abf0b2226943cb837d0926213c72d884d077a2a64317923b14d211fc390822720020d9402982f288ff015451f438b947e289c0088aa486ff1b8c117895486fb370c53d837d0f660dfa1beca7b096e370c1be847b07163ebc23f80508717370c23d871f0aaa2aec1c58a271b8611ec38f86e7151615942ef84c9087649f430692b28717370c23d86e7151612dc08b8051130a10ec7d8437d9b8629ec38f838b133226941be80129333266441784b7100228fc55289c914d126666e1871f188a0f9c2ff447f910a0dbc75c438b94f6370c2b2871f0eb20e2c445880487170e2c6e187970f621b740968abe87171b9c54584b71b861c7c3ac899908c611fc23d8af3144e01445898abb17c217742b2888520620e2c7db4b1381ca171c5d44af3820617ec45a49998dce12dc6e1871f1332040c02886df0f622afc0728a8b1b863ebc4c28abb24ee302c21d927d1fa618349818a989333370c4d28ddc8dcf370c38f8481188a1b9c08789988dcf12042e885b4896f370c3ac8365044e454438f8d2b16ea06ac00989a505920bb437384b710112ba654c8ae18c2215ac2c3844b154927e6810912284eb21e413a49f58cb2195400949f1900e36b43e9496d91162694844896c93db0f8c8d14999934a480c086496d934a004c177880692cb121c244810f0bf604324a9c36b13e925362da85af020a32fa01fc487091200fa4a4c9a51011243e5528767257d1376445855d2452191478084dd121d24ce4458ec31e02243e03c9209187121f64158aa490cb177c7b8482b8ece280c4158aae908b18f463a4801947e20049138759069e0d7452a8abb110e211438e8d17134a201487686df0a6e004a422cabd1002489c51f835d15760d3c52a899114f6371463c8175153235543088aa508962c4c545484387b60f740094801944e0d6c51f47d785ea01e23c4d04910c91d7643c87b112c105660ac81a50031056698281a502b11cfe43d8c128e5312242d746d9837a42d235fd1f908eb4d1c8244465985202ac221c1f10d590a665e387a320ad02be77d8e20807b3e341a14015834629b44b989eb1366005452f85c902e202bc40e8a650e0e112c0248587194e162c06a8155088626cc4f58973002a297c0d18a6d0b9205c4057881d14ca1c1c22580490b0e329c2c580d502aa20bc0f88c110d5a29a4347875f0532299c5358fc9184e00f2221cc291fce3ef4354415580c6142428084431cb2433a024c44b0e0e172440886a9184207bc0f881e91c7a227c61485090a06163c25580db009102be5378171034629b400a8a5f0b9225cc4f589b3103e11940578a491a0e0d4c739883710660e9c3ac86bf0db227f42c38817115630a4457843d11862254463894908ea074c34b8a69066a0ce4533819701f205043948a710162055453184d510011ca679188428db329bc0d1881f08ca02bc5248a6d002a297c2e488330eb21afc50d8837074e39cc2b5856d245e298c36c876114d629a432185d5173e16bc0828ae9086e441c4ce46d9943605c44b989eb136622ac44a81c50c8617545cf85af254e267235fc171034629b400a8a5f0b9227ac4d980db1c52163c835858903c210ec2238a630d82390439440af88ca068c40f8a6f02e229b400a8a5f0b9225cc4f589b31ce620cc3ac80af14363e1406d85890b1e41ac40a856d0876111c5318c8d03c23b2439f40af815e298433fc5d51a6102be0d18a6d002a297c2e48a6f08ca0d9c68b88330eb220dc1d38e7302e225cc4f589b30ad2312462689fd062610f44558c29176622544638c0d0d2e299c534893314e23c8c26b8dc914c636a4057931b227111960d1881f14de05c4536801514be17244b989eb13661834308861914c602c4538867f019a036c06a857f14361afc530875d06521b6441a83a711561e240e18367118637142328127112a03940e28c5f116a29a431789f88db31d7419481a3103e1834537861114c619fc06d8a1b0d7e29842bf80d5016229c430c817114da005452f85c912e627ac4d987590fae22ac4618465112a071453486d912a622d4422446588ca3cd487280f6908b1d644228d172271211691e873106964b0497b47d78eb202c453882870ec629ac5348b150db2254c3d780d31c2a1d4c8ac82cd116a0d2a3aec1a3103e1834537861114c6) (ReplayFast.packedGroup 6 0x370c17b8abf1116208426e800b1a06262c3ac8e7b109e21443cb8aa51406417c91c80bd0aba2a64009863907aa49ec057406d885a06f46e182f7157e0e9444584dd0016340c4c584bd0aca157453d8053002627e473d829914062a94036839b0752104c415836505822952036c00b1a062afc26e82991cf620844c58dc30a5a02f454c8e2109ea01b2296c2f70eb242ac130826503c20d9485e44f5957e13744c58e2107960f1c52a8a6906ca4302278c6171b0913760058aae897b370c17b83a5144e222c410800b0eb2203c05e873914f6173c574442d9b860bdc445842d096f105c20c8365096e295225ccfd90d1112de1d28a2707360bec819442d877a370c17b8abf074a289c44588210016340c4c58759109e2e443cb905f247202f42ae8a03155e2a64421857714a90e96216862f1b861d6425b8a99074a15942ef86bf157e058e2b58611031e2134428833b1e7a17bc0c9852d02c6243a25bc62f1b86222c410800b0eb202c405e86490c8a2afc00982ef17b6201a216c1c31b86222c410800b0eb22ce41d280b1157e02f4216807705ea27c44038d430f2e0b5c5348b53261510b61d280b1157e29ec2e4800b1316370c90486890d0e158c2ea8079151647c4552815f0ad23c8c422882a874b29ec2e48ae8870f15ac64741cf8ae2205a018c44b13220dd42b587371b8a3f44066858c80170e1c0188a551b86073c3d88abf0f2e002c55d8ae51046068a1c3c03114aa370c0e787b1157e26940c48797031e2a64426884f0c6e0f2437341cf80162aec6e1888700162aec0e781a31b861c743ac88050aca208c53d8a99070e289c2e59096870f002c55d8dc306fb1c7481b41cf9b86002c55d871d039e40dc51341cf806229540b8c3511c6504e6824885e81531c1c255400b9b8604e43d88abf0152002c0188a55037a370c44587970312063c3ac8ae5109a213c534862f079204f4344868b101e18342dd82f5106e482454c906b0c6e05b4487413d837a222c3fb856316d504e60548189001620bc0188a550d86370c3ea87591116417c40288071002158c17a80791396280c09b8abf01e245741de83c314d2459c58f41378ca627b2096c3d71b3d02a60058dc30eb225b2005c82f006229540c78dc30e422004054813901622afc078813d001626940098521026e12e2005ca03027a18bc417803114aa370c3908801027202c455f80f100161b0c3ea8189025a0f0c91d8a68827b20bc0188a55027202c455f8dc30e42200405488510796213407886c30faa272c501813d002614844a7413d827202c455f803114aa370c3908dd314d2002c4108153172e4cfa09cc00b1b8602a409c8abf0f6221e43c44139827a02a409c801303122a646e1871f14f6063c19d884d02c6243c5d1853119122a920b1c0570c2e20dc0b185f30be210b429684d713963a9a09ec0a90272004c0c4882f1532002c6e18721100200c452a818f0c5e468c55f863701e212e209ccdc30f66148454c800b0e3e29ec054803114aa063c4458789157e04e419d88510796243c30b883702c617cc2f884d50ae23fc454541399b86157404c8a99006218bc3198a8b09863fc427a850f0d0616ec570400b9b861c8441788010152002c3ae8abf07ae269400983bd10a204dc0188a550d861f5450180f1025904de0188a551b861d64691863915162a6424484dc81e30bec807400b877a370c3908a3f105e2004054803114aa1b0c3ea8a690606272c501800b172a082c078915d157d03c65528767077a063c05883e31532004c29092bf074a04da005caa50ece262c53483bd14aa063c0c483f301622a6409e808506060e041c38b95066e20c41d281cf01e206642f985f1085a002a054c82f1b861c84400803114aa1b0c0c787d5056202a41de83d507c22afc5c88a6906063dfc4878057025902a66e18721104200c43ac8139157e02a454584b70c5e05c41be8a98897335fc487437d812e026c961856306fa130c6ef84f10b6619dc3004171896e04e455f82b11b861c844108031031e1d6431b8639121e185c1be8837074a05c225bcdc30e4204e455f8821006229543ac8dd3002a0df6177888b2586158c6a1916703860de488641399b860bbc3da882f0e4220040188759016221e48d1875d268e2a6425c86731516105c2b8839b1a0e205c78d8aa4825b272c8ae40a99b861c84158871f14f628fc0188a55031e1d6469192c30ac635fc487863b1b86222c1778dd3109a3bc45138a690386350a018cdc30eb20df40968031151604e455f84b71576170c05481890c7a214442281970ae2169c54c846309ba3c5c00940a98152370c1be812d006225d451f8a8b02722afc194818f097a14f4373ca05121d14f641084690c762e4476b8055079a230c48544bd8e26170c0c780470716243c2348ba309510e2e1d480d7106e05ac5fa40a9905e1d646e1837d025a00c44ba8801147e2a2c09c8abf056212dc55d838b067618bc3198a99097a289c68b801312da13742ae853d015224ca25ec5c30ad212fa25bc37d092612da1c5ca8b0e26170c19d863315320ac403e818f1b861f544c58aa50ece2bec468892f036a420c1c58a27008e2fda1c5cdc30eb2345c00984bd09b9063e3b28aa482cf150c29e8600827304b483e8dc2806304b43738139157e21a419480311dd104e61c584870dce))) (q (q (ReplayFast.packedGroup 6 0x22d41a247678ece02c440d8ac906be28bc92d87c70d9248243e1929a8ecf02c43b347c786da291c1ae8ac88f8710ec30680b1211e49f454947b58e2a02f2373ce1f2506004c1eb8d9925a51a761ae8e730e1207bc7d188331ef21b9c34e479d8e4202f20a4c1490372054c1eb8d9903611d9e0068abe8ebb1a4c7f6474391ba07ca05fc0bf10791b9e40a82ff1f86161a296c1ef0e1e0d7482d852d05223f9c8eb46dba6364c541a2416982d205b409046af996a29c2154c2a9030201e2214cf9d0eb610a233cce5b151510062d18a9b08022a32337c55f08ae134a330c823196a068a1b6c661158a19bc40d871d06da40dc482466f956e0db4523881b155a055c59546619d7e24743ad8661202a068a330c75b10462da232fc1051abd131e0de8b6a86db131c39a881906da2b2a263c5dd206e191c26346518e4617742b28991103619c4028866f08f6134c5fd92b2898f28bc52e8a47103623fc55642a5a06e0dd40e18419082a47ec1528079030a06043468fd1098e37121f3c39107ce0f94009445f8bba134c26884331036117a076c0ed01d22b6a2f9ca9119462a1a2f8c87510c243ac42f45ef9572206455e85ef0c222a6441181a31036489c80a45ef90322af440d92968b4f4a9455a45998f521d4a2bbc7af0ea506de34d8deb0dde06dc55b453d874e3d5c7d443a587be0d9c0e18b53082a0a9483942b790f60e92147c7db0fca0a3c15b88a88a5b1d7c57644f5978617642408f0d0e3204142d78547238d11d6824816287ff184454c406f903601ba1f8c61711550a2e32685af07fe450a0d0c79d1f8101be1f8806f051621cc23a87b10f8e1f1429690490342004a23ac06f201611d4824885d0f860b4400584f488eb402c1f8806f051621cc43182d708ea068400987c10a76002c341860d259a32bc0d141a1813206821f8c06f07e241243e187c705a21ee442e88192016489c27ac4f5106914c63088a4e89eb0e6c1d0839103450fc6037887305163184058881910c640e460082d700261564573868322320704028862d0a32132a1c5ce911c25075616b92a280df21cc4b081a300de02c4424838b07e220647cb900b10c2217c74883a1077a18bc27a868f138e261c4ff8a9723fa075227ac849085b3a4440b43f190e62584683842d05fa068a1c5c38b07e113768ea90c91b42004a1f8d12f10e6217c8248dbd14a90e2e1c5912f10e6218442f90eb0e4a28fa1c5c34f103201bc897838b0346272455e406f80de1abc552406f87b20f841ef83e31a0e4124009806f09ba1f141f88e1289bb0f848248f8a88eb0f841f18013209221cc88b442d90e60fa4506905310c22e6c1b786532092194416884f487e302c48b843ef889628d2145c475085a21cc14583ef07e213068248baf00250a2e23a912f051610b452a853109ba0d44260453188ea44bc5a044dd88ea44bc2f08a268983341c1de8b1688eb21242e98e910bba17842dd847514e6287c06d8e8710362ff223ac42d07be206c2e988491d2217742f0847514ee2a8c5288fb9144511d62ee85e11702174c4248e911d760a2e2e9828b151617741c585d3085a0a2c2f088491d220fa42988aae885b174c2ee85e10b7621cc357847509ba0e2c430842d10c61304824865105a213d4431862f10923a441f544f5a5fa451a26ec6af0bba02c47ef882f0a5a13d48fe8fd710361372298ca7b144e3ee452a452d90e60e9227aca7b10362a940058d1489bb137441c44b781b6288223ac6af168110b643988711bc90e968b58de4871721cc8fa86db20910c2e0838c791786371215fc59d0345058e8f5886280d7184403541518c1a1a12036c64f1dfd00c636982bf0d9d002e0368abb001605d454c86111b8600c455f8151196a19e20a8c88710e241249664031909201b455d8dc3006205440b1403180da2aec552800b02ea2a643088dc3132200c453d4163947e01b455d8aa50016370c4438759144e01440088a7b0e6a15945f085dd21c220146f987d2815f197c330406d9b861d6403680af0aca11d43ac8dc30016222c057856500da18bc4108163157d02be03683a5144e370c53d85cf061602bc17b806d0c5e29ec1d28a270b9e0c2c55f8851077a21343cb80af1b86222c3ac92390ce612da185c62f09ba02c43268a99192e2a2a036c06d01622a641d2818f9d12289a06cc88b05ee12f2036cdc31116208426e800b1a061d6455f806d147e417473d8299015e29ec2b280d905ea3c044078797017a213442786d1164e2a641c5820d031e015c30b8f63179903666e1806d015e29ec2b2800b20ba340c55f84dd05320e94513888b10421d642e680d9031e0e2c0b1c84d02c60c2a1c5c8210eb2066c31c884f06172a643cb80bd1009063e0058d0309ba39ec4c5887c81b3057c03c80d9097e15a48358a8b153217442cc40af8016417441788011a062afc26e82991cf628fc1d28a271b86222c410898b031e1d6424985cf008e1d0c05782db05ea0bbc6b9824b038e083c106838b100a1e5c426884f16ca1b3c0cd890f00ae302445e8bcd06162c8a1c5c2970a96158c2ae8e5d00f2004c351815f03124af2057c3a5144e173c0058d03157e137414c8dc31116063c3ac880713e21e5c158884d109e066c1c5890e80db370c44584dd0eb20bdc21681bd00da12f481080ae897b159488a40af877a) (ReplayFast.packedGroup 6 0x20dc3ac8509052e01a454e861715763c1c7f281ef10160bdc52140bd829240540b880698eb21ed405e8da90015017e2ae809911160a340f0814907420dec02f9015106e1d643068dad100a0bd43d685470a8215140058c390d8201e422a84571b6a05c43018069260a16e20b8c3a1105e0bf48198cd080bf1574445828d03c205241d0882f05fa0dec51580db1da205c41908a4314b20d3417b826704be203c02982270eb2217441c834113522c3402f45b1824e04ac2ef8dc4878f070c1e28cda803f0bdc421841910ba06f406c801f00a60bb21e2c55d1b5a20346d78ff70fd10a3617e83a1064a009415c8113202a20dc284816f078a1a6c78382fd07420c9441b816f202a33244348149051a3bd41c28193016a18449628143119623ec1e38ac9078601541b143c785fa0e8477a92c5077a0a1c1e283c7199221a4417835d01fe1cb42d585b1145e289c6688e1f165a034c00f45b1877a168a2d5c35d01fe2b3496d45a385ee16064458b52878b0bf41d08325106e15fc17e8817202a002c1d08325106e05bc28483c7004a332415c88690292044c2c08aa913862ab4783835d15ea0a3477a80ff13b20e1455180b50d2e1a5444b8899119a23bc83783c48b030e8441b816f202a1424012811305fa3e8c7d0889b115e23344778edf0c22168a1e3c2fd07420c9401282b90226273c80a88370a1205bc1e38aa70b0230a42bf80d50b550f1e15c83a119920524560835f14520d4c52b82fd064a21a441b89cf06f64aac56280cd004a0d345ac81c319261b242bf80d5151a205c8f18a7d0f022ac490c86970d2a320c45388910c7a383a15cc11302920f1c4c988690faa16c445d88c7140a2b2477583a1106e405417e800305720c942bf80d50b46205c1e28380878f3bac1e342b9804e40543ad83a1106e14247ae811305fa226c4578167119a2374477881703e60ae40608872878f0f1c01390150eb60e8441b85091eba044c17e8a050b6222bc46388bb11ba0ae42d1832106ba07cc002887383924bc22d1ca05074220dc80a82fd0afe035440b81430326168a1e3c3a110d220dc80a85091eba044c17e8cc9064a0d341ae802502de03fc44d88af11562334477857f01aa205c2d183bd078a276c92d8d2b1bde2ada1e2c3c5078e339492145a39e4a48d42d18ce48bc70e8441b8617202a142408982fd0bc621ca43aced91e490ae61d082fd0702436415c8ed890e7059c40b47c190f642e43e048718c9a21ec834887290d321a443887c190f6200481c87c1002521ce43d90b72072004a438c3a108ff02c423f4869874202c423f887b2171218e43d834d06ba0d7c07f886320920f8417584190386289c85992da90c70d4c43d80b117da41bc527485f830a14ec344485d882647ec0be483d8d1e2a1a415c9d313262b6a332c805100e1b8436f855d0aca256433282309003218442f83e1209104e643b81388bd31cb417b836504cd178e2f58e35039243622d5cfe7102d16067d18763154d059e14b91a50bd105260a48581074201bc8378aa08293206c2c083a101620db40ba87250cb605244008aac829302c41b6811122b61c940a48ffd0f52393c52e8167141246cc5178f19207e178c27685aa90034b2456247f7a15e28c41a88a168b47020c0a142298f5208a43a94581911216040ba811307420bf43fb881b10024b242d19037105a16ec2ee85d31056259c4d380171452287450f86810ad2313450b89fd0b16205c30d870b1cb203547ee482b8fee222417e83a10b4620b42e985dd0b76206c06d81711da220ac598868114ad20ae7878e871469168e38e87250b463b4452048018b0205d43fb83071112206c1d082fd206e20b451185dd02e24b14768805314a2078463f8a3a8fef0e8417e834d06e60dd419087f701b639b23fbc3a105fa0c844e48e368b03160477587f7206e206c38e8a9525922a6a3fbc3a105fa28840b88ed1149e436c51c45818b023bac7724581874216048378a968b030e8417e8f9d0d1e205c6aa856b1536160409a911e8b0307bc379858106491f4e4758ede827340e47f290b902711d9e390905e8cc30d741a9835f13c6279c4ef82f707be2d4a089ccb50c2227dc3308a0b02ea1d9c06680db13be3af42f0811313c627241a6834f13ce3f449a0864682271cdc96481128ecf05d403f807d00f6016c02b805907420bf419083250ece277c40d92bd03de07d44f1476782ea0d6c0b889e321b6279a330c61113ee0e8417e903313be19842b4857f13e60c84847869f86a6279a330c66113c60bf41d086112066277c80a8759104227dc40b876701aa0c84192835303c21a7c4f389fb211e1b244f986c10b7e39323b3c2fd102e405403e807b00ae1d9c46588eb0286339486c476785fa205c4f1899f12be01641d088db0bd233241a989e70ece225434b8fa10d5d1d9e34886950d5f27ec7e589fe8bd31a7c2f446618c2202dc80a882100fa01ec02b83a105fa0d7402a83211e4a48d406a857f0286205c46688ed19c9108e2118e7684e70bbc44581c319b610647fb91b48293183405888190cc22b2a096d0db02e90036058800d145e297417d87670c1a207440d8acb15924824819839b074229c44198c8d025a2afc3ac81e11b5209cc009400d81622074565860d24121abc1d68abf029200346d487c399de004a071c0e30036)) (q (ReplayFast.packedGroup 6 0x92c4f589e7040a0fa41a5887922f24b320ffca1300f601f402c807f00ae016c0ec8e2d072a282c37e80a5014e147450781ff0102081410789eb1406279c1f487e30fca0d2c3cb87590ea61d44846827f0a7e40622c0c07b00fa016403f805700b6076471686fd1d0607bc73c451d942601ec03e805900fe015c02d81d91c5a0e5450586fd014a029c43787e306da1e5c83c89e6872b0e5440c8a0e895b1e643f1445581b6318a1cac3951942281a1cac07b00fa016403f805700b60764716823910364af4379839513de26444ef835b1d590e5603d807d00b201fc02b805b03b23c54716436d80f601f402c807f00ae016c0ec8e2d014a02841a792f483b301fc03e807b00b6015c02c81d9257d0c1673581fc8557028405183610241090e077811e84070e4413f8d3d22aa03840a98adf0026146c6d441d988aa283c052807f00fa01ec02d8057014e01640ec8a0704062d2495e420383b2281c182881b14161c3c0ff820506da1b820ffc0a501420d7470141d983b20c143d48243040607fc4fd876f0d82449472783950ea22b5c0ee850d095a44cc40486e705ea0a0a123cd9d02b1080e0ec830500fe01f403d805b00ae016410187a90ede1b047278ad7095a1472121c05900b601ec03e807f00ae178c101d2bd03ff07fc10281ef014a0284121824706ba0d6c3858a0b13be26444f741ff860a3df20ecc23900fe01f403d805b00ae01644de8581257a07fc10181d9055617ac2cc8a068bd711545078305014a029c3ad87050dc21e5c3ef4581847226f42c08a070bc71dbc2cc458183c2160440d8a0a8b030d743878e8288ab39e422a85539032282a22ac455140e1c1434d8e3a88ab0c1444083838f521dc43a98751100e20141c182c50a6a142c0098b6300f2211c0bc8b1905250c1603f807d00f6016c02b80590dd60c1495e84551c76282a2a2c44b1a1d1156375871d0e46206450389ef141e1d6c1f8c44b1cb10db63cb8f8686c7043c8d44305860a1c54503871714161bac05280a106ba092c1028d3f1f0d0d0637491a9068d0c1638c89ef0e2e1bac2318a0b0b920b8e05080a709510a364e08c4e8513213c426819b03ea0a2456c89f71cb627ca144c9bf1cb626ea0fac63b0c6e2a120f4cf6505c506de0db8701158907263ee8d1b1ea105c60de867d1fca48e20a1c08114e104fe13f83d50721044e08e818b024103061788078817b02f4259836c817b206c1b680bd0e4a03041b68e910ba6196a060ca83018228bc2e581571edd03061b681f5017b2ab45418ab702262a4c2e980bd0181044e0ab836d02261cdc7d88a2e82272adc5418aad01832b14632891c817b003c1b640838ba23422040c14910d201a4564808107420bf43e38321051a291c72490b1004e0ae408990150aa620da040c869057201a456282f701020524564828d02260bf444580bd069a0d7c92d8a2f0b46210c1de83c71e4a48d43ce81c905122a8409f8082817b21a403483a105fa0c8405e8869057201a456280c1155a1cb41d0828d03c20bf419081431506033444582f7010208e4013811303860dc456683c704be0ef45d28f2503560724144812b03e616ec2ea88dd1d2227f445740c190d201a41d0828d03c2052415c8ac505fa0c8406080b511160bdc040811303e207a40418e33145e0dc456683c704be0ef44218205066a29720a1c2f70e723cfc05e40c187420bf41908869057201a45628381077a2b3405ec0db145d020e11c89db004e1bac3ce872d0e721c845508aad15062adc4468dd9187e2bc2040c869057201a4562814915920e8417e883702ca35ec1c0835f24b60ef42d18a2e80d30ae4034801f051a009c08983a1202a20dc14b8509010202f479281c91e5e40541d088370a120a3414b8027022622ac0a489d305fa059c2f18083102d02f61468027202a0e8441b8509052e044c00f80690102226c47e8149022e0bf41e1805502ce0d8c1a0408182920ae456083a1105e0bf41bd815f02ca35ec1c0834d1116070c1de8fd480d3007c1d082fd106e01a404081651af605c41c080ff077a0bdc2c085aa81070a3480a8297074220dc2848113004e22bc477889b119a0bf476f80c10286020c0c9887481030a340139015074220dc28482970226226c4668c2900d2007c17e888b038605c40b383f1102e03fc18283bd1e4a48d40e480c10bd6050c0408e3c80d340541d088370a12007c14680270572044c17e89cf000602f454d8a0507e2059c18d881725ae423c919401f857205241d082fd003e2b0402fd0331451007e0a483a105fa11545158ed102921154515806900be20bc1bd8a43003e29641a88544803f222c1b2801e8a8b11540a48e3314551156034805f074220bc1bd883702e211546bd83f088ab222c1a692db003e03fa1f8c2fd02260a3401383a1106e40542848167068346bc40b4171851a405414b83a1106e142401382b902260d02034c28d004e0ae408983a100d2405441b8509052e05c41a0d0b106ba35ec783417182924a7c4d38a17017a1e7451040bd851a405414b83a1106e142401381130bc60fc2034c6eb051a009c0a4811307420bf44e98a2b00d22a747a18a430e5a1ce43908aa914fe2acc0f881e91bb21a3c40b8c3f1c6a38443e940698f6a1e746a58aa880bf222c2ae805f017a052404c828d004e0ae408983a1202a) (ReplayFast.packedGroup 6 0x278c050807f00fa01ec02d8057014e01642e480a913f61c6c8e2846309521c34330431d8aba004a155c38113de172403d807d00b201fc02b805b1c5a0e5450384ad05560ef426c42ab823e279c1ca8a070556284c23a89eb06060c744f9864d070227bc37d80a7014207fc254846319ee0cda155c395140e07644f1807f00fa01ec02d805700b2222c26c83bd1406213c3cb905f0ede0aac95e44d983fe02840ec89e301462b342cc44ad80f601f402c807f00ae016c7168395140e0e044f781d913c61cb428e4395870227bc18e89f3072a284c4388a02863b0e044f785c30b2207644f180a100fe01f403d805b00ae029c02c831d257a1c1c26c84a908c61b943908a071a7e1b3218ec38113de170c2c880a100fe01f403d805b00ae029c02c831d095a12a437d870d13fe19863308a06895b07644f1846308da47144ff42ab85560e0603f807d00f6016c02b8059257e12b4503869f0f2e1b344fd86af03b2278c1c089ff0e4e1eec5098b450dca27cc23186c88d9b1c047c346c9903a283c72f863300d227dc75889ea8d5f1a7c0ec89e3070227fc3938a030f7e2f7a34fc1d913c60e048e789fe8cc33df495f465b8e72159468590490f1a036417b87b7002606f436c8ff70d1111d643b89a11a1a1edc23a45ed8f2e25821c0c0a5014e0e044f584ad140e1bd43f187970f32284c2f5c3d9209d15164ef85cd1e5112b60ec89e308a2277c2e689df03fe02840518f2888a30bdc22843818a8a029403f807d00f6016c02b80a700b20e0440e92bd0dde12b450387e30f2e1e644008a12895b0e040ec802113c50e06440886f140e0e04509402180420362252c78716c511461b88f38870302940538380872b029405386fb09590e063cc86f50fc5094604880788487047c4f381ff0142028c12141e786e23bda08fc39503fe02840518599072a079c4f9811f03b2278c08189ef08a227fc569871b08c6094417185a30702281a228c6fb08da0b8a081c1c306ca177c3998b4b009e369490381030cde01e40c08183182a004c2ac8df31d390e5610481e780f601f402c807f00ae016c08f81d913c60d942338e2d03ce0e540ec89e303fe0284051834522920394888439580f601f402c807f00ae016c08f81d913c60d942338e2d072a079e08f81d913c60ef41ef884314262d74503872d05ee222c6d6876f1405047e08f81e704120e560ec89e3229212920f3c11f00b2016c03d807d00fe015c95e83bd07a60f7c42189eb1426079c716868f16ba281c2ae8e09072a192c32289f30ae227da1cac5bb23f212920f3c84303b2278c05280a7044e46ec50383811f0e1f943cb8759165e280a08fc05900b601ec03e807f00ae4af40f38a1303fe07644f180a101460e541e9884313d6020450788830bd627fc8df80e5023e277c08381c313e63f4c4fb86210c8a114434488b50a7614dc62345eb87a627ac0408a0f11060ef40ec89e306ca2d7450382f70bd61e1c5ce8b631b6517ae0ec89e301b20aaa1cac1ff0bd60e5450345eb83b2278c05080a30b46166679489de8b030d9406483b117c5079e0ec89e310f6079c82492cd198227ac2a2c081141d147695e80a98142029c22580a8894b17344ef439587020e547c341ff8d3e07fc1af89de86db1cb45e041ff83fe07644f181c306da281c1c08f870f2e0e54509887b07be429c3c443958f2e07644f180a1014e1e644ff82270dd22ed42318727095227ba1c0c1d913c61c0437a86ae86db0d3441081d913c601fc03e807b00b6015c02c82f711162b3466d8661077a0f4c421839b142627ac1e382fd0e5a1c843ce92bd1c5a27dc3478e09070217b4428431d83b2278c375871b09b10aae4f787070a8908262df89f283ff07fc2e489ee83ff1a7c2df89f303b2278c2e689df009e31e20ecc39514160d740ec8395141627cc0ff89df0b8e036c15541d980f601f402c807f00ae016c0ec8e2d0412280c3cb80a501420e5450586fd0a3a0db4507824b041e279c10282391d5a02043b789eb07a637c43c2875123860d2c086827f09d2004a0ffc07b00fa016403f805700b6076471680a501420e5450586fd06da283c125820f13ce0d9c0ff89f3212602044f541ff83fe0e54505851d00f601f402c807f00ae016c0ec8e2d0dfa1294428862f0b220c72252c07b00fa016403f805700b6076471680a501420e5450586fd03fe092c10486cd041e279c10283bd1096477472f89f2841301ec03e805900fe015c02d81d91c5a0e5450586fd03fe1474426862f094a164410489df063b222c59c85bf09b1082603d807d00b201fc02b805b03b238b41ca8a0b0dfa07fc28e836d141e12941cf884d014a028412582091d061f544cf80a312be171c155811f0166167c44786cf128e1a3c3b4831d106912960ff807b00fa016403f805700b60764716839514161bf442783bd014a0284125820f13ce08144f991dd13be173403d807d00b201fc02b805b03b238b405280a1072a282c37e824b041e279c10280a3094a047a28ec1ff00f601f402c807f00ae016c0ec8e2d072a282c37e8a070f323e1a1b6c3950b02282a0ffc36d141e07fc5038a1310d601ec03e805900fe015c02d81d91c5a0e5450586fd047200cc40e8df71d590db60ff8a07142601ec03e805900fe015c02d81d91c5a0e5450586fd014a02841ae808106da)))) (q (q (ReplayFast.packedGroup 6 0x8060a489bb0412041c2ea8f7500da18bc0098b8d0e6107660ec8209029226ec100834d1086388a118c06d002507661048149137616ec0ec8231178a034c42689cb0f2e1e644e785650e563eca118c5c9136d076601c803b03b1080637e80d3007200d401d824b04022ee436a82db139e272c4e187970ede201c405872b136e152c2544209934e17341af8203806a00dc7c940d381a621ec4ed40d381a6274c100888b139d080601c803b0dea419a069c81b138601bc4ed888701a6273a0eec81d13ad05260a489bf0ae200dc01d81dd13a616a4319806f017905260a481ff93a6077601b803b114d076668c89c282931b0c0ba40d39f3a034a08fc5910b7a485a069c81913ad03462df8a4c816f015c62f80f31e46214419d832f1c5d02a62df85c914e5028e1408279029e0514271807880fb30f405188810ee202a442386210ee21ea43a888810152211c287881900fa0344521875314fe30f489986e9002207741668a2b0462345c76d84e90a6a22d4780917d19b102a603e87a90ee21d440688dc51032290c3a98a7f187a22041d88b63076e0ee466c84e309be142c40586e905de101c205801109160a0c0098a2b13ca041409340a391021dc405188470c4220643b888810146211c71f856b01520bec17e8a5914da46f489883d302f234f42c0815920fd02a65df8ab2814720641d88a6d16c6028c71f856b08622aca051c625071901f6440871f0705007e259801e80f706e487e8db8803f206c3408725206e01ec86d807d103202f405181a3003e4aec95740a381460dcc03e8725103640dc444882d0b76436c40c882301522a446c48fb1145902a620080a9150a18442f940a9815218446338ca3144502a68138c5c81470dcc03e8725103640dc02982f3040a01ec86d8819017a028c4118f31014a10043ad874d0c66409c5278d4f144102964a18a90814718bc1b9807d0e4a206c81b805305e60884444807b103202f48ad80a501461ef4247828c8147014c1798221002606f405487970dbe028c2458437138102a605b91fb015102de2b386890a2602a667c8414814b0bcc1109141014a1ef400981bd01a60bc420d914b04cd029636f927f25fe273203ec725049e206c8ad807d0912004c34080a4814f05240d140a5837a193c2e988892285028e10082830dba1d5c5bf87528143103403fc26504ce08848a5407d8e4a1b7c3de85d31a3d01ee39287bb0be1016e05791888047015c0118f4f0099016602b8023006a2bf202bc0a11416029402b817513ed015e0518a0f0c22015c0548c6713e5015e0518a0f00f601f402c807f00ae016c0528e2d0142282c0ec89e313be02dc5098737014e281a05bc0a100de282a054c0a1141602a40378a1281530284505807b00fa016403f805700b6029471681d913c6028c50785d31036003c95e8f9d140d029e7ce8ebc814b028c50780a1141602944fb8823029227aa052c0a513e6028c50781d913c6028450587250c22319c81b89de814b028450585d30146283c052860d0c2227dc5cf8823105102960508a0b03b2278c39280a7071e277c05289ee814f028481b8a0a814b0284505807f00fa01ec02d805700b2206c82192bc8147154c050c05900b601ec03e807f00ae028495e80a30e02281c37789ff0e0e27bc0ec89e3014a283c17b888b0cb61e3406c8a130f2e26943ac81bd0701029602c805b00f601f403f805701424af4051870713de1c0450381d913c6008643f80208147016402d807b00fa01fc02b92bf0146281c0ff805900b601ec03e807f00ae028495e80a9040a047c4f380a51c5a47dc3cb80a713d62ef45ca8a13077a37d2053c1ff0152081408f89e7072a016402d807b00fa01fc02b80a1257a02a410280a51c5a47dc3cb811f1be242fc11b40a58146281c0548205023e279c0ff80a513d62ef45ca8a13077a21e45bb40a583b2278c39082f716f61ea40548225097601e444581c1101a2dac18e40a380b2016c03d807d00fe015c05092bd014a029c36687e50f2e1d643ad8a03141e028c4ff80b703fe047c4f380a9040a284c5de89eb07621e5c3a884d50412090c42583930266080c4fb856b0bed090e0ff811f13ce02a41029210841302a4102811f13ce07fc1ca40b78152081408f89e703fe02dc1de8b9507b227aa05bc86d10c1028e02c805b00f601f403f805701424af436687970152047c36180a2814302a408f807f00fa01ec02d805700b202dc5038209014238b437a8a031f0e1e5c051cec50ea502860548205023e279c0ff81d913c6089411082fb014227bc19c80e5014616ec2e189f30e2216ca051c0b7140e02844f7870d03b2278c7c387970e36354417140a183fe02840518545023e279c0ec89e305f602a410281ff067203945a54209816e281c0548205023e279c0ff81d913c60294053875905f612b44ff84d90e1a27bc10487e106721e5c0728f0d13e6090c5a589de841302dc50384d90e1a27bc25689ff0b9a277c27a820889b31d6405b8a07014a029c3f244ad8eb202dc50380a5014e1bd43f24395877a48421c0c835183a213a05bc1d913c61cb40548205023e279c0ff80a101460bdc4458bc1016e2ef44f591672116151205bc1d913c6222c17b8a13016e196c40e89ef141e1724835906f0736422c06d89de855715746d7868281530aac1c089ef03b2) (q (ReplayFast.packedGroup 6 0x4609a809d1b8a29d451c881b152a3f940dd80108f9f1dcc2b18889026a28e440d8a9503de48e47f281bd196e10641ba8cec8ccb459c3b983d707aa0fdc7f284c6827f04d451c881b152a1f3c44b8a4f027e1d6464e8a970e3a40dc87c413f9532221c09f8664910f1f3c4428a991fca1ea41eb81bd152e105c16d88988ccb04d43e78897110a131c16d8899152e1c744438664913304d451c8897149e0d3c3e786f31036464454a44c7a47215742b184c70025225e3e78885048d1f3e44487cf048f0da45db83d3048e46f23e7c7cf077a225409a881b221d225644481c321451f3e40c8a9f026a28e440d8a9503de02f454d875b124e3e7454b88950f9e39bc53a489590322a7c09a881b152a02f454d8a4f11123e7454b8a850f96288481b81c306ea1c8c20a8dc507ae2292448c1351472206c54a86510e3a29d481b801180222882379c1351472206c54a870b0de629d43288a96911f1e7c2134887910e04d440d871d138a443a09ac819026a223c54b413580de02f454f881b152a3e7454d8891026a2a12448c891096629d2448c06f017a2a7c40d8a951f3a2a6c39b90551441223e00f8a98898b26f4873446b99d230c41ec84c50a7e150c2354217872a238410b488da0ca004a43ec9210729007604c8097091a007411b487580ca246a439c1af21d121b61108e1a90cf2f744d290ed002521963cc8f650fb921862d78489228517be2f78aba90bb07ac1d38c2690b728942e38a8890b3496455d483d84f2332a41cc00b106520ae85d834690534b6c18f480d9bee290c1a78a5886af204c1ab86b50be2360c1ca4809952e306c53a47e9895223323f0c83d15111f7e20c820307310b7616e8aa28fa710c417147bb871a0b8a0e4cb27155d02de8b38412806b00d405b4057806a015c0e447b580ae20aa0b3c05702cd1e7602b8f068d3b00d402b869c817f015c01a80be8a5b015c01a852c809300d402b804882ab00d402b815480d700d402b806a81db00d402b80ec851f015c147446580ae11923b6c03500ae40123b5c057006a351a0d0c03500ae06823b4c03500ae2f32015c03500ae00aa055c05701551d5e02b80351d911ad601a80570d69195e02b80350cad116602b803508b10a7601a805705391d3601a80571f85181e02b80350c0d00be02b802e8663015c19841e3806a015c0f1473180ae216a392c03500ae493a38bc03500ae31a2388c0351c151c1602b88a88de3015c3b646e780ae475a36ec05713011b6602b803511c90b9601a82e48d9b015c01a88bc8d9300d47f346b1806a015c72946af806a38d234fc0351d65198602b8e968cb700d402b8aee8c4b015c01a8ea08be700d45c245f1806a1ac22e9c0571a01166602b8e748b03015c7cf4553806a3a6a2a2c0351c7914ce02b8ec08a5300d4751451d806a015c7794513806a015c72044d980ae00d470b4441806a015c22044ad806a2262254c035112d122e01a889088cf00d444a4431806a223a213c03500ae2b621cac03500ae22da1c6c057006a22ca1c0c03500ae22721b9c03500ae22b2044c03500ae022219ec05711350cbe02b88ae80cb015c032431d80ae22aa179c05715f50b8e02b8c28858b00d429442a780ae389a146c035111909ce01a8057172506ee0dd88850bc204bc41687f1035a1a2a135c5df20e9099e02b80350b8611b46ab42498e7213220a5c7270295090e317864f0c964b7c428801304fe2bda02dc1c30bb2016c7b841b983720414095403990f2461c01c40bb80ae00d41818ae51ba60f0c70e900f1efe14cc7028089017623bc13542098416085451e4203858a1daa100c5bf151907763088a9a83b328dc3878a8c8293007489d411f88360a9c82840d390f61934343405b8aca47e413986e28077070c432403990ce004a01ac11f13a600d4104403786ca119a01ac0d3138e00dc4d581dd03fe26dc01a89c306e2119c01c4035823e274c2e480350076052201cc9af084e047c1a989d2806f00dc4d3805b03b100de01c811f13a61c4c4db870f139e034c4e3803700763aa48e041dd823e47c44e940699a2e26948c7405b823e0d744e94039823e274c8f8811f13a60d7401c89af049207644d390951366016c4ed806903b9076608f89d3006a00dc2e68f9280b7016c4d581d91376047c4e980d3138e0d7442c842680b707644dd811f13a6034c4e38035007619347b589b70b92016c375871b1d56270a02dc1d91376034c4e3864d1ed626dc08f89d300b6269c1af820080b717547b9805a8403047c4e985c9040507fe39384810bb225320ecc11f03fd05263838eaa823f05244dd80d3138e047c4db8723242e170481b89a6823f052408f89ba8293034c4e3888902921c941b985d3105905264d580d3138e446c4db881b13861c2c0a489a706b609220a4c0d3138e222488d89b71036270c39d85db135e05244d5834f0e1609220a4c725166d034e0ec80d3029226ec121820113861bc437989b71356175c630424383b239ec3478ee68403206c0ecc9d301a605244dd81d913b6090c133403980720802121c9cb0f56090a133c1d913b6273c37a81491376034c01c803700761b4c36a89cb10261e5c6828861135e093e1de833c848742dc016886083b307644d78353007207644d78201806e2c3a0ecc1d9029226ec104864b1ee9076610081d91355) (ReplayFast.packedGroup 6 0x25c472540d38baa070c069423586c2398a114ca2114c60d6437683c306063f8c3b641ed87c20f8c00983f71fee09d20dfc3e107c6004c43b87b7100105d606c8acd0bc9044617d8f4a814f0dc40df406f8aca44147b8401f85ee422a00bc88b0e5a0bdc980905e8023123c97f400b8022206c00b800b1b8a007c03788850bc240dc0e18375025e029c0889197035a106440191f882230dd40e18885111a2292053c5e103860dd40978fd1110a02642ae88a523f21a3429f854308c2060c21c89e5116901be00f88850022002c6e280171036197c03780a706ea3f44088813f8026157432591da8223070c08382ef19b610649448181046a0b3c0ef80e380362672053c0170022002c6e285e117d101be00b837d003f005c1ba801700de007c008800b105e37142f08889038647347e88861025e356c32585ad002649c405381d5174a1ba2053c8890bc20e64152406f814e005c008800b1b8a17840378243114a22240e18375232e04fc3ef40a7803e005c008800b1b8a01bc05e836f057e45841e988951fa208b41d780e2803f005c005881b00221d0481b400b9036029c04e8c811036002c00f80a7013a184400b873706ee17840088cb5106e068c1cd8889206e070c88688952116091c1eb825b114a004c3258ae70b5e023c7da40179036004408880a7013a15ac3088017144632ec60b401790360444053809d002e320440d875b014e0274308856b002205d4225868114f905d6340822914f9005e0ba881b0222029c04e86110ad6004400b858c82eb206c08880a7013a320400880db103604443ad86811451044640d801105ba05d404e856b0c2228147d18c810eb61d9422d888503da1fdc88982fb060e259c50b82e303de0c8c06a86c902210c1e64681ef0d4628d4114c5cb0b0d05d616e8823034605d440d806f017a4b2480a93070eb2002c442871d04510b7640d8a2301b6004465d882f11120b7404e917120450b7640d806f017a05d441181a3060e40542ce87590452002a123ccb5106e068c1cd8823048d07b604e8611196a41bc0f681a2822328140888c4b222504464c18cbb0f3a141c2c3401190360042053c11102e9004600880a684870afc05e40119046090c00882dd013a184420088330eb62a1c6338a2285bb20bc03782430022208c04e80bd206e2c2c391834923720b72008c7350aca004487086710a862572121c5dd048626442b288850e6a448463090e100a2193c7db845f0026146c5f042438966177487d85dd2242208c04e86111112175c1b48c710bb60dd41218cbd1c1a0e4c1cb827918d9090e03780bd048616ca2edc8890bba01bc416910d0bb6357c00945dba21a49d40098b7d17dd0da61b483d3048e0d141a183af02b24cac78482328baf208c04e86111071170601480250b19168626b8dc882c734348c380af02c50d3e43a844e818f036c50e40b5816a05840a040a59192109a041d045151500462598650801f031c008873510362aac4c885dd145a036c00786471371004606384b300de02940638083002215ac40d8aab069e296c17d85a1177e2ad22d0d11b018d0d3e05280c72236031c037881b15564cd45618a45014a020c008856b0bae265c55a868f1f423b845998ded088a0a8c4448ba7069e0d6c516434f80de00442b58e09064e29bc0f6c39b048d0296052882300de49943ba8174814b031c259806f159600445488ac310362aac522891103da28b42e080a5156a169c3798a5b06d21fcc41540a5818e01bc0f68a2d15224a442e08acb014a168423187231a9201bc56580a5109907b60378ac31596004454881ed23722ad20f6c0c70e4640da096c14f0725031e1a7812d06de206c55587d31b8a4cd40f680c70bb6041c7118ad51c560d1c8cb90e8818f2af40638a8100de2b2c54880a50b7a26c47958ab508c644f20f6c81b15562a04522870b069e04b403780c7002215ac6c4899715861f3c39d8a910b7a37b4354843f03da1a4c151858a8f9f04b40378a81018e00442f0834f06de2b2c55a80430f9d1f4e1a7812d06de01bc063801115022b2c86d8ab5008617843e7c7f5152104b603780c7002215ac40d8d89150233fc51640c7957a1f3c1a7836902ea206c41280c70c8601b449f85af10863a341a140c782ea1f3c38e8889069e0da440d812d1b8a208c95681c3018e345c152812f0c3e46a493f88428f9f206c1a7812d206e4ab23bac81b02210d3e3e7834f0fa629121a7ca5b0eea0d3c1ba881b155608e46e2895b15011f3e52d806f02ea00442b5881b15563c2c55a4111803e04423baca5b145a2a042e5881b1b121dd406d87cf0fa7007c55e47cf80de05d459e80108eeb206c55588ff14891bce55a85a7190919962a880651261020e04181748aef05dc0ac44ad88622362151c0d501ba1f4a0ddc4ad1b1905ce09481731df1069611b8ec50aed06760408014827f06740d2812e826b098c1518264813b01bc008c1351036004449386f31535004609f8a9b0022224454b40118022068c410813f1c7e2a7c1d081351472206c54a81ef15361a3c0dd8a4f06d2027459a8a74827f380400881a310364b2454a4011827e0e6c40d8a9510322a7c0088d371535004609f83af22ce22241cd8a99026a28e440d8a950cca1f3c20380110eea378c38e81bb05de08cc8b08a4e837707bc17d834f063d))) (q (q (ReplayFast.packedGroup 6 0x2a645be82f11a3a13065b98688897b391c1fe8a9b097a0f6426044bd87fa2a6c20182c9080a0ef455084b3097a0f5c260c2b914c512f65ae8a97243a293c009852104db0bec04e8a9d12fe32cc428862f0d1616ec7ae8a0519163dfc13644b396fa2a621fec3fd05924124550862f171912a68828eed108d0ff617b8a3908060ff4202809d153a25fc34586890b7645fc3068a9f095202044198a0514c61d6434e83d3100a2a545278715012912a61ec83968933365454c4461838236520c6c18d0369117e43d87e720721302114ca63013a2a741148303201d116e2af90588883183428f44298d4e107e18b883487ff18bc8248aa1109a21441de8acd15361e646128a9686ef027454e835f14420d4c527834d06ee424c1cb43e38dc63dd21bbc34d013a2a741ae8a3906a6293c1af8a21150a0f8c54d85bf12fe020464a8f5d1d6a0ddc53182f307a634ac54b86f507fe20d4431875b15422a545e887990512040c8af909a88030af436a43ff813a2a7437a81c3073620c420a908510f60b6c7f08aa087c7168c1e983978102298a1bec2f719b50dde41b83192051058e550887702c50dd640e8b8686df12a446a42478f562a62089c61b03c2091c25b8a210012162c46f8a9b0876181c0898a95106a29d43ac872b0d81091e08b861b0c3225fc41a836f052e162c13a831501aa23041308bb30eae10ac1238f2a86df186c30c858506420bfc1808835052e09d417188c10862107c76682478b4a066407b423d813a2a74502897f150a35548f28d4118920c7418988170846075e34b8466812b2a5c17d836f18a6027454e8aa105f6403c1608a0512fe0dd41098095084e09d47398440812b0dd404a897f013a2a7455081d714720bec80782c1140a1e8c14c8ba31722204412383bd047a28845668a9b1d6a0cce38287e2812b084c102897f013a2a7455081d714720b0417d8a050dea1bec36386c5153629d4427881708a20ccc2a284b71442025408d437592fe027454e8aa103ae28e417d900f05822814587826d0f46209c8fb86f50df62a5454d8a7511162a6417b876f097909b61c6842706e60b8c13a88c51a8220cc739850719e603e20ebc2fb201e0b0450280810dfa21741078827084e239c13a826d1ce6075c220436f813a2a7455082fb201e0b0454b8a0512fe17242e6836f14721bf442e820f104e0e3444f88f105c6012c75a895086df027454e8aa1105e0b0417d900f0b7e1db41de85cd1442070c2e48a750b762a5c502897f04720dc45a58acd1b4a039454d80cd161e3ad42148f5d0646084c0e543699ed629d21acc4450d421a7c40b434f81620cde3e08a9886232adc0588a96860f0cf43ce890310660eaa16ec0f5066e066c62f42cf97160afe6a087ba848f0ccc4288b91071a0b8c6a086cc847b0bec06d8e290b12047411e8246801b0afc0068e91059d003600687191e1a120437282d513ea32b42dc42cf8bce29745178a9301de02f456492db263a044452e8a2f017a2b2407785cd18b625f40cd8716857f20744ee80bd159228bc2e680db159626b42c442b78e321204087810d08a62ca421c42a583ee1c6c878419f835a067a147c27f0025001e51c80b1148d00060038001069d09d6308897f0c320bca130c61b0c3225fc40b81671069091e30d86190b160c8c1908db1039a0e9c0e5d0610639002604e8a9d0b9a036c2c5835f0b12186c30c808114c625fc7ae82f311a200246468e2904b6204c298843d088a107c53a8a950396008c80d41cb87a6027454e882f0e1e072c8fe8719013a2a742e6838f056e2a1455089691e4639f421341cb8d9e1e641ff8b671359002604e8a9d0b9a036c2c4861b12fe18647ae831d11b6162c21d882f03c2072c004843d088a107c211842503e629d454a831105f61c3c41a853107fe1d645b386c115421c6466a91fc8397036c2e685890c3618641af8f5d063a245c46d82f311a20b8c123832111be072c21842478b9a036c1af85890c3618642c58311102e36c40e68247089d096e1af80db191a285419382ff08620e9c171411381b6027454e835f0b92005c2c4858b087a186c4fe897f04b6044c40981cd06420e9c179831d11a2236c123c1f317ea07767828fee8227186c04e8a9d06be25fc40b81cb06220c04218802f1069005e4bf809d153a036c12d8a9506be20542b6856f1b020c8c0898a9b002e111c0ee87570e5a28e20eec1e1087642b4360411381b6027454e835f102a0c8c0f08f99074e36042b7856d102225fc12d8a950b921c3475a80170eae0bcc18e843b0afa28e42338833038e1d64360871b152e1b4c36884990226068200bc09d153a0d7c06d85c912fe162c2c788151aaa15b42b78f990c1a186430d8323073620c41d38757063a28e423381c7002e077438686190c3625fc17988f314720b8c417808114c6027454e828f0a9a0ffc4388aa103d21f743cc87a123fa0e3403882c1149d005e06d809d153a0d7c19181e112fe096c54a8493022e014c44585e905ee1cb45278bc104c20cd412383bd0aba105c00b81bd1e05096e2e4844b0b1625c430d8048848f0bdc06d808114c6027454e85c91116091c12d8a9508962d6c2c588311f31096e17b888b0e5a203c3c181c118722dac6a18daf0025091e06d8971152a1cb4856880e8487288425b85650ac63bb464d860d14ea) (ReplayFast.packedGroup 6 0x293c8de82c981461d4215cc1611536159444581c1037a36540098f0100f2137c6f042a791160bbc257846124710a6e0b08a9b013a2a74383870914ea1e3451c41f984da2a7c0b08a9b03f2158c8b3839683f30e6c0fc875904da20d454f41f98736058454d826d153e0ddc44580a5100a202c37582f708160bbc51c8789154220dc30686890d1a20d431786e30b762a1414d81f915290a6e04e8a9d10a21bac4bf872b0e2a29d454b88091a4a3d345e3846d102215d40cb82a70da509b672580a502c22a6c13a888b05360ae413686730ffa105a15cc29b02c22a6c44584a88537058454d888b013a2a741cd83b116c6298c2b1878710160bdc7c48a3884eb222c13a8b630c52158c3c386890816202a13ac88b04a209b45ce87fd1ad509b62b1888b21fe326c401934a84a3222c882884718722e720b0ca9904a22a7c44187d5014a2004550816114c61d2417e8229018201d403b86290efa25e4423826919b20e6c6028dcf149d08a61a6836506e208a45274161813a2a741288a9f110605843ea80a5076242fc89583931a3a211c1fc8aeb0c5e1b8c0e08d9d150a105c62f8b7d06ca0dc48134251866e2a845028f5d1532058405282b914c637c413687590ea21d4c13f827501ee20dc1cd81138726028e13f82790146004c26f900904a103de4bf876105c624e445f88b905e6027454e83770c1a20c414d808719660cec317863f0ad216fc004811314420c7c7cd8e9d05fe10c407b8f3514e90a6e21385210f3e2e440098289079a35e450485d5144109d613f8279013a2a740c482c10026293c26f900904a249ca136c8351066090c3cc879f0f422a5c30c839b013a2a743ea897f05c60e341608a4f00e20e4451c8203210a288425b800919221512121c09d153a25fc426884f0c320bcc121892f010e3d944a5424383360b8c179838d11e617cc8f3917503d1058654c8161153e090c550809d153a0ae4531829b1eba1f54052826d106a20cc1cd83a907fa0b24387870d170e28e453a8f0d00e22a1413a8d55149e40742df88451966109a1fecefd077f145c5b642c98a96058454f8243014a0ae4531829b04da1f9416d8835073637c43ea80750592026c2ac85350a6e29d44e691df210a288400bc01700110b2658f8d6100250a6e04e8a9d15420ddc2a58a970f321bd43ed875915321d443a985350a1609e4279916700f2004c0a28095237a293a136c75919de1d443a985350a1609e40099167163e01e2121c161153e21ec434896114c50586441880104da293c17d809d153a029455082431442058414d839b20650a6e44184b3082e070433e8079108e1dfc54c41618faa152c4418161103a0a6a0b0c16116c5090e3ea854b04da0b24052837104850b2604e8883014a1d241d8881d05364aa2136c8830a961f54052826d09ba2a843a483b1103a12cc14d8417153207048bb807884db02941b2824382c203064418b631282104c0e080c082c3145c28587511531029604e8a9d014a0d341bb835306ba0d7c54f8a4f1472288444183db1086070c0b08a9b04da090c2a585590aae29d45b18c9b0e1a106c3ac8d6c84db220c3158d1d0c520edc23b424383860ffc344416191060bdc2ae9239094a007a052c0a5153e05841218a9b0aba10141cb424382c2152c04e8a9d07ee2a840528a9f077a1f545ae82b914c6213c4288b9107a6101454c87a1149e156429a855705f63dfc6458a75139a0cd41ca876d0b3e1c342e1869b0b36205c25181d3084622c20b0c26d07ee0294550816104862a6a136c09d153a0fdc55080a5153e0ef44bf888b15360ae45318f5d109e21441e987a1149e0bec7bf8c8b0eda166c2ca8d7f059d090e04e8a9d153e0ef415c8a63109e2e441e987a1149e0bec7bf8c8b0eda36fc0e1826c82c3027454e83f71542029454f82c9077a48e43ac88330c1a0efc427885107a618bc527868905f63dfc6458d83038636fc3b640a5859202940b08a9b1dda48e20b0c0a507ee2a841de816116ba2a5c44182430faa214454c862f07f2347489589c114c61d2489986e917b2089c52743f99106211c34481c115d5090e03a8629108e06465758a9882c3220c1de8b6307f218a426040a587ee2a8416483bd013a2a741fe8843149e0bec2028a6304860e6c5b1856315360c846948f7f1d3e2e446458161014a0642121c8830966100c1218a9a896718a428b884684870bec441856514ea3bb487f88470c1a12cc54b8b111472007c12144b3813a2a742e487150e422a5451c81ef1cfd100e3ea8b5d0ace100c54b440587aa2fc2201c2fb066a081437084b50dd10ff6441809d153a15742ac85350a6e155c53a8b631532207454a89c10ea2112c03c8759229a070454b825708350fde43d88008593101440083f7103a2a8404e8a9d07fa100c54d83f70a960b2416d83bd12fe2a7c5ae8a970966487452784bd0e1a29d42ac801307ae0e5a25ec2fb1eba35fc3f28cb317223dfc3b087ba88070b2420143f787fa152c1fb82c9080a0a6c201c55d10061ff400990ff07ae0e5c54f429b952a0b6c04e8a9d15362e1c3f287590eb62a6454f88470ea60a6c68e43fd88060b2420282db077a027454e897f07fa2a6c25e8a95170e146c54f875b077e1f743f283d307b2149c5278aa119463d7416082fb1afe403c28087ba8a37146c4008aa08a37)) (q (ReplayFast.packedGroup 6 0x3752085c0b107d2005c1a58fa7059a042c00987c520924232085c3e9002e0d2c0588d53024a21ec82940b1873611fc55e401787d202c408580170721042e08580b107d20564168887b196105665dd828500e60562085c3e90162058413d810a82c347fc1c8816107310b2e26286c08593002c40f42bb85921d4a159c19704e509f643b86888477002c55d400f84760aca005c8190016003a0edc1db2449096612c827c857310bc23341a3834629b205ec0bd15910a6e91b8598849b1c3c12642899022400a136c56f0db1096e180846684870cec4228426847b21bc7df8baf1a2108a61138db71086309210bc3bd080a2f546db41f58da21b5434a8472832330bc02440af87922eaa01cc879007202bc3dc8fa4807321e47e3803882c305dc00c41258352275207bd12b1a3902963cc901d08da2d9436a8697042d02762e78bf2812b0e043d340178aee0e62004c3371542029472a8009069e2a82004c125153602943cb897f04522a7c0b087630ec2005c6c282f3109e02943cb812504522a7c54d81610eb62a5454c8397048600243b18761002e02548b3809d152e1ef41308a4f07921efc0098189084e21340fa85d501ed02760928a9b013a2a74052879712fe1bd45ae884d106e066c1d482f305c623cc0c88a4f079217cc1c687e3104e083c0f44191824a2a6c04e8a9d03361bd40e180a50f2e25fc1948367212631f43308a8502060af48af86d4812b005c0c88229153e058400481c3014a049454d837715321e5c1cb82430ec21d8c424897f00ea281441b884f05e60e6c11e825b0a1e4b7407b8095149e0d9c8de8c7d1ab605648c140f78f2e1ef40098261149e0f2407b423d824a2a6c41b80a504861e5c2dd85d51ce608f41448a9719661ef4527826186ce1b6a12dc09d153a02940928a9b04522a7c0b08a990f2e064400481c312fe1d8c3b08a0505e61a142a5853b0abe142c53a92dd0e1a004c3f18f6501ef430c1444017832208a454f81610012070c04e8a9d014a049454d8a990f2e1d6c54a839704860dec3b08763109225fc30d82f3109e21340cd825b002e459c20882db059603dc2a5853b0ace1f8c3e884f50e1e0a2451c8cb31a56293a00bc075002d096e04e8a9d024a2a6c05287970452213454f884f12fe05843b187610c360bcc418800906ee21241b883671472293c38782fb0792025419085f3051216042c1858509460da200bc12515361d843b1897f0c360b8c41880a506ee2a643cb83970486213c426819b002e0c842bf837706420354066831f038602944bf881704c207942188239083a1a542d88a9702b246a499590fc802f02943cb884f12fe049454d87630ec20bcc4848a99072e0dec42482fb149e0f3415880f70a76142c36d93228013027454e812515361d6c3b0876312fe288425b85cd0012005c502856d1f320194418891b089e163a121c3bd080a2d743de8a968453064404e8a9d110608a40e18a210486211c1cd83b1251e298a121c09d153a08a40e18a2106be06cc306867b096e17342c48d551dde046a114c8830322049405282290e920ec44238d1d153245dc3fc8541080908a644180a50f2e08a468e83b705e233d2114c8830322049454d809d153a02943cb884719361a241d8854b0abe29d438682290fc6213c16d90ee83231d640b08a9f048607040c842438eb2058454f8883024a2a6c04e8a9d014a1e5c12186890a960dd43ed42438c5606420b0c125153602943cb88331eba20d41d48242824b029409287eb02c62a7c0b0860d04b630e424c425b814a18bc12d8aa10f72412212dcbdb0149058e3f587ed11161e1c5ce8b630c56070420b868905ae06bc2a3801282c33294092c1610c1a049453a80d902c6049453a8565014a1e5c5f385df0d7e18bc4268aa082c7027454e8a3906ba15945108051096e323c2e6858f102a355421d8c8d0ba2134c0f7872b152905861368a970536049453a8565111641640b08a9f01b228e40408a6302c6288425b825a82c7049453a8565111602943cb85d102c62de4341425b813a2a742e6835d014a1e5c4bf8a851aaa0e7c81489630c32186c074875704b509b60928a750aca222c052879704d90a6e0928a750aca222c06c8a39014a1e5c04e8a9d0dfa2a5c136c7b1134a2a840de8b790d1105860928a7501b228e42b2888b02c2211c82c839b076228847a08a6282c3049453a80d914721594445860d1a3a0edc17a880f0dd61cac38f8a95152e1a3c0f7809d153a0d7405287971ef2323c5938a210576293a092c1610249091e4458d971935049604e8a9d152a02943cb8247154221340928a970f522a62092c84f03361c1c34790df024a0a643664247848e02920b0c161153107e617b836c82c31a6c44587d5014a1e5c4bf881d0f563f9454f8aa1037a2134317808114c60f5c09e86890c1a20dc1cd83a9074e0c1c20a841709f20bd48818078814b02940b08a9b04da2a7c0fc829b15321dbc040811314c50a9e2b2872b10090a6e54c826d153e029454a808114c607e414d8113872234f40898750853702940b08a9b05360a9c53a81f911161d646ca81c1082e0bdc1f88a38854f0a6c0fc8161153609b454f8377111602942b2878d147207bc0408a6315320a9c15c841705b609141fe87590d4e396441983ff902636c21fecd3d100a0e4438f8a97041e) (ReplayFast.packedGroup 6 0x96637a8fe0846f1ddc254401b86ea006c96d421d88a21ce417b82d5203e1ecc07e419f8102292209ac73905ee026c2ad8949203d01ee6518526803712940278375069a070c2ef84a7003604c412c855f018201ec52e887b0a761054178818122ce0eea03dc375003615642538259094a013c2ef8beb03860d34424807b026a07fc0828a5300260bac1324135909201ec1ba84a7094a0d3412c801b0abe03042ef804f038604c45f581351b964bac39984dd04c607dc0624135894a013c2ef854106ea2fac0728b8880f712941a68375094e096400d855f0182156402785df17d6070c09a8013020a067c03d83ed046d067e252804f0bbe2fac1ba801b0ab20d340e184a704b2157c06081350026041409880cd043a1c9c0cf84ce843b129402785df17d60dd400d8559069a070c25382590abe030409a8013020a04c406692eb0d72067e0688b031c9904d60278097044a087482692eb033e267200dd2db094e0964252804f0bbe2fac0e1834d0996146c09a801b012e0bac112821d209a1064529899d110634cc0cfc47909b9006e02785df17d6070c00d81ad0dc6413200dc5df009e070c098801b1d3a060c4f4807b8bbe070c02781ff044211ec03d904c826b177c02781c302622fac2198a530e4e07fc09a84d3209a12d40cf81830a32182433344cba5b60f8482491188867177c02781c30262099417884b51a661ccc33784d104c6134c03c81f70866037a25ac8831a3a1a32132c26508321ccc4418d3284b3177c1a684a5009e070c0988beb035641340ff8a53096a16b459d84d10996006c28d87330c961b8c6998ba505d6220c8f782588b5b12941a6855f0ab2004c01682eb0a362e9412cc26504ba1ccc1548d331106096200dc5df009e3a7426884cb03061ccc00d8bfa896b129402785df069a070c5f581ab209a07fc529847908fa16b44ce8013174a00b417589950a3609940fb84b519ba34ca253d2db094a16ac5f384a710e61142368c88105ee3dec3c38b9d16c6029a363c14d00111b161a9829c8d7f1be437a83808d570d7407f46a9880a0e4a350c6130b0d1a7e2f084c48d3b15ac26246818c1a40bc2f0467ba63619ea33ec5b9069608bc371467ba5420d12339c0e10c0919c603b80730c1119ae38a88668ccf17742f280788a8f222c4238d1d0cd6199c88282f50a8e210c20b46698aba30e20fcc88b03f1198e2ee85e50fae222c6d6880f080a4d2a32fc1530c06181232cc55d0c021a2209ec8830762211c68e82f521fe203c6d6813d0cfa19562578012829f053c0d846518aca32a2324c72d11160bdc0de8bc116d5191e2dd90c3080519161a882cc886f10dc79046438e5a27c440382d7179112c610789a288270f4c1c89161221a104c6a984b08c5b054c1c9462791022f4a303c6070bb6004a0adc1a902b5188e8db8a410e2629f2310ca911cbe0da227dc6110ad613ea30fc57119050f86252887b07c20bac29dc34d1ff64b6a292c35f0a760204516403d845a00f227fc525204a13fc36645038fba140c3f142e78502004a0aac63d0f263492085c8110215017602e815483d307a417345d787a6175a15dca010575172e76e85ca8c1701cc42b45e78bce198a304c5e70c5900662f3801882bb179c0ae44ef8bce13ba27bc5e709ed056e2f3815a8013182400446058c0a0022070c0e10011139e27380088bfb17f40044147828e00220a6c14d0011054e0a980088c0f196400446038c920022300c645001117a632180088bcb188c00445e18c4200222eec61f001113ae27580088bb7195400444ed89da0022272c4e50011042e409810a82ab14140aa449b8c221aaa017cbcf005d065624d819488132d0c37340f186a603c2050c4090141175e1b38c7c878f222c1e340698e3e01a2248c075092112fe2e684be830b061458e44c98cd20da21b0c57725dd08d63898234813b0d8404e42a3804a0a8a135c7131e59046613584c881db046407643a590f60e922e5d21d1b99171601387568b47220c83d40fd8e4e03f22cfc0290e991666014871087b70f6c8794261908609822cac7270f01059e01381668b1b1434313454990f215222c1c733240d07ee38c81fa8b0301dc93042818ba24482051c281014515fe5b883788aef216c14241d983b20c1a068c0d106e906de0db80bc806721ac019457599d60db22a0d295060d14ee7c281a28a6b39141b4453196be0cda293caf502c1042608481a28a37496c05e450fa48a08ea280d327050913ce568837481ff03fc1c044df97ae0de226ec4530d7113163008008897b180c00444b78c1600221b5d22300110d1e7ba86e30446041c1b5834689671bd43684175933a2c12005c00b02e912a60058858894b002c406449980163aba235c00b08d511fe00587b488ef002c4ab4473801624d2230c00b1f0110be00585c48807002c65c43fd80164682157c00b055d0fc6005932e87d3002c94943998016491a1cbc00b24ed095e005825680ab002c02a43818016290a1bcc00b13250dde005837886eb002c52c436d80162b021b4c00b158d0cde0058a7e860f002c54742d180161792166c00b14550a160058ab283b7002c39e416180162aa20acc00b0e8d04960058ace8023004436f410b8d221a4c39240b1801629fc68a8aa8802f02c47d383e9002e0d2c6a982cd050a076c6c7810b1e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc039822503da1d6411d846b01620a12112c34d094a01cc152804f038621ec2ef8225050621c40539279025d0a96252804f03da01cc1a685df0506029c1528398814f070c4418aeb00ce029c41f8c0305d61b8c097428383860a0c3c542a583fe013c0e185df169641348cb81ad054a3fdc8629278854b1c9c34386850142157c86287948507220c112878f0a2e12d2134c14d1c1a061c06f84ed0011094e68e8883096a124428b807880e7006c1a98072818b013c6d28db9054a031423d84dc826318b400940e38bb2013c12982690262004c0718181182908de80a81a280e708dc1b4801b06a20b340398759094a0d340e1828300260bac040883503460e6c1ea8410850708dc1b487591a7201cc11b836905061d64156c081034632043164283880a09f604081a284d30414129c5d91b7108f628b8566844b0bc4156908a83db0d4c00d407380360d4c039407f89d6131203ac04f0e6615642ef8da51be635c2039c0731d8e12a2039c07f0eb201d4039881d03da1e42016d1b91c86179430084eb005907b640e83691902077a089c71b09122532061c3b9014d00b625e814d0345006e1ba811314b61294016801b14ae0bdc96d834d19b607e48b3819e80ff1dbc254401b86ea4b6c0e1801b0a621c34016834d00fe29741f0881d14b6412443d808114920f6420a84190f120b6c0618797187501fe03f801b06ea00b496d84a5109e214425487970f3218bc529871b03da150431980111382199c26241ed8e361754901918504424202089c81d005901fe016881d06ea296c1de92db094a0d340e1807f010229240898415218a104443d82eb0a36213419d84a90f2e1e7c3b48189002613ec0efc66703b713ac0c9c6010989044e52d839b22ce20d43ac8a5520de0d3c2728c990a3501fe0cd837525b6070c52d83bd12de0d340408f5d149201fc52e83cf069e21ec48484f1082a0bcc27c916680ff296c7ae80810336129411c807f1eca07a41e688bf11e101fe425884914b60204524819b0c5e0dd496d81c3077a006c298870d069a1f743f1875914aa15343b482b1057a01fc208839b22ce20dc306906f008901fe2a58a5b010229241ba92db0386006c298870d005a1294061807f14a61b54231846d233a150203fc71b00fd030e1cd840d097101fe69e807f00261ef4089407f825a0124020862c809317546b7402d803614c41ba92db069a149c383802d009249ac03f851b0386076c1de84150822220c16d8a5b0eb63e8c061884b0fb9030e52d875b06ea1c1c4b787e50a9e0b5419d8319062e0c341d486610d4e0b8c0c981971022030c36441db86ea4b6c0e1804924d601fc28d802d003614c42938707094a076c441908b05b60bc468e88470eb21f942a584c083b701fc28d88510c5e0dd4024926b0a4e296c3ad807f25d6146c01692db0952076c0c4863d0a8240542ea84c3149216bc2d9899d0912101469e41db86ea0124935807f0a36006c298852714b63e8c4b784a50472213c3d08b91071a23c4213875b0e0e07a43f2854f05e604de1d4883480ff04dc52d886f06ea0124935802d0a4e4b6c252834d0386117c845841505e20f6468e8d0700fd04de1ba804924d600b429392db069a20bc0e1887b082a0f6416a83a1149101261ba92db069a00b41be84a4808b1394262402d86ea149c96d84a5073601140248a570e42294c34785ab038600b428d80bf14b63f6444581c3171a18bc3ff86890baa15745818405200d02fe4458b6307720ec45ce917b0ac64a1c8da8f53048d00b696d81c307c24124016855d03da09f2024c04500361f540ed839b0a4e01245b183b7076245ec22f8d071492146c05f801b0a6213cc5818e870eba0c6c19240bf91060dd496d81c3003612942ea84b5239a1a1c2ab80130c5e0bac5c6853a8093149c1cd82d4808b0e6c1ba8527008a012493582d50762341c8bd807f94a61a3c05f8541110601fa05fc8170b222c0a03fc37525b6070c2ea80d30d0e48b428d404986ea4b6c25280490da2158c5b14049894a0bdc1ba92db14b616ac0e1888b078a10140cf404586ea4b6c0e18375094a0d3402282eb044a097c8a5807f009214ea03fc097013634ea024c4a505d6025c04d83fb1b7612a2022c39b06ea149c02288831116296c69b926a808b01fc022801b0a620dd42938707094a01242d582f7078a0ef40098137035e146c05f81df0d12152c22584aa83bf3fdc7ac8806817f17241ba404980360dd496d80490b7613cc4a691cd235901261ba926b0736149c16a801b06ea149c03f92db094a2d8c1db83b108be012421982830a82077c29d8253017d077e28d83bd07e641140d784a902cb139434f40bf803612a40338755190e1b92024c3b11492341c00d853106ea1c1c935839b12de12940e28221064a078418d81f103be09a41c2844b1d0e02fc0b2804880ff12941a68d4d014201fc16d82f7081608f2192c01b0a620dd4383896f087e0c9406e80d51cde10c4055423d8a4e0e6c1ba926b05aa0ec45248d0716c6006c298870725b645ec1f684330a822c0c2538689047a152c28585170a361a7c3199215199e1f8a253c01b0a6225bc31790490a363a1c40b8851203a0354294851c825f04bc655868688671b8c2ea886087db16ec27986e30d0d0b5669b8a5a84cb431c6dc40e393ca038a131c4eb0ea1) (q (ReplayFast.packedGroup 6 0x2fe27381928163066c639407386aa162a007c00f0669007612e825f0e72014a00dccef026100260f68009069a1294058837d0386006c1a78acd017e0da407e888b0bba47ec32c8404803707b400d81a3001207b403980b1094a0d341be8acd071207dc202401b83da0074183801b0012089428d80758c66374a00ec075094a002417b81ed00e602c41a684a900fa0da4069837d003a48e42b180fda2ce09f200ec5d5159a0df417b8fe50f5a075432783d7037216dc8ed91fb055200743f8825e81c713b43a840d38e420bdc566911d078e26940ea864f2055028605f8acc80eb129400481ed00e602c407e821d08a23b143a9823a801307b405884a5069a00241328075017a01ee1a7804f0386177c43d8da500f604bc82681830c12194c2af911880f7177c0e18da500f6034a03ac075095101ee0c1815a80eb07b4132836901621294004804f00e60d34050862f00ea183403d86110866070c2ef8b4b2216181203dc0750c1a028431781ed04ca212405884a500120e640ff83070c662d2c08a860480eb07b4132836906da01ec132800903da01cc05884a5069a03141b4836d069a0a1465a81a30e66160c02781c30bbe19bc2198079237201d40718306814307b41b680090162129405081ff055d02860f6826506d20db442480b1094a0024027834d0386177c5a5904d035606b4152860d23da0b5429383990eb61c9c05082ac85ab002405881ed04ca0da41b68073003612941a680c5050a1844721843303450a9600480b1094a0d340f6826506d20db4152875b02c20314157cbd105090a960f682a504cb02c4252800900e6032a0fbcf8f0475056e2ec804f04c9032e441838522f641642af8b62801301cc05884a503ee0abc16a838516c60ec400484a9103a163422e40098a3607b425280b100e60e141d881a30012032c2ea83070c66070c441917b16c6006c1e1834d095220741fe815b0d120efc3cb885482b717542dd856b0386220c1c2917b16c60ec41dc866d02b6147c29f84e30bce06bc0d6841908d61a6477c446b93ca4b9443640cb816201cc0e18883094a0e148bd8b6307620edc1dc834d0d0e12d4285855709524b7489d801313ca06b40954009894a02c4039838507620edc5b1917b03da08ec13184e52276002426281a90195112613c87f9080a17f46654131880a04c21fdc4eb08090b560f68285055e146c0fb801b05aa0ec40d18e4306d90b5625280b100e60e140fb42af83da07dc1b6807303da0cdc05884a5103a0e1422f8527055e45ec142868f01a60fdc8b4830683ef07dc16a807309520fec1ec887b1bc90fee13f8afe86570f647ca42d583da08de13e836883ef07b41b4836d003601cc05884a50a360cac3cb85ef0f320a140fb80490a4e08dc2ea830d04fa1754677832c846f0cdc1b4836d0eb60c1c16a83d5046d0cce2ea832c80931c6c02441f78dd61184024c75114221b040fb8c0700920042195c51b03da01cc058801b094a0d34195833308c2213c1b48611078611240d14333865607b41b4836d07f63d7428d80b103da0da41bc8073003612941a68cb315ca068c30c83330886186c17943338c320de411c83330c2e1126219823a87f7146c0f6836906da006c293875b0fb60da43ad833706f2153c1fd883507520bcc221ccb3109a17cc42743fb9eba0da2195c1ed06d20cdc1b683fb00f607b41b4836d06561f64419432b83da146c224801b016201cc252834d0952110c235832b109d11ae2b584950da9110e142871b088511260f68369196a068c0588073094a0d3421984a887f707b400d83690a3602c419b836d00e612941a683fb0dd61bdc2308443095108860fb822104bd110e1428369196a068c219844908862132224c1f704421ada024c5d50dc60122221c62f0c660c1c2ea8049809242021fdccb5034608e4419823b0eb605842198cb3109a18e431b83fa887f0bc41d682790bf110ce0e1840d080a107c1d690c4883f070c333841109ca459c134807888234b74009860309891036275860b03bd0fee4198763011231021f6c0870c7d0f860a981b087ab33bc500875109d613b4272840500260e868b3812c86a31e8444742638f7a098a09ac3510ea103160e185df018903f607e809902690e16441908b108e0bc468e43538ea212ec1a8c4e500f10cb6371865c8577054c7f282ba864b0efc25a431b9106178442343199e46348c213431780ea038a039c1ed016201cc18b80b1069a129403982f70186336c1b483af04f90c5e6ca823a81870bdc5ce88810185089609c823a8163006c96d864480e702c40398225094a0b6c164430d8c961ca216dc1c30baa0a0c129c77f04a5093e806813718ba3f4c3178e8b098904de07a80f308fd02c60f680b10a36006c183836d1966407469181ed0162146c2528239003601cc2938225060e04dc23082fb06da1d641a6838d084e23c416d824f0d4e1f940f881e8849f08e41ca88e1084e0c1c1bc823b0a523f3c3be80f3049e030216dc1ed00e60894230833706da0de429387590a9e08ec575815f1cde07c4179413786da1d641b48d231966107c1b6901d08c21d643568369066e1d642248fa3071a0de409b82e285ab0da41b68379054a185430b86330ae24114691901d213a0cb41c68fd30b520b8c24b8442854b20cc1b440b180e602c43e0878a8163) (ReplayFast.packedGroup 6 0x412c7438fb125c2035436481d48107204c0c1405d8bc2263c9198a8d157204cc03a8a6b18f60bf425e8dff102e39a4348805d14fa165452081ef1c920c8c7cd876b0b3e0a8c2848e5880bb04cc5358e6905fa112c93e8fb10b1612ec0414035806a18342f08d1d0ad60a1c02e8a93155a40a493e80dd01aa3e842cf405d806a17842b58d1d0c5645ec306805d14ae294452a904b058a292a02ec287016a2bac02e8a870c6641146e983bd22ee299202ec00900ba2a346338e7314520e1424c902924fa042e06e8dff0b3d02d65528009157201762bf81aa806b002401a805d02ca13544cd8a5d15263a4455681b709be24f4252827d05f6205c6ff8691021607c43af831f06463e6c356839d0b0a119c05a88cb125218c42d044df836e266c249882f026629c473480750296001c0f78ded1c9238a436e831d0ed6081c4518e9289bb1d643518c51108d13560b2805d006a124c00486c3058a2944543894504be13540998d771e463704659887d1e4d13565288a6519c60f0c2ce87970e4e36aa162c0090afe0b148b9856b035629340208845208a35dc3cb87a10ed2118c615859c835715ac8b98cb305f60b040d58816858b00242bf81331a0e005474f816f160629347918bb3108a06ae21381878a5203541448f9a82df3a7c7bf83c31ba62b9470e876d06a203cc2cd81aa82cb017401a84930d862afc5528a55001215fc545901d025f0bec12f8701176632cc6ff8691072a24842338f2701e6229a02ec0350012220c5628aa714ae48cc54682fb157204bc02e8499029604c426a8b4b035a47b2098c3b107ae211c1c9814515d5017631982fb131e124c441805d002a205c1d884a504fa1a4449e84e3108e042c162875903e20ffc356412f954e04cc535805d0932052c03ac60302ca181464d814715d501764c784931c12387437680e501e628a42948b4b114223cc520804b03de392474c403588c200d44cd8ac514ba2a4c7488aad02ae2a0c17d8c4d0b163ec40b780d500ba11943648816806b00d423084dd09be04bc68380150262294403a8a86826300242bf81311606293452580411c1221140c383508263374c5728bd91efe18bc1a88c870d3a1432097c009022a15fc1bd812f1966145c5438a77063241142718c0f026104be5818a4d0082411442287a1025d145e65982fb1efe109c2b5850d902e14a42718a7301aa3a1a271c0f31fa5137e00481331a0e005474f84df160629345258bb3108a40742138a51030f15fc0048dff1d0e1a440c344df9ba62f643178c87098913760048461131e2a9c52b9233151a29f417d844b201a31342c58fb102de035402e80830c6624f42b0852910a6109a041c98f105e04cc36e8a6b03e20e7418f4035957e15fc26e80830ad62a2c0588633154a00d452a44dd80122ae42bf84dd257229543178015098a321c5ec44dd91060ec44238759154a29545458a7b0ad2097c8068e8718423e84659839501aa0dbe3488466823b011c04e811d036a03a41b744d5958a295c5358a8d164a28a2269c50d09dd00a60148e730fd103e624588c1084e03e408841d79bb2075c40b44cf8fc23822222cd071a2502d6739856b0b0e11147d087e9005315ac2c480b51e79009e92a86c6804b00a401280272121132e26f897a898307c415144bd8dd62ed424c44bb81aa01721d9c3b31d0d12e67d0827d08f512a62bd8816894f49f43068dfd108d12962b58613228911ee3068d1d0d02161c143844505450c5623d85e1173a21040a68ecb062a181224bc797054e29ea24ac87f0bc217a40c9860516aa023c1e385b90baa32f223fca4b0086293223dc5e10cbd11ae812866486fb157c22b837c88bb28cc1a38a1a877f0efc51243c78bd216ba16bc2d708ba0f1a234cb991d4a11763df86e288a317a45d043e58bd216ca1e3c2d706c62e621dfc34714790b5e2408f1705ad0a762e886eb170604920fbc1f70efe0a721dac72716ad0ece06a852883a7074c10c42ad8a060ab2055c427071a0bcc055844d18a90e26283850918990df6272851e862b180400942d78dc63daa16ac69105450abe36e8624855318bc79d429d8bc2064c0fb85e90c0a01fc27683b304f2054c00980e107220b5c8ac426595d62c2469e839307220514048874b04fe004c24286df04ae34ac0ac41d580ba1192099c5e10266075212ec56b194d075689581d5026a180c30083b5029a2c6a12dc14d00f104ce3df87bd0552180c009412f81521e5c3cc879f10960d441c688c911d20abc0978a6514c225cc52f922f04b904be1de825b026629dc539827d053a04bc62e41338ad637c460781330ea2135464385f704ca02d4743413395d62c241c98133012246642fb42af815229445268a4b12de2c0c12ec44b1d0e4b8476a80ab04b90ab633287e283ab1784154912b03a90aa63df87bd054b004c0a9860484fb15ac2268f7684cb2a8c78886e9044e056212fc63d0e9d09762948c20826b2bac09a425ba25607543018601002609fc1f28784843b0cd440b8dab1f9e08e40ac41f78bd207520f6c52906a107562f0869f09ca13b48b180790ce6053470641ab8a52205a0c9c5e90d3d061e06a848a8307205c53d8c11062a3a1a067c0cf01ce046a0aec2ff04b504c64748458825f03a422c4115a2e62a0c54984690c6235d207ecac5208a2a32069c15d030d))) (q (q (ReplayFast.packedGroup 6 0x11ec04f868f14a632cc16084271c5a14a40f88f9a80e7220c2f081930bd2037430284e509da3a2c65e84da804b001c0138883006a00942b580730cfe08a416b8a2302b2167406d87c914ca1a040484073954e00d43618009128a29448b9881719660b041ca88e1015629941d88217072245dc13f8d1d0dc63dac03940ab8006074c5de407391060ec40988217108e2bac3be81c1015500960038027006a020c441802504520b5c0ac87c90ad609f403984890cf60d346ff859d08f60054048c3b104ca211a039c37f06c619f2012c0350d86020c2c8888300120094039856b04fa37fc252847b013e204c34880ad002a3a7c2ce8003012205bc52581838e4e0e3a0b7c44b1d0e02d623280d50d9102465de8091037502b644183b10262211c63d8aeb0efa07040568f6b1d4a1b8c1638d42815b220c1d8884715d607043be8131006a15ac00484910baa02ac10b8a4b21522862055cc7b076234f485f8941233e095a04fc8171a0e0c041d888470eb21a9c32d86a48123387407380ba81070a742304073806a15ac52b82fb001237fc13e847b00e6322c19a80e5040a11a453e844b0b16033406d8a2903861754583812880e7295c44183bd078629ac1d8839102620e4c4238d3d04fe2bac37184c3012100d62f081930bd203742728f6b0ace2d8c1fc4027804e2afa015c7c706be020c5174027954a009c0038ab90e0200d46818b61005615ac96f906d0bd20ef40cd8f7502de2abc51380151666440414c835f185e02aa015d26f0e022abc70480ad14d208141e99095180a0d545138a3f0b1200ac64e403580e615ac01a85e91eea3dac4c58a69144e29ec1af819080e7220c0c1827d00e629ec7d080b508f6027a039c44b1d0e01cc06681c306ce041c4a985b0830717a47ba8f6b02bf0d547438a7a8107070c85383e2804f2afc5528027024a2ae45b080070012057c40a906d077a020c0b7c3b10ad6064c18d83910542331a0afcfab004f009c552412f905e03547cd8321052a0eaa013cab9001215fc0038027102a00d4041c56b14aa05bc53440358ad600d2013cab9001215fc00380831a0e295453482c102de45cc01340839572001c01a917304fa129452a8701001215fc99982c11966205c213838d072a14a423283591f3500d61d888830bc2064c2f4831b1ed61d642888a7b16b63a2c1aa4027a57218bc5348e9f072a29541e18e1d15ca238418180e50f2e2e6410e40079106001c01a80271d222ab455b812f0106148c5df412f8d1e312c52e4027806a001c4418027010604bc00a815f150e2a8c8dc818282bf00d400380271106020c00a812f030e049474f8b6102be1674704835f07b61a3c3f08a251e46211468b8427002614a406e80d50c663a1c36241878ad6060e2f0807501ba05962ce83db0025057e26781251d3e2d8480e8845084e061c704412f9106009c0418aa724662ac43478e0914d503762f081da81070ec41e989b5019240d469e836706ca09fc1198d64804f020c06e8a8715461e648dc92d90bc2009a06ec083024a00245b080dd102a2c0c2b5816f0bc248bc013c3b106362bac0a6802681bb020c092800916c2037452687e1151206ac10d8e430e8a1e645998a61164e0ec418d875915d609640af870481bb020c092800916c204bc06e81ab2372294a097c68f1e46294c659812f07660c6206ec82f1c121d1400a83b106361d6457586a50d4e057c0f882ae81072a9c52b923309c100d655f8007006a2ae46818aa5110648c47048aaf14d234b41e989b5019208141b38d6480bb0a0c06540359f76001e441803500ba2b145498e91157e0374003834d0f8e0d7c11383b5184a28bc1ee8843038631ec1a085430a6e321c34489c11a39001e5388aad0e02001c734827d0106291c0f78f9b026503761e991771a3a0372099c99b14e2148c72481b7102d037644189b50192060c1b3898881072ab44cd836500e20ed48df8a710a46055c072839d102d001e380899b110620bc2f0813300ea29c429181651cd2001c0f78ded1c923e6c36e82e324fa1b2426e86a680bb00d4441805d01ba0d34064808303aa07b454386330d562e3461241ed802a15ac3558e09184a46fc1de80e510a241144278f130c7225ec0f641d5869a2a3431986ab044e30941ee8f3b0681020e55280351572220c02e856b010618341f48fa1089a11ea06ec05d0ad600d406e81d5150e2e2c16241d58ad6220c0ea870122e600947d082c504fa129425c859d14c226d4064836708f626240c144b986ca01c41da91bf002a29cc0728e0908960e7678982f98d921192162c3290c662114822833b077a1da4612859c83ab15ac54684b9131e09f42528fd301ca46fc52081ef1f36060c5358e091c9206de36482e2830746fc44183b107a645dc42392c105f2042e6b58aea81bb2a9402e856b15721c0406e860d1a3a162473983e9050e042a02ec03500ba06dc0c18aa4836f178403a81650d55060e44180350bc22ae49188083813e132c041405d8bc200d402e8aa5026601d40c18a6480bb178401a805d026601d400a81838b3a05961b28227237e30941ed8341108640c403f405d806a01742f0923101bb1c0401280351106027c041c0b501062a2a05ac59524be28fc064857306ce0d5204fc81305fa29a41d88071108e027c51f40838e02020c40b8a7b0896) (ReplayFast.packedGroup 6 0x10541c282eb250e08f441f809307e503165b18d2109f20be2061c00300ba030c11d82cd06ea002422f80bd00ba0c1c0a58099013e1bb40d140c3800602b618382cd07fa3ec202ec81d015a01740e180c306e217542d18f91193501760ba80ad004204c417b888100ba0d940628183035617840c98605011e16e41ed81b7224e19a400941ab815a05d40108403035506de1d8841283572a942b5802102bd06462b58e1280bb04c4056802102ea08ec6818403092a15ac0c888170eb20bec02e41918ad6205c4a28d070c4e183434085870896031a0bac0ad004204c417b818702ea12520abc15704ba28ba0c3c77105ee22041b283db03063f94009855d2499060e0de83dd083105d63b88403110202ec0ba8fe5249a1d442b1855d09de023c64d90130cee16d20bac099013e111205dc0091022204c05d80db06421a0481e4131815a1c8401081251a6a2f7437180130c8e0ccc0998131154905be1d88165880a105a0a3c56b191e184c3078e2914120a540e54133837a17843028247028e2e72098c56b02bd049644087a90ee21d9a056c81d024602b409281831106070c16d85d5070a47345b183b718f60c92092c003024602b40c1803507fa15ac16684031edd02b6091800302c204941a383db059a02b406d80c1066e3a1c2b585e100ea037400940c18ba20302092c00302c20a14347812306ea158403941238476000e40e800310de212409281230262340c169898d14d20bf4216413180062d9c092c0030f822ae4001845f0f8204c40bd81248263000c3e0845f10de3e5432691e9024a40b485085bb1f59049600187c11a060d3c09284a5154a29545458aaf04fa2cfc49e8b3304364afa092c34f1f2a0f64222412388be000a083c4470b1d03de1af8f9281a7183480b40cb889213ac30540b581ca0814678407f8c0e01fa053c8ff144d02461fa876880ff01fc152405d94a2286462b8a4a8007207402e80030b9a16fc5178a930cfe017400185bf1526173451785c91506070c55685bb11062974027809105020cb4053917b1a3a20fc174923d082d029e140832d012e070c07b888308b61a1c5b18c9b0bd22bac08f856b18961a3c55b8481178631ec6f3812301a605d2048c05d157d013e1b8804f0196029c14140838b9229f202ec81d0106000c02e80b5012219fc201828102c902d62dd83db015a070c33f80a9019620fc05a40ad8b760e5c060840280bb020c441805d012202b40e1836718f2041c6e28b0d10862d4c71c91dc818301b417340ad800615d420185bb0106017404880ad06520304937925f20da45cc426837b03361da414082b10461030600184030b76020c02e80911106120492f80c90b6a0cfc7ed8ae28123000c441839706ce0324098405d800616ec02e80c501223dd42014091818a0d9444180910d0618a40609077108503161ed86e281230d942ac855f012102d61b288830d0e1a342af85390123210c06040838122000c2dd80b5010601cc06285cd0ad602ec0e1813101ef220c04f864b15ce03dc34340c5810602d40488073000616ec44185cd0ad602ec0e18371018a3d1c3178c030b5e1a2c575815b011e14dc99140c583860ec404f83850502094a05dca2514463c2c50c408381220494681926f010629540e48a3e8107024468180030b76002405d808307360ec468384a8817733f400140b58122049400180b5018a034410085bf0fc22a241d18a368123000c2dd8091017604cc1868165813e04c2099c0030b7602a41cb81c3025e04c62ce8014825f027c3de8559225612d205dc0910932000c05a8ab9001216ec05691730ad6262c5528a55147e37fc17d82c1196607bc40b83951f360dba05ac17b0005024600185bb001202440628591061a00d404f80150b9a17242b580b50eba02ec50c81ff1495027e441840522ee40d468e809e818b16ec0548397009e032c1b880a68123000c02e8591001216ec04880ad14d217342e4856b016a1d7405d8a54816b288c0ff8a76815b220c2f081930bd20f1c341850b086d02462dd83b10b9a289c041c283070901762dd80a900ba0e5a015c18b0a662462013c395084e119c179860f1ce500961b880c4800720740014007857a08d2001c883000e009c0418003155a009455b80910cfe00ac51780db0d0223e4085884714e2148c3ac8e6904da2efa048c003155a009455b868f004e001c039856114b900960018027000e009433f822905ae2412012c003000e009c01a808300121294556827d14ba0bec2b58ac513363e8440b847b004a02440ab83ff071e1c9c7398133148d024605a858a804b000c0038027006a020c00484a5155a09f452e82fb158a266c441882f06f60ec409888470eb2009452381ef1f3638a418f8e6f0a59009601a856b02960b6c0ab8f6f145d000e0038027004a000c4c18aa715461e6442780910cfe02b4511856b094a3bec06d8c8f194e1a04282810b14ca0bf449b84d881232a9c5518bd10f32020c427819b130600244a28a5100e645cc6ec8cb31c8635142528427120204bc2454003804a001c0138091015a15ac056827d1f4211ec085801505fa3824001868f077e036c144835f1919042e44183b107a6032481a884706ca080c08540ad8bc207dc03a80dd02ca005204fc131051d0246041888300122d84039856b04fa1cbc8b98dff094a)) (q (ReplayFast.packedGroup 6 0x1f8c25986d508da095448940a1810e3d94156409f8ad23c8c2358e1900cd024e44581c320ca0f8a00ec2f70f1a222c1b28183003a088c78186e320ed01f609c8abc80eb05346ca82ba80e7186422390f4805f0d7c2e48a0513fa323c6538817087a0bfc180815d08620c741d3802f106900c62e4856913fa30b42368a0506be329c074843d086203b4171853d006101be0408a6880cf2114167405d8afe01aa027c003059100d62f48f6a80670ebc0b2402180062af2008c1530cbe0a7c3334003903a220c010803300060e040278035069a00241ad82cd03860044033811e8023345c33f805d1106032400181610042211c64d83b708b60564049803d18f6004489d4035809e00cc001816100fa02841ba806f0ad20c1c01a807280df000c06e809f03460bf42f0807500260ac43e080bd06da2efc1428035060e312c349869100de387431d8136814303742f080750026220c42180a106ce2d4c163834281430374001809f03460bf4010838103de3234166407d809e00cc001856b00fa068c04f80a11a3a20fc13c8f8e81430ec400181610042220c085884706ea2bac3bf82fb177e0704828828506ee02842ef812e8143027c3de88830762211c57581c100421dfc828815904ae310c29b83f880fb00cc001804f0f8202f4010859c80df0f0c42a8e1d0f421e7c09b405d907e45ec441802103860d9c20d841504063e3c421404f824600ce4418021006604e43b880c300fa02b405080c5009e28ec871856b00de18348bd8d1d014e323c17a8a1702e2105c91e83f300ba399c51b8be707de49f2037c0c30ad602b400a87711106211c64d839b09f237fc7048cc906421a44260404f910600cc09c807d014202b400a80c30ee2013c556856b00de18348bd8d1d014e323c14382f514a2288c0b88417247a0fcc02e8e67150e2f9c93e902914ee111c21e82a3040e2ef2037c139155a220c056801500fa030c3b88847193601bc1cd84f90175031603e80210dd60e0c82e40bb8b7615ac17e89831c1212946648e4906423b4418e81e501aa288c23385d5085635dc543404f806602b40278014814f347417a917b11061dc40b88417014e151c1ee86771fca0942056c7710261013e03e80c30ee204e4441802106f60bf402785bb00de45ec68e82f502e2106c20b923d014e4a1c1f983770666399c5f380a8814f220c2a3868b0aba210a037c7711106211c64d85631f221a0c0de86750816278400940338476008451f8033014201bc55240a180421aaa037c709024a00546ff8e6903de39246648f9b0736167c78e831a8067008451f80331549010e2028013037a1052019c03306520024441882f0e12029c08b81c300860dec1d884af03de0bec02e817b13161acc13e84a51f360c7c364833105c60a44737840880bb070c44185d506661b8c2ae8ae704a1010e01980a7065200246838a690ad6013c2dd850f0086384a027c1ef0ad61c246ff8e0904fa392416a83228087070c441803b0aca1c7c0378d1d02c63b4a019c021147e2a94019888300860ec452a83670825010e38480330386220c0108a5514d21aac0f783670b4600ec6e28a7b18f2112c54584a70eb24cda019c021147e00843558033154a29a47b48a26806700840288aa514aa289c2b585cd07a626d40af85650b9a036c1d88883191e18343138163173a162c13a81c1028a10ec257841700261fec2a184cc80432074027805d008600cc0108a93149a04e422f82fb07150086019804f008602b42b88021157e11d422f92ce8043008403e81390142055a056c04f00860d3c0618abe8067013c0218033030e2afa021c04f00ba212402180ad0042028406282d1024a02ec2b58133151502ee17b88810e4234d409e80bb107e0aaa099c633085e0faa092c3b1062a0c6a062c05d015a2a2c06286330ae202b4027802100ba212402180a1085e482c52a40c5815a013c42480430142008417b888100ba178468382d124421c8469a82ab0026180c09940a19102028205dc3b102de10146cd8012815b010c0568849009e220402e8771024a03145448a530b7e030c2b080a101750316021804f024a1dc4056805d0042453c5b080c308fe0314098c09f0c4e15743d69104818b15ac0048d07002a205c5de87e1042a18cc39840c38ee2178418d8e5700ea0ee47f281348087013c06180c5237604c4021814b14cd010e062805d1516031402780210262010c53d414b85fa0642098c88105ee0d940c1802100ba17841ed80130aba18041f840c5830e013a061c36507620f4c5f140ad809e01f411d40a18386028400f404f903a017400183070ad2013c14280ad06ca05843478883019238240d140ad80ba000c0b0804f06ea0a1434782fb17660c1a049c003050a0c1c1b683371ca21f0405e404f809e1654001804f012608ec19b822706ca117c05e805d060e16f46028d1710860d0406e84631aed024e001805d0159013e06180930bbe013a049c0030476118406183710386220c001816107fa024c2f080dd00ea004c175841b0832019c91e409380060174183856906ea0bec40b805d00060c1c22f80bd0c660cdc2de856906e2070c1ba800911060db4349869101260ec420a8385077a1df441f88550f42093a049c05d00060c1c05e83370b7a15a41b881c306ea220c1bc836d03460f0c35080c52116) (ReplayFast.packedGroup 6 0x8404d803a806700a400180110066016e2018ecf0faa01aa01dcfe51116004c20282ef01921e0c0994033911617540e1813f05de12bc6a1839b1fb23e42014c88b00060dec008804f0aca1cac019818702ca00ac0af81bb0c6600843b780c501b20a9c0c481570f2e1bf47b38f55073e118c01481190c1a10ec01d81928057002c0154033809e000c008803307ae013c32481bd0e56222c8378c8107361d6420b82a705ea2be469e812d03fa114c360403380561cac0628493111632043ac84970cf100ae395888b006600ac0a4805100b6023c8b384070a29052601985d10e56159444584d10cde11f410e801305de0322047c88b17ce070c25786e2805700cc2e8888b03f20bdc3c6821d03822b9c0644003828a000c10a400b837a222c2b28256800700ac0de888b03120264008804f0d36091c17e8081030e05942b5800b02c2022c2e48d1302be1a5c3278021094a1dbc095816f0baa041434385b70006023c0a4848c8257036c6538c8d0642111c14a82f3065e234446e81b508aa07ca005c081111606f42b282570376057c0b28187001618340108c4918ce1dbc066816f01b20a9c2ef8be702ae1e5c0d686b502560d9c0ba400b911606f42b2825702be1cac01d8f710d1208a40b781af0ede3ec4005843b00a213343608dd70dfd091e0de888b0faa052c4b982470aca095c53085bf00d5095e32785d10d1500ae015814484ab031411d42518e56031455f4235818a0082015c011046a00ac10a825104a705940af808b02c10946040824f94ce29840458a5e8057085411a8011009e093c0c38165029605842b585c900421294062872d1b8a055c8e8817518f205bc06d8ca7008e0274223802b01ed093e11a80110faa0204123c973021201aa11ac04f0e56031411440338ba215944458f710d060704371878305de1942008c04f006608d412383d70021091e4458715134a091c0e0824e848f222c38a89a5048e093e3c18805100e158c3eb4247911617941d786590ca908f644581f922ce007a11ac235006508de16080f10ed908d602782338452015644587150526178a019c03300aa013c06e823a8303115c229916724e620ec0a6932d01c103a617d84b080670154027803301ba2afa03ac60d0cbd00c60e880308067015402780dd155e013c02a80dd006601d407480211b8a132c51f86fd14f62a2c133856908da30b47918a5503a203940938031144d049e1e9888b03860d9c6789065024e1054119818113c903a602a804f01ba0084027805501ba00cc11a805100ea0e5c39585650926222c34d8355147e1bf46488a8b144e15a46a08c491f62183421d8963099a03a423185991cbe0e7c317849718721e0a11ac88b17ce070c01d86010c06199c2c0801281bb1dbc206840501ba3f9432f81378bba032c333407580aa013c2f4823500ea04dc2018033004228147678355046e0c841d38a3f14f6289c039845505e6410211bcecf102a162430684c5011e16e4072823714f63fbc5134237902a204c51a802f142d00ce0fc872d0066459c2f287830cc504de2f4888b0386476c2ea86870ac615743339167080a3e0a03ac5e90ede01d409b92730bba181202ac055042b050c0b1405580aa0512037c88b0e5a0bdc0c180c480ab015403780a9009e06740b2816102be07b40a582150df63a1473480211362403431e814b030e440411b842702ae3924179406f809e0674010888b0e5615943b780c50ca206f430182f50cce1a2202ac055004201540374235911617a45aa82350bca1e0a02ac04f0ede08d42c8819d02ca05840a59101046e37140ab91d100aa05d43b68c791fd611540b742378ede222c39682f720be03143cb81bd109e0ef40d58365083108d644585e916aa194417a86668463459c03c827107cd00ce17b81f91116459c32187830382196401940c58ede0312115c23b034b1c543d485e30ede0f543a889bd091e1b0456b84d2826f01d40d283af22ce0d4c27287af026d06960d2822b05de181a0d2c075045638342ed8607034a10143d782d881c7211450280af1b8214f416740dd80ea4cac3a9875106a6038c13f84eb075e0372115c075096e13ac354422994d202040104227810205c2111cf1f07b64a82001c0030ce101ee001807a843b000c304421b8006188210bc0030a49005e0018016842b000c20742038006169a0fbc003234d07c6001822a83df000c95a41ed80064a420bec00302f9075600192ae83a7000c26441cb80060d220e4c0030fdd06ee0018534836f000c1cc41ab80064aea0c9c00325a106460019264830f000c4cb41758006296a0b8c00306d105be0018a2c82db000c561416580062ad20b1c003159505860018a8082bf000c548415980060eea0abc0031489052e0018a6e828b000c11b4133911604ca09ed095145d04de30384b6826b000c17e82fb14de296c580801680fb000c03e4133a472131c2b18cfa8117170c04540c591163f9440288070aba0312048c091208904c60018e19132e425452d82fb1efe309c5b7842702da0bcc1988f60825f1d8430a8832824b18cc2bc41238cbe047e13187c28217020453540ed890e17fc8cf40958ae218cc72d8b8b108a0cec04a40dd825a004a064c1c1006503161778012818715ac0eb40bb90be1f32056c87b16020082053c84f033617240438f65057a)))) (q (q (ReplayFast.packedGroup 6 0x2ac4000800906be28a4027810314fa02045358017212a2b14546808b012d000611c804b0006263c558804f0d36020453580991452036c0358a05069e2b1400080b7151a48cc6338e951a823ec430680c300c21bec236803080c3113c030891b0242235c7fc40c3883a11bc76685a50c5e0394339821f06110006001898f00d60d3c5628a051452013c34d8a5705f602bc160805500021bec03980c50f75000671482c1015e0bec50280db01862f1c3d1852f000220442b7856d0dae084c25681f28003281406d8c8f0b16205c30c8001051903163d182991a8a204434a8b5100dd030e1b9839511aa228c0c68c18816f0d941e991d90446139c05f848301a610e200bcb67002d0266001804b010229ac027898f00d6025e55c809386e2070c219877b1d8e199c1d7826880fb0dc40e1807c8097000c2ba80031562024c355810b06f6290437e898f00962b141a7887b074a0f6452b8b9b05f6083c94c8a8d1bb22c3c35a859701e6164c0cb8d8303a2119c48583d08097045c0018ab101261aac0858a410dfa025c52b820f10ba02bc1608827072a0b94451824b0096124c0414097a12a0802049c003009e0804001857506e2070c041807d8e660c5c0ad406f865e0c7446e81f3142a119a034c2131a8a0ce407581a080ab0e9c41a82971051014e24e87e28087184473980c28073108c26b402b85e61c1422187e2803f11b4200401184b649ca001c01f0006004400491bb01fe0d6c166804f0476004438a8003001246ec3d485e3034a3df43b789bd19b21b044e080691421007e0088003001246ec3554011803e000c00882cd06b60e0411d8003069a222c00482f7030605c47f2808103460f4c01c877302650046008801f060e013c0158337047616f41bc81710faa020403580dd034500ae0018009069a013c00f823b0e562f9c87b80c4803f000c1af86ab003e289400186ab003e00241a6802b00de4c2201cc3d3016d00ae001835f0d56007c0048a230d1e1bbc1af816f069a222c35582f70306085c21483d3144e1d647f28132803f222c17b800300122b3400f81c310860f14396804e803b132c03540118022000c004834d01260b341ad8381009e01bc11d401180060d34445800901261aac17b81830faa0d7c0b78967009e1cb40fc801100a6100c1768da30dc6004c03c806b0aba179461c40118aca174406c800b003a1af4124400b88f211f442191f28007000c112800300fa000c00587b107ed002e0058011000604e41a7802b031e04e4557813913162a2c52a803905f62f9c317904905621cc2015c003027211d401581bf159900e6557898b1516295453d8267147d00ae53483551cc900462a48002801700e4001c0110016000c0b18611005648aa001c00b00061b0c00887d500a200ae021802b0022002c001804f047a069411d80210faa05ec02e4051872e025401d403d8102298201dc56b060e057c6738a1e8057002c02780030e2a004444591bb005600ec0de83dd007a0b440218051030a087427e85630a321a2c16581ad1a4d01460de888b1f2211dc0d49272807b013c001800b111600ac01d83dd2376014438a856503f6010c0d285ff1a4e00f44c491bd112649ca021c04f0466000a01dc715134a463c876915705a2004c242854323161a0c345880502fe1e0a015d1bb1116070c1b3906500560264130402b8e2a269400986e122ae15741168485100a22d43c180df0b6100a61878a5e8017013c00180290056002c16681711c66068c324822a80170044001804f0052193c0de809711161c545ee800b080a192401d8bff034a13dc01f837700860e6c1d791670ac6040402a87830881015641b838702dd00fe0878d27029d002e027802900161f5402a803f0041023e06d858b18b2323201fc64f0c8e02044b9806a8057025c38a8bdd066500a6445871517ba2694009866b0aaa34ec2fd8f0d24061b845fc82ef1a6a42ac2b18dc50f0605f464f83770baa00fc0b9400380520a1405e80030022013c01583070c66023c4d88336811f05c43088307011e319c166408f91162f9c0e1823d011e06a411d83d70e561dbc99583050d82115c22983a0811f1cac12a402b805205c40018011009e00ac047809b859a100c84b408f84761dbc898813f07ae00ea019c1eb064d00a60018011009e1f540148ab7133600cc5498571013606243248a470dfa03245418dc508da170c1338a5d167e3334072808f024e28ba064c57102c6159439586110b7e49f4647843b145e04641548be681372a4c2b8899b02c62adc1288a83199a03943089029245603340e1823d0b62291c1b3826714b9023e0f18047041a3d6c36a40338052058c001801100660f5c01d805b9d1228ba019c029009e0044001802b1506058c44586110ad617246478a2f212a070c11e813f094a27f4739858714ba291c257843d05f60e6c2e2831e805300443ea80290066094c054805b011e022c4bb806a811f25ec035405b930e01aa019c02900060044027869b0066062432483d70076016c0b7818702c2055c06d856b191e329c309843d1922026c22a403b8c9e06f444585d5020a476c34381b10ac605e410e40338052000c008804f0d3600cc0c381610ad61724252803b02de036c653843d011e055c22a8047192203dc0c5809b836a04ac0ae88d2811f1cb411a403b827e) (q (ReplayFast.packedGroup 6 0x674027869b00021bd47ae8031025e13c40028bcb063a014c0258571073e057440b80610be201043e08a5480c32f2c034404b86f6012c0304053806206740218001009e1a6c1bd804b00c213c40978f5d05e600043cb819d0bd6014a030ca930f822a2a002c04f0d360dec02584f10dea04bc7ae8329002e2a4c4cd82f305c60c7448488bb181a00145238053073e3d54233826f00c20f3c0518631084e0b7c10682c2814715c44cd86f50c3e028459f84710b8e1b542d480b5145d028621382df055901862b880850c6a04ec26b85f6800b13c47ae86f5025e013c00b899b065e237418e82f30ae21a6c11c8053073e05740eb800503e601bc1918a2f0166040c6668a8280a71e5c5d881a10c6a13ea025c4f10dea04bc7ae879916ba46e48b9884d033625ec17982e3065e0c744848427118e303446e8cb310ca084415e804b0d5e12cc0f988130d2a0c7c19184d710623722018c001008606741bd834f00a600c45238a931336018452e8c1f05f61ad407a8273253101861a780311336010c5498053148e00047ae86f5033a013c34d83d31d22281475a80c50b7e0b8c032831d123601847aa839f02ba119c1518e73261e0c842278831136230b40cc805680c30d3c3cb8bb1034242fc0c48785002609e40ef403180a60004021819d06f6013c34d879916ba028419482fb169a018435a803081430dec26586f5140a3d740628799109a066c48480c3079a0af497380a080c33d7437a896b146e281475a839f00d1014e1a780011eba010c0ce804f0d3608e40298a931336018452e8d7f1d6a370434a806880c30d3c000804f033a010c029899b152608e47ae86f50d360f4c75a85bf00c20e7c64a8069865e0c7446e815d17661a5c15181f3064501861a78797176242fc049808b0c1a48aa029c2391eba1bd43cc8b5d009a0bec0578d7f169a3ad4015404d8f3221340cd82391eba1bd41bd869b0996031447989091276030c0f483cd0c7616fc0538c950559010e000804d00860184529819d06562adc17d812f22e635f47ae8cb3058238b2021c19d06560134030859106f6000437a812f1eba13c40218069148e307c4cd8a5d041e0bcc17d83351212247c0cb83d104e6021c6b18f450daa014c0fa406989e23d74097879922e6213431c806905f602bc5a687ba80d325bc51882f31212012a021c4f11eba04bc195804f0d3608e4051899b14ba0c7417d8dd900d228bc03e8a830b92010a034c2fb05e61bd4034806e814708e42788f5d0dea04bc1bd869b0f322d748b9884d0c72028c4b7876905e6028449d80a681473d7405b404d80c216440ce800100060d3c064898714a62adc0268a3d10ba32cc6bf82c10eda0ef45578eb5018a38b41a884430a4245d43ac932309ca459c1c880a30725034e1d684491a7a19ca026c0610192294c17d834f156e261c2c880010472034c51292810b9a036c1d483a7046e0f2c1e48eb5018a228446883511ff200ac090870d0099034e064819d009e033e0498aae819317a40ce834f00c20dec00086f51eba0324069899b148e297460f820f05f64a646bf80e5032e09cc5938f550daa1a542318eb5018a16dc17188d10b761754218818d019e28ba069c59106f600c65ae86f50f3221340cd8f5d1d6a281404c82fb07922d343668b21006103260008f5d0dea06741a78061009e1a6c11c80c91336297417d8d7f208e024c5178e291d6a031419780690e85032611c8f5d0b220dec3cc8b5d109a3ad45028099016f0bec5a68030813325bc06280c280c30674000909500c228947449095144a005c55b89870b9a036c05b8a05018a28f44688ff908aa046c53c80e508a101860ce9095009e005c194837b0d3600047ae809900c213c4097805b00ff1bd43cc8b5d1df6213431c876904220af425988130d2a2d3417188bf009601bc50b40618002067404c8f5d212a005c030899b148e28bc06d8eb5140a32441718545191e183455f80458bd218140a6807f008a076c11840618dea42541e983290b220dec3cc8b5d109a01840618ecf018b3d7475a8a0505e5030e0cd890912760fb41e640618bd2100c0308cfc81333d7484a83d3009e47cc1ed8223083a1b8c2418eb5140a16bc2dd8ecf063a057402180b7081a0d52048c20f25321ad41598b0e80d71404081857680971bd43cc8b5d109a18e41e6808d041a02847a2849d0da900c637a8799196600aa000c0031562012c0008a4102160dec0188a2900d62a340748a57002e2b1474a8ab9013202443d28e5a8133000c5468ab114ae005c5628e9507a648cc6338c6b0c1a01cc045c65f03b6004a039c37b056242fc3b48f5880d7000c0188a2915620004355810b14821bf4025898f01b601ac648834f0bd22b1455c807314fa022c52b82fb041e3f8c0578b0f104e109c07385530d61022e1e9806080e7036c6488a0508aa01cc7fc88cf11a21514179853d005d01865d08da7050203042318479217e09fc08687971bd20f9c36781e107363ea2018c00315620004355810b009e012c4c781c300622a34919806b069e2b140718ab914ae175c1d783ad1d8e103420f4031822e000c55880010d56290437e810b0096263c2c885d5212a295c17d820f10ba4a646bf8b0f01ca065c035834f0bd22b142db80af104e118c1b984270da6231417988111e9218642c440018006) (ReplayFast.packedGroup 6 0x40058157000605b40b2800502de013c37a81870406058c426884f033601140ba803d02be46e480e8012808b0d7c17d820f0842209c58780e70d6100f60008163000605b40b2800502de0d7c101884f0dea21340cd801f06f6002c0ab804f0d360ca401e8efb0ed23d9443282bd048a140c14b807f0b9a129201ec1630406213c1de80310041007e000800b02ae000c0b2800502de064401e802102be2d9c07481748017000c000816d02ca00140b7835f0dea007c1bd800b02be171c022834f10f6005c2b883f5026a05d40ea881704e603bc3658d2e808b0004002816f0016057c2e3801f000605b40b2835f009e1bd40c3820302c607c442691b9203a066c009817501de03c46a28d2f0d960a6a009c16302da059437a80128017007c11c8003000205b40b2800502de1bd42c8832b0406058c426884f0c5e066c005817501e235140ba884f02de21340cd804f0d36000c0b6818703de28240a382950d9a07cc5d188db11ea014a005c32b02c6213c1de837b0dea0ca41b28223068a301429080e5040a1da42e680f70daa002c046849d02c1007e0008165000a05bc0a582fd003e0d3c01e815f0042171c2b88b67102e05d40e980ef04ed00f600088710041007e000800502de0d7c001816d02ca052c6178239009e1a6c37a820302c621344278ae52202066c0d5801f02be171c80e803d071a23c4496805309fe154200fc84f033618bc11c86f5001605842e7801f071a022446788f111c63fe402981952149007e0c38ba318de14bc25192e90a0e1bc2005c5d1001616ba002c003000205b40b28187000a1aac0ab801f06f6011443d8017065604d40ba809102bd011600f8003000205b400286ab009e055c0b286f5030e080c0b1884d109e18bc0cd804502be18cc80e86b5002605d2022c5d5212a05d41078d67161d007e001800102da00140ab8165030e052c0c882fd074a05d494c83c1004221c40af89d10d6a1e6c1ab4005800600040b68165030e007c022834f10f6005c195813502ea0014025815e808b013c00f80030002080c0b1804d02be213431980448027004c010404d8002058c0018203009e007c08b816d02ca1bd40c38591068e00240ba8b5d109a0bec0cd83c91a8a01f40b085c9008a37648b984a501f2009c06a8f9b052a0c82022c0930041007e001800102da05940c3814b05fa007c0af804502c60d3c0568175000a012e0b08dd90cad0116000814b009e007c0af800302da059402281ab16b9011611c8329020600f40b0401f8386000c000816d02ca17541a381751c86058c43d828b000b0dc403d4001800600141a68009003e1aac1af8a250386000455b887b16ce0f7c39f801703ce429c17890490f1202ec0ac4001803e001400486ab06be28941a38a8906520004027806b0102407453380cf0c6615c4822833b009500f637a81552202029200fc001000a0024355835f003e00f4022804d002e28bc549857100d22ab40818a83199a039478f40698dea1a3c3ad8428809b0cac09e4045800a002401e801f06be1aac0008045009a01a48dc8a1e80d30ca408191b909e23d744bd8a731f3a1e641bd86f5109a213c77d86390ed23d9428182e31272029a026c001000a1aac00f803d008a1e640018e5b03950116002800907a6425411191f32612192c24184e90b5e10e42b586110b76330a01ec005007a00240408a7116ce29a201ec01f000a0d7c1ae8009007a01140264053a5d207a43f1404d8d56020410b8103049d0116040845c807b21240018044803f00141af86ab069e007c01e8a2f009e010e0498abe807b0014004801f06be1aac0008329000600f40278799009a213a01ec3d3069e4254513803103ed007e1a78143069e001400086f50012000c3cc8043008a00f45e8863d0c761aac1948081042e040c4278a5f003e1da2022c081227d010e00485e91eea085a009c3bd06f60ca4039876910ca1d640094031808a199c2ee84fd019500160ce837b0002010c0028a89006215c40298ab710f60f6400b8a5305f601a451e885d102e04bc6be85ed1b16261c0328923010a0cf448688cd063a28f417d8571015e021c1e88c8b066a03cc1038141057217da057c98705e628f438782fb1c5a028410482df1e96170c051cf4d048a03cc2e240858ae2021431a80f51bf216a42e18f2680d300140ce8053156e005c52983d910f600c4021800104720bec5448571130e04bc40b8d7d1eba0bcc030839b03ce28942bb836101de1f2c2d28f4b0ba5018661381671069014e0188043000a2a24319884d000a010c0188a890c661e5c00184fb24dd012e42287688063010c0028a8900020c440258a53140a00c451e885d196640746918d411c5900c6000804f000a012c5298a050622010c544819d000600c4426863d0c7632cc6a08f5d1c5900c617d8311151249bc0498a25162e0ef4018404b800a0c440ce834f00862a241bd804f0002000c19483d30062012c51e870f109a4074427863d0ed20ad415887dd0eb22abc009c40d2646004c272815324e5012e001804f033a001418883d30062010c5448001109a18f46a08f5d140a08e44c3833d05e6235447981b500963f343868103004628942bb8f28809708e418883d300620d3c0f487dd155e1d64206843f2646139400840318f2e49bc85f8785011609e433340058086))) (q (q (ReplayFast.packedGroup 6 0x2c001859d002a01240288f5d179601541608cb31afe02a402280598006498c917806680ab000c3118bcb1eba1674000804f149a13cc5258a4914622c0c4fe8845018a28141a882e3109e015c52a83bd0eb2103408f841f02a601dc41e405180920054002800b09263d745e5804b058232cc0288045808a000c65982c103b21db406283bd06a2110c213884d0fb6148431787591516107c3fc807709da034a028c0030072498a025ca4d1462034438780308093005400580030087295c020c2fb00062a344c78201246635f46e0825f0a7a403c1674015800600142ce80010056005201cc003260e16745198f5d0e1e25cc24985bf0063281404f402b86ce070c5db82610bae45848b3822d0bba02fc45a401786761da2002c0170002013c0058003000a2b145178a9301023d745388071001a297498e8a8305f603bc6c081111526171c74889fd016225f402c80f6800b005c0058001009e00147e586c3072e00ec2b5857f0c6601445c580c504850016000804f00623f2c015857f000a32cc025805e800b000411c804f0e3600c47e5802b007210bc7ae857f149a292c50c870d1606031475a8a0518ce019c002860d0562022a01cc42f1eba02042bf8d07033e297c50d8a612516403c7bf87cb0e1a40746c08b0f0112109c10288f705e635640f48502805700040278fcb006208e424983970afe3d740628eb5140a23440118ff91e5228640158a1e80630004027871b0006263c1008a8d14520204535807114ae0bec07782c10f9603c46c08055161e08146ac884d0c760afa00bc0010016013c0128fcb0472000c3618017158a266c5418a5d15261c3417d85c31afa02047ae8a71008615c40978115039e0184179806505c6247c49588c7010a109c6c18f4b1ac603cc3ee814110623ccc2fa40178002002c02780251f9600c400b80378afe004c0978a4d09e615c47ae84f1008221141798350802f00c4000804f004a3f2c11c80810afe005c7ae80c5140a024c75a80050e1a292c0158a72800b29541608cb30009005e52f870d002d00c600086c30006080454680950006013c040809714d5002e00580090d56000401b804e8017002c01c805d0062016c024801385f635f47ae8bcb0025029e7b584810c9e3312024ce891431002e000804f007200d420180310afe17a402e869b0b2202047ae800b145e2a0c52e8a7101b6282471482fb1afe031475a839b11a20c740c6808711b6046c0f980e5038a071c2dc8335090e0ef407083928017100c040857f0002013c001805f0c4601241608cb31afe031400588d106a2109c7fc884d088631bc3f18759014e02b40438a27026e048a056ca1d018e30dc71440a79436021c52f40a5808e020c17980998ec2153c419850504d5020e1a884271c0e2132024c0c50091017e2018f5d0afe08e402f870d1496287406382fb1b02031475a88d100463fe4090405f847203145028049058232cc0054049940a23447fc893b0102286406d811b00fe02640cc8b910c7d005e00b8a488073000402784f500be0174018803913362a0c52e82fb025e35f40408f5d00ca0cf449588cd0ad618442e485870b12108c6e4852b093500e60018001009e13d4024859d025e45cc7ae84f1179600e4009ccb30582004a01cc4f117963d7419e88cd00ca24ac52585c90ad6184483780390b1101260418048812317540898332810718442b591730b8201d60628cb30582109a024c1ff06e21754525856b0c2217242c48833019a29543ac81b918f6012202fc0010062017c0408a7100d6297202fc0310006000401a804f0baa0f1c24383e5133a1224196805f0c462f2c158810501ca01742ce8075010601ac1608b0f14be28cc0628351084e21342218e07047e1f8a041c3c70912292499d86bb023e295203ac035021201ac2e48a4a80bf0dc438d82eb04410176018800314ae2b1402f805d1d1228a202ec0030062295c562805f0002013c02e84f50105017e00182fb131e00040278591006a17a40408a7d14d601ac51485cf00be08dc06d8a0507360e9c1de83c9079638a4052833d05e6235421380871ff22e8c520811b0e3601ec07285b908c601d404840a58c32041a03ac98f067a23547fc812109422ae42c7807518f502460f085cf0d36128c21d8423088e1b040378759039a20cc2be802e80f71c6c2e58cd71dba480c096919e80d717541e383e5090e1224082899d065a101413d933b0722078456e40318002013c039806b00623a2403d407d8c72014a03dc967145e02048b9856b0c2204bc41b83a9074e007c032833d080624ac466906b0073161c6e48313007100c6000804f00e601ac01b8035010201ec2018ecf00fa281406288d1010e28cc1e98031147d021e06d81dd08a901fe4688ff9109a214408d819706a101f652f83d3006229ea03dc07314360f4c0188a2680e700dc185406b8002013c01b8003255642545148e89212a28a41e98037148200d40188a7d01b63fbc072867d1a4e4b04076406982be1b0c249821b1e4e3702029cee310a1007e7868e55003d013600080030ae20b12025c2c1008b407401ec0c5084d00ae6598318803f120438c8c45056e16e200bc2c101e235fc0054013a2e604bc3dd400b9eba031475a800586a200aa000c00102ca00140058157003e004c00b832b02ea083c0e94013803e) (ReplayFast.packedGroup 6 0x4001836d017a002411381a3060e0a143cc81b706f205c400783810d7e002c0098375140a213c1e58f37018a40740504013a2ce004413c883a80171774005400f800a199c005916700f200360a68ecb0115002e3bc837c80130004001836d050a06dc003800d001600240b88375212a026a006c00300020db41428007036e002c00483750476000400180bd06da0a143cc84730c5e174403685b30b5e0a04060847904fe3c2408683e702ee0062005c0010476002c00683fb0c15003600583ad1b25002e2f4836a801305c405e8379001218dc31c803080132f4405e400780020512002c77b087d0006000845f000200140038008800b00140b1800302da000400581570b3a00340af901d002a05d41608cb3084e23a40dd81ed001e004c00b400f82be370480e82c119660e5449086c302c23c9c619800e802f1c3c17d81a71202005c0318389204a111c1d587e50956090461340178e1e069c483818705e6187417081eb24fa0cc4126849f0fc9003e387815f05f6069c80e82c119660e54490842712020e340c386c3092601a400b8063071213fc1d587db0fca309c425800e802f102417082f2802b000c002816d02c6002c0ab800d02be40742ce81910002013c0c3832907a606ec0f6804d108a00ac0b781930392036c282860d192200540b08bf5087a05ac08e401588761c3c34d84930e3200543d08f65109e1f7415e87591c4a091200ac4270ed22454428884f089e18bc0108797083a37c4339400d800600140b6800b02ae058c0c3800d02ea0bec1608cb3002a45cc2b5801702de07bc2e68ca703d607942528423004d005e001800502da002c0ab8163001a05d465982c10e1e00548b984270ad616740c88001009e061c0e185d509ea05846e285c9181e129417982e103d604c45b7824d048a152c066849f040a04a44928fdb02a10056002800302da002c0ab8163001a05d465982c10e1e16740c88001006a01ac0b091c902de07bc0238a0903d6020c0b48901075500360008003000a002c0ab81630322013c03983d302de007c0b085cf008e115407b81b301ca349c1a5822f12aa1b8c243803f1d19002e000804f000a058c001816d0d8608e47e5817505f6002c0af81bb1766097c7918cb3084e022447488e30156052c010800d004a024c0b08013a08a138c6078458801b07bc0e981cd0431002e0028001000605b40b1804f1f9605d417d8187014e05841608cb30b92002c8b984a5181e109c179800d02de07bc14a9032801b1c6c0488c070041002e0028001009e029c0b085c9000605b40b18fcb02ea1c3465982c10b220bec38d876d077a06ac035816f03de40cc0f0839b00f61e5c42686cd174631bc2978c230945001600280090002001e3558fcb009d001600580030002013c34d80050026001c5628a2f13362a4c52385c7010229c47ae8e9124563a240628fb101b6281475a860d11a225a40328087036a246c541811b089e0034072841d1d9a0f4c693862f0ce5001e0098005001600540038397007615ac00e8b8b009a00e2003c0150016001400980030b3a10bc2788ecf002e04540978f5d006e0bcc0268a1f146e29cc023807d000d005e5468a2901fa15c431983f5024a2e2c00b40158002002c00280130052013c34d8003072e3b3c0198f5d004600bc00a8039a03a3d741cb8ecf092601d40254031996600f2017c39700063b3c0278a1f149a28dc0ec82fb058232cc6bf8043018a036c7148eb50e32109c03f8513011e1d646374023800600cc7ae83971d9e0004027869b065200e401180158c460b440178031192a3b3c00a85691a82019c42282e30f420cec7b2808d109e015c317854b057a1d64513824b023e127c0de81510869005680e8047013200541798006805f285c51a8f0f005e3ec46a08a051026109464681cd00dd008e7ae83971d9e124c38c8181008a01043878a17018a350446880231ff23ca2020c493013e0102022c3a901723642020d01d1e1e2814033846b011900e61cb80031d9e167450f80c501b62814468807f1ff2030c08d884f03320d42019c39700063b3c000804f0d362a345148a41246601046478fb101b6350425f8a570c1a0f4c019806705e6019419d88d1123618bc7fc811b01ca349c043844f083a19ca019c3a7006500a60019263007200a2021c42f1eba3b3c50f8a4d14e628dc17d8fe3196635fc0524029885e3b3c001859d260e498c5198a1b14be3d7480e8047002a026400382f30752035c41b816b0139001e1a88427109e3d9400340158c7a014a009c0150016000c0098ac513362a4c2b88081025e3d742788065067a24ac46685bf0c2241ac837927d1b920c4c21184d70c62126a009c015000a002c0218029006e124c7ae8bcb0026012a014c0430006001400a81c300163d7401480fb0bad00a600184f10b3a498c4b98039005218cc19d805880870054002800b00062a34955863300860d9c9248bb6802b070c00280010016000c00a8ac513362a4c523870f010229c40158a5d05f635fc0248a830b863a4402289fd018a0b74213893b1e96358c1058641014501260018ac5000a291c3878d7f05f63d740408a7100162a4c4cd8493018a0b7402284271b060282022c00b152616fc7488003158a0014523870f000214844be8703080a03943ac8abf023e180c1f04015800a)) (q (ReplayFast.packedGroup 3 0xc1c319823b00162132001c001000e013c002800306da00340b880bd06f200241ba8cb3109a18dc31c803c8013029c004400d800202f4001800706da0de40b885ef001618e4062835080171e5c27d400982e218442b58073059a100c60b4007800208ec0278005000e003c8b38009081a006a004c00f22ce1dec7638667001900160018001017a0db41428009060e46e40008003017a002411381a3050a06dc005823b060e0cdc1b6846d0dee1e640028381001e004c1ba820f0da9003e2ee800e800b0db41838bd10c5e024c00282d10cce003c008807906ea07040169194801f1de4272840d0821002e000823b0926) (ReplayFast.packedGroup 0 0x411d87c1000202f40b880070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2297853 : (runProg 6 (evenMask 217) (s2297853,get4 s2297853 0) p2297853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h53 h58 h59 h61 h64 h96 h112 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2297853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2903,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z896 u90 90),Z4004,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1620 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z292 7),(R u96 Z3305 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1780,(R u112 Z2479 112)⟩,⟨⟨Z504,Z3599,Z504,Z504⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1920 6),Z2658⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2126 42),Z2790⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z928,Z4023,Z928,Z928⟩,(R u1 Z1647 1),(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1815,Z2551⟩,⟨⟨(R Z553 u140 140),Z3645,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1958,Z2680⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1488 26),(R (R Z2191 u59 59) u171 171),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3202 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z4044,Z963,Z963⟩,(R u42 Z1698 42),(R Z2406 u48 48)⟩,⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R Z2590 u113 113)⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u71 Z2000 71),Z2696⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3962,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1546,(R u42 Z2227 42),Z2846⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3259 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4080,Z1000,Z1000⟩,(R Z1745 u106 106),Z2427⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3501,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1176,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2049,Z2767⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,(R u96 Z1569 96),(R u112 Z2268 112),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4008,Z902,Z902⟩,(R u96 Z1626 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 (R u96 Z3309 96) 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,(R u112 Z2485 112)⟩,⟨⟨Z512,Z3608,Z512,Z512⟩,(R u57 Z1234 57),(R u6 Z1925 6),Z2662⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1456,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z4028,Z935,Z935⟩,(R u1 Z1655 1),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z575,Z3665,Z575,Z575⟩,Z1322,(R u7 Z1971 7),Z2684⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1500 26),(R (R Z2196 u59 59) u171 171),Z2833⟩⟩,⟨⟨⟨Z162,Z3211,Z162,Z162⟩,⟨(R Z975 u148 148),Z4063,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1705,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z405 65),Z3443,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4166,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2606⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,(R Z1373 u123 123),Z2005,Z2729⟩,⟨⟨(R u1 Z798 1),Z3968,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,(R u42 Z2237 42),Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3263 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,(R Z4085 u53 53),Z1004,Z1004⟩,Z1751,(R u112 Z2464 112)⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,(R u96 Z1191 96),Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3904,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1408 96),(R u57 (R u42 Z2067 42) 57),(R Z2776 u53 53)⟩,⟨⟨(R u26 Z854 26),Z3986,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1573,Z2280,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4012,Z911,Z911⟩,(R u96 Z1634 96),(R u42 Z2335 42)⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z521,Z3613,Z521,Z521⟩,(R u26 Z1274 26),(R u70 Z1941 70),Z2666⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),Z2170,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3178,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z4033,Z945,Z945⟩,(R Z1661 u161 161),Z2393⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨Z1110,Z4154,Z1110,Z1110⟩,Z1829,Z2579⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,Z1336,(R u7 Z1977 7),Z2688⟩,⟨⟨Z735,Z3950,Z735,Z735⟩,(R u96 Z1511 96),(R Z2218 u105 105),Z2837⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z979,Z4070,Z979,Z979⟩,Z1720,(R u112 Z2416 112)⟩,⟨⟨(R u42 Z425 42),Z3470,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1152 71),Z1850,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z619,Z3825,Z619,Z619⟩,(R u26 Z1378 26),(R Z2033 u48 48),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1558 u32 32),(R u112 Z2254 112),Z2857⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3295,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,Z1763,(R u112 Z2468 112)⟩,⟨⟨Z486,Z3545,Z486,Z486⟩,(R u96 Z1200 96),(R Z1901 u69 69),Z2650⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1418 96),(R u57 Z2076 57),Z2781⟩,⟨⟨(R u26 Z863 26),Z3992,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1579,(R (R Z2299 u61 61) u173 173),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4017,Z921,Z921⟩,(R u96 Z1638 96),(R u42 Z2346 42)⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),(R Z4135 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,(R Z2511 u53 53)⟩,⟨⟨Z537,Z3637,Z537,Z537⟩,(R u26 Z1281 26),(R u70 Z1949 70),Z2676⟩,⟨⟨(R u7 Z704 7),Z3936,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),Z2181,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4039,Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),Z2398⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),(R Z4158 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,(R u122 Z2584 122)⟩,⟨⟨Z592,Z3750,Z592,Z592⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1993 71),Z2692⟩,⟨⟨(R u96 Z771 96),Z3956,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1523 96),(R (R Z2222 u105 105) u123 123),Z2841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z4074,Z990,Z990⟩,(R Z1741 u106 106),Z2421⟩,⟨⟨(R u42 Z434 42),Z3488,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1158,(R (R Z1876 u5 5) u53 53),Z2627⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u112 Z2042 112),Z2753⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1564 96),Z2258,Z2871⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3299 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4107,Z1039,Z1039⟩,Z1774,(R u112 Z2473 112)⟩,⟨⟨Z496,Z3551,Z496,Z496⟩,Z1212,Z1905,Z2654⟩,⟨⟨(R u70 Z668 70),Z3916,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1425 u90 90),(R u57 Z2083 57),Z2785⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,(R u96 Z1616 96),Z2304,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2904,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z897 u90 90),(R Z4005 u53 53),(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1621 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z295 7),(R u112 (R u96 Z3306 96) 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,(R u112 Z2482 112)⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,(R u57 Z1229 57),(R u6 Z1921 6),Z2659⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1452 u61 61) u157 157),(R u42 Z2130 42),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3089 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z4025,Z929,Z929⟩,(R u1 Z1649 1),(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1820 u164 164),Z2560⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1965 7),Z2681⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R (R Z2193 u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z972 u148 148),Z4045,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1699,(R u112 Z2409 112)⟩,⟨⟨(R Z391 u137 137),Z3425,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1132 u151 151),Z4163,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1841,Z2594⟩,⟨⟨(R Z602 u5 5),Z3767,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2697⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3965,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1547,Z2231,Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3260 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,Z1746,Z2434⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3505,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1184 u32 32),Z1884,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1400 u32 32),(R u112 Z2051 112),Z2768⟩,⟨⟨Z846,Z3981,Z846,Z846⟩,(R u96 Z1570 96),Z2269,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4009,Z903,Z903⟩,(R u96 Z1627 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),(R u112 (R u96 Z3310 96) 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),(R Z4127 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1794,(R u112 Z2486 112)⟩,⟨⟨Z513,Z3609,Z513,Z513⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2663⟩,⟨⟨(R u7 Z691 7),(R Z3929 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4029,Z937,Z937⟩,(R u1 Z1656 1),(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1825 u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,Z1327,(R u7 Z1973 7),Z2685⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1505 u32 32),Z2201,Z2834⟩⟩,⟨⟨⟨Z163,Z3231,Z163,Z163⟩,⟨(R Z976 u148 148),Z4065,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u42 Z1707 42),(R u112 Z2413 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3445,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2610⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2730⟩,⟨⟨(R u1 Z800 1),(R Z3969 u53 53),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1553,(R u42 Z2238 42),Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3292,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4086,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1752,(R u112 Z2465 112)⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,(R u96 Z1194 96),Z1892,Z2647⟩,⟨⟨(R u6 Z648 6),Z3905,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,(R u57 (R u42 Z2070 42) 57),(R Z2777 u53 53)⟩,⟨⟨(R u26 Z856 26),Z3987,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1575,Z2283,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4013,Z913,Z913⟩,(R u96 Z1635 96),(R u42 Z2336 42)⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z522,Z3632,Z522,Z522⟩,(R u26 Z1275 26),(R u70 Z1944 70),Z2667⟩,⟨⟨(R u7 Z700 7),Z3933,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2174,Z2804⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z88,Z88⟩,⟨Z947,Z4034,Z947,Z947⟩,(R u65 Z1670 65),Z2394⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4155,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,(R u122 Z2581 122)⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1339,(R u7 Z1978 7),Z2689⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1516,(R (R Z2219 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨Z189,(R (R (R Z3236 u59 59) u64 64) u191 191),Z189,Z189⟩,⟨Z983,Z4071,Z983,Z983⟩,Z1722,(R u112 Z2418 112)⟩,⟨⟨(R u42 Z428 42),Z3471,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1153 71),Z1851,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R u26 Z1379 26),(R Z2035 u48 48),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3973,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1561 96),(R u112 Z2255 112),Z2858⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3296 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4103,Z1034,Z1034⟩,Z1768,(R u112 Z2470 112)⟩,⟨⟨Z490,Z3546,Z490,Z490⟩,Z1202,(R Z1902 u69 69),Z2651⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),(R u57 Z2078 57),Z2782⟩,⟨⟨Z868,Z3995,Z868,Z868⟩,Z1586,(R (R Z2300 u61 61) u173 173),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4018,Z924,Z924⟩,(R u96 Z1639 96),(R u42 Z2348 42)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1804,Z2541⟩,⟨⟨(R Z550 u140 140),Z3641,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1283 26),(R u70 Z1950 70),Z2677⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2183,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1693,Z2399⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),(R Z4159 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1834,(R u122 Z2585 122)⟩,⟨⟨Z593,Z3752,Z593,Z593⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1994 71),Z2693⟩,⟨⟨(R u112 Z772 112),Z3959,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1532 u90 90),Z2223,Z2843⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z996,Z4075,Z996,Z996⟩,Z1742,Z2422⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3491,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1163,Z1879,Z2630⟩,⟨⟨(R Z630 u69 69),Z3897,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u26 Z1389 26),Z2043,Z2764⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1565 96),Z2259,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 (R u96 Z3300 96) 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,(R Z4108 u53 53),Z1041,Z1041⟩,Z1775,(R u112 Z2474 112)⟩,⟨⟨Z500,Z3583,Z500,Z500⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1912 6),Z2655⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R u42 Z2121 42),Z2786⟩,⟨⟨Z884,Z4001,Z884,Z884⟩,(R u96 Z1617 96),Z2306,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,(R Z4006 u53 53),Z898,Z898⟩,(R u96 Z1622 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),(R u112 Z3307 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,(R u112 Z2483 112)⟩,⟨⟨Z507,Z3603,Z507,Z507⟩,(R u57 Z1231 57),(R u6 Z1923 6),Z2660⟩,⟨⟨(R u70 Z679 70),Z3926,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2135 42),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3092 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z4026,Z931,Z931⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3359,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4148 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1822 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1967 7),Z2682⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R (R Z2194 u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨Z141,Z3204,Z141,Z141⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u42 Z1701 42),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1842,Z2598⟩,⟨⟨Z609,Z3769,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2698⟩,⟨⟨Z792,Z3966,Z792,Z792⟩,Z1549,Z2232,Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3261 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1748,(R u112 Z2462 112)⟩,⟨⟨Z474,Z3506,Z474,Z474⟩,(R Z1187 u32 32),Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3902,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1406 96),(R u112 Z2054 112),Z2770⟩,⟨⟨(R u26 Z847 26),Z3982,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1571,(R Z2273 u106 106),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4010,Z905,Z905⟩,(R u96 Z1628 96),Z2329⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1795,(R u112 Z2487 112)⟩,⟨⟨Z516,Z3610,Z516,Z516⟩,(R u26 Z1270 26),(R u70 Z1938 70),Z2664⟩,⟨⟨(R u7 Z694 7),(R Z3930 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z4030,Z939,Z939⟩,(R u1 Z1658 1),(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,Z1328,(R u7 Z1974 7),Z2686⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),Z2214,Z2835⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z164,Z164⟩,⟨(R Z977 u148 148),Z4067,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u42 Z1710 42),(R u112 Z2414 112)⟩,⟨⟨Z421,Z3446,Z421,Z421⟩,(R u71 Z1148 71),Z1848,Z2613⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,Z1375,Z2017,Z2736⟩,⟨⟨(R u1 Z802 1),(R Z3970 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1555 u32 32),(R u42 Z2239 42),Z2855⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u112 Z3293 112),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4087,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1754,(R u112 Z2466 112)⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,Z1196,Z1895,Z2648⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,(R u57 (R u42 Z2072 42) 57),(R Z2778 u53 53)⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,Z1576,Z2289,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4014,Z916,Z916⟩,(R u96 Z1636 96),Z2337⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R u57 Z2502 57)⟩,⟨⟨Z526,Z3633,Z526,Z526⟩,(R u26 Z1277 26),(R u70 Z1946 70),Z2674⟩,⟨⟨(R u7 Z701 7),Z3934,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2177,Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z4036,Z949,Z949⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4156,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,(R u122 Z2582 122)⟩,⟨⟨Z586,Z3746,Z586,Z586⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1988 71),Z2690⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3952,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1517,(R (R Z2220 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨Z190,(R (R (R Z3237 u59 59) u61 61) u191 191),Z190,Z190⟩,⟨Z984,(R Z4072 u53 53),Z984,Z984⟩,Z1725,Z2419⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3472,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1155 71),Z1852,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,Z1383,Z2038,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1562 96),(R u112 Z2256 112),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3297 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,Z1769,(R u112 Z2471 112)⟩,⟨⟨Z493,Z3547,Z493,Z493⟩,(R u96 Z1204 96),(R Z1903 u69 69),Z2652⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1420 96),(R u57 Z2080 57),Z2783⟩,⟨⟨Z872,Z3996,Z872,Z872⟩,(R u96 Z1614 96),(R (R Z2301 u61 61) u173 173),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4020,Z925,Z925⟩,Z1640,(R Z2353 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,Z2547⟩,⟨⟨(R Z551 u140 140),Z3642,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1286 26),(R u70 Z1951 70),Z2678⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1486 26),Z2185,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z4042,Z954,Z954⟩,(R u42 Z1695 42),Z2401⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),(R Z4160 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1835,Z2586⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1997 71),Z2694⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3960,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1534,(R u42 Z2225 42),Z2844⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3257,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z4076,Z998,Z998⟩,(R Z1743 u106 106),Z2424⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3495,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1167,Z1880,Z2639⟩,⟨⟨(R Z632 u69 69),Z3898,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u26 Z1390 26),(R u112 Z2045 112),Z2765⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1566 96),(R u112 Z2266 112),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3303 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z4109,Z1043,Z1043⟩,Z1777,(R u112 Z2476 112)⟩,⟨⟨Z501,Z3585,Z501,Z501⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1915 6),Z2656⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u42 Z2122 42),Z2787⟩,⟨⟨(R Z892 u90 90),Z4002,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1618 96),Z2311,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z4007,Z900,Z900⟩,(R u96 Z1624 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z297 7),(R u96 Z3308 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,Z1786,(R u112 Z2484 112)⟩,⟨⟨Z510,Z3606,Z510,Z510⟩,(R u57 Z1232 57),(R u6 Z1924 6),Z2661⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,(R (R Z1454 u61 61) u157 157),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,(R Z4027 u53 53),Z933,Z933⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1823 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1968 7),Z2683⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1499 26),(R (R Z2195 u59 59) u171 171),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z161,(R Z3208 u125 125),Z161,Z161⟩,⟨(R Z974 u148 148),Z4047,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u42 Z1704 42),(R u112 Z2411 112)⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4165,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1844,Z2601⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),Z2699⟩,⟨⟨(R u1 Z795 1),Z3967,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2233,Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3262 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,Z1749,(R u112 Z2463 112)⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,(R Z1189 u32 32),Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3903,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1407 96),Z2060,Z2771⟩,⟨⟨Z849,Z3985,Z849,Z849⟩,Z1572,Z2276,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4011,Z907,Z907⟩,(R u96 Z1629 96),(R u42 Z2334 42)⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,(R u57 Z2490 57)⟩,⟨⟨Z519,Z3611,Z519,Z519⟩,(R u26 Z1272 26),(R u70 Z1940 70),Z2665⟩,⟨⟨(R u7 Z695 7),Z3931,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4031,Z942,Z942⟩,(R u1 Z1659 1),Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,(R Z4153 u53 53),Z1105,Z1105⟩,Z1828,(R u122 Z2578 122)⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,Z1334,(R u7 Z1976 7),Z2687⟩,⟨⟨(R u71 Z732 71),Z3949,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),(R (R Z2217 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z187,Z187⟩,⟨Z978,Z4068,Z978,Z978⟩,Z1716,(R u112 Z2415 112)⟩,⟨⟨(R u26 Z424 26),Z3469,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1150 71),Z1849,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,(R u26 Z1377 26),Z2023,Z2742⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1557 u32 32),Z2243,Z2856⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3294 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4088,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1760,(R u112 Z2467 112)⟩,⟨⟨Z484,Z3524,Z484,Z484⟩,(R u96 Z1198 96),(R Z1900 u69 69),Z2649⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,(R u57 (R u42 Z2074 42) 57),Z2780⟩,⟨⟨(R u26 Z860 26),Z3991,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1578,(R (R Z2297 u61 61) u173 173),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4015,Z919,Z919⟩,(R u96 Z1637 96),Z2339⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1801,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3635,Z527,Z527⟩,(R u26 Z1280 26),(R u70 Z1947 70),Z2675⟩,⟨⟨(R u7 Z703 7),Z3935,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2179,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4038,Z950,Z950⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4157,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,Z2583⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1991 71),Z2691⟩,⟨⟨(R u112 Z769 112),Z3955,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u96 Z1522 96),(R Z2221 u123 123),Z2840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4073,Z986,Z986⟩,Z1731,Z2420⟩,⟨⟨(R u26 Z433 26),Z3475,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1156 71),(R (R Z1875 u5 5) u53 53),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u112 Z2039 112),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z814 u145 145),Z3975,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1563 96),Z2257,Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u112 Z3298 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1773,(R u112 Z2472 112)⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,(R u96 Z1207 96),(R Z1904 u69 69),Z2653⟩,⟨⟨(R u70 Z667 70),Z3915,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u57 Z2081 57),Z2784⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,(R u96 Z1615 96),(R (R Z2302 u61 61) u173 173),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4022,Z926,Z926⟩,(R u1 Z1644 1),(R u112 Z2357 112)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1812,Z2548⟩,⟨⟨(R Z552 u140 140),Z3644,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1952,Z2679⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1487 26),Z2188,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3201 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,(R Z4043 u53 53),Z957,Z957⟩,Z1696,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z383 1),Z3422,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),(R Z4161 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R u122 Z2587 122)⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,Z1356,(R u71 Z1999 71),Z2695⟩,⟨⟨(R u96 Z777 96),Z3961,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1545,(R u42 Z2226 42),Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3258 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4078,Z999,Z999⟩,(R Z1744 u106 106),Z2425⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,Z1170,Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,(R u26 Z1391 26),(R u112 Z2048 112),Z2766⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3979,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1567 96),(R u112 Z2267 112),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3304 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1778,(R u112 Z2478 112)⟩,⟨⟨Z503,Z3598,Z503,Z503⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1918 6),Z2657⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2124 42),Z2788⟩,⟨⟨(R Z895 u90 90),Z4003,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1619 96),Z2317,Z2902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2297853 ok2297853)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153054011731607728) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 136903762026697)) (node (node (lf 1302663) (lf 141304224751809) (lf 1302663) (lf 1302663)) (node (lf 828759099802157192) (lf 1917063) (lf 828759099802157192) (lf 828759099802157192)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 117659019165736) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 9445746397715736690848)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 126458065109076) (lf 136902151184565) (lf 136902151184565)) (lf 114912858317001) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 14362001413) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 52232909905947)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 12483436602) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 417827) (lf 123157382692916) (lf 417827) (lf 417827)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3244383) (lf 4228112411) (lf 4228112411)) (node (lf 94902964506261946789871642) (lf 125358956118106) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6107619411) (lf 139104396091621))) (node (node (node (lf 1237127) (lf 14020088513050138345532) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 16912449541) (lf 6912598055) (lf 6912598055)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3522871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524836) (lf 15704997946) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 15503777959)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 131956697071716) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573102740) (lf 132507192090799))) (node (node (node (lf 1286289) (lf 17114718399) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 12886007872) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595480224) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 116558433779736) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120705081) (lf 17047224384) (lf 8120705081) (lf 8120705081)) (lf 14966989007) (lf 8120999977)) (node (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (lf 14564384919) (lf 9372022478413690945710)))) (node (node (node (node (lf 548883) (lf 1007667) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 10200743941) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 123709622395033)) (node (node (lf 1695903) (lf 141303956250849) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 16644104312) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 963853893275631750) (lf 3457315) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751766697) (lf 126455112319016) (lf 106114751766697) (lf 106114751766697)) (lf 1486237360290627659) (lf 6778806307)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 138552693194836) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353743) (lf 68726792429645))) (node (node (node (lf 303109) (lf 16711884985) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 15033171973) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689390) (lf 104576584816600607743361050)) (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 101715631349909) (lf 3260721) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3408225) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559979) (lf 136354072559706) (lf 105016045559979) (lf 105016045559979)) (lf 6107586579) (lf 139104396091565))) (node (node (node (lf 40134926082057) (lf 139104127525053) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 53332689952801)) (node (node (lf 50031738707987) (lf 3522875) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 17047175226) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 6913040457)) (node (node (lf 35736342732825) (lf 3359091) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860061) (lf 15705358438) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573102740) (lf 140203907735759))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 14228185172) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 123709890961569)) (node (node (lf 981886983818403986) (lf 3227975) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (lf 16040714443) (lf 7583899689)) (node (node (lf 8265006124671624773776) (lf 3195259) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 119311441764553) (lf 132507192107217)))) (node (node (node (node (lf 1335429) (lf 1666398938913718322) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 8265118743802991411352)) (node (node (lf 139273) (lf 9482770506747171700960) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 2080903) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 138549740404776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 1876069)) (node (node (lf 14832607389) (lf 3539287) (lf 14832607389) (lf 14832607389)) (node (lf 864792845361676440) (lf 125358687682646) (lf 864792845361676440) (lf 864792845361676440)) (lf 132506252353737) (lf 139104396091627))) (node (node (node (lf 1351813) (lf 8389615675) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3416479) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 140202699612375)) (node (node (lf 119309428007061) (lf 3424565) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782372) (lf 105565599039546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 6913024071)) (node (node (lf 14966595743) (lf 3539297) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637210) (lf 126458870415456) (lf 104466222637210) (lf 104466222637210)) (lf 1531274456545771540) (lf 9298240007368016167084))) (node (node (node (lf 7379382255801213173892) (lf 139104060407996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 10201653272) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 83418980840616371454885892) (lf 3211535) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 1585320401457250336)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103722518) (lf 119859653066816) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436465223) (lf 7584145449)) (node (node (lf 87046200935750735069642768) (lf 3506547) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311917) (lf 17047535718) (lf 68723839311917) (lf 68723839311917)) (lf 52232641372183) (lf 131407411994799))) (node (node (node (lf 385041) (lf 141304358969585) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 14630838362) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 136349643374616) (lf 35737416622121) (lf 35737416622121)) (lf 119310502109321) (lf 141302345441489)) (node (node (lf 6241361947) (lf 3162443) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 131954818023496) (lf 66524279119913) (lf 66524279119913)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 136904298930391) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 2089191) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 13422362629) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 1794139)) (node (node (lf 1187977) (lf 9482770504547611443392) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 11275477032) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 7315693637)) (node (node (lf 2214846487) (lf 3490139) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120665752) (lf 136353804124246) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5839167571) (lf 130307900350669))) (node (node (node (lf 188423) (lf 68727732019261) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 16107044869) (lf 3154452519) (lf 3154452519)) (lf 11806208975238779568160) (lf 120960977551514)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 9371954918371161194702)) (node (node (lf 7969714099905612644488) (lf 3359031) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 9298240007367613317292))) (node (node (node (lf 630801) (lf 17249067199) (lf 630801) (lf 630801)) (node (lf 2751782949) (lf 12080701492) (lf 2751782949) (lf 2751782949)) (lf 141300197630113) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 98966247473176) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3391811) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639449) (lf 15705047104) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 8121098341)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 2081002) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1540282755446259734) (lf 9372026984762366017710))) (node (node (node (lf 9961593105864873607174) (lf 141304358904001) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173604) (lf 15301927012) (lf 828759099802173604) (lf 828759099802173604)) (lf 97322144410151951708749891) (lf 139103322218701)) (node (node (lf 5838675991) (lf 3195163) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (lf 936859236700815496) (lf 9445746397716005191888)) (node (node (lf 4093878293) (lf 3178833) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 117661971955796) (lf 66524816023577) (lf 66524816023577)) (lf 53331750395977) (lf 130857723322538)) (node (node (lf 3422871587) (lf 3506557) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 136903762043033) (lf 1153054011731837136))))) (node (node (node (node (node (lf 548869) (lf 1153054011597390000) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1187845) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 119311307448473)) (node (node (lf 1433735) (lf 141304224686305) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 118207768879251) (lf 3244321) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 119858042454056) (lf 106114751783081) (lf 106114751783081)) (lf 50033081294923) (lf 9445746396616225063072)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 15705210964) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573325) (lf 68727060930661))) (node (node (node (lf 1089541) (lf 25233924152) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 14362386518) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 104576584825608357357961290)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 417811) (lf 125356405981236) (lf 417811) (lf 417811)) (lf 1679437) (lf 15839568068)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 126458467762266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151171) (lf 132507057823949))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 1916945) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 1843297)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 131953878499386) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 136354743648356) (lf 33539064504349) (lf 33539064504349)) (lf 120960776315028) (lf 140203907735783))) (node (node (node (lf 1417361) (lf 17114587327) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 13422362631) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 3326229) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 116561655005256) (lf 3825541145) (lf 3825541145)) (lf 16040730831) (lf 6778593321)) (node (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472891) (lf 17047683192) (lf 139101174472891) (lf 139101174472891)) (lf 14430036119) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 10201636888) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 136904298930329)) (node (node (lf 1695919) (lf 141303956250817) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 16912449543) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 963857191877664902) (lf 3178789) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030833321) (lf 15704850472) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 17047388244) (lf 136902151184553) (lf 136902151184553)) (lf 123709085556937) (lf 68726792429613))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 15033475168) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689374) (lf 122610379350219)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 10805829787) (lf 3440993) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831452) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 1585320401457348688)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103820838) (lf 109964048269376) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 8707854109071898132676) (lf 6913040425)) (node (node (lf 53330676293661) (lf 3391859) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 131956831289446) (lf 35738221977645) (lf 35738221977645)) (lf 1761367) (lf 140203907735727))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 14362001415) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 7822230218758660702340) (lf 3277079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 141302345474257)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 125357748158536) (lf 35737953542169) (lf 35737953542169)) (lf 14966972615) (lf 8120770601)) (node (node (lf 8265006124671624741008) (lf 3219847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021037) (lf 136903762043093) (lf 132507192107185)))) (node (node (node (node (lf 1597573) (lf 2089209) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12482723845) (lf 55528894308389) (lf 55528894308389)) (lf 4362592287) (lf 9150593986187843240088)) (node (node (lf 270353) (lf 9482770506747171700928) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 10200743953) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 53332690034719)) (node (node (lf 84626873552489231146975240) (lf 3227943) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 17047027752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 6778806309)) (node (node (lf 8117414157133615939732) (lf 3359067) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120764072) (lf 126458199326806) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8265082710607389065360) (lf 132507057873101))) (node (node (node (lf 1613957) (lf 8255135803) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260897) (lf 122060556427466)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 14630469649) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 101715631349897) (lf 3473717) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782356) (lf 109963645616186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 6913024039)) (node (node (lf 10671579287) (lf 3309923) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 15705309280) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531270608053633044) (lf 8855504637150434525356))) (node (node (node (lf 7379454313395251101828) (lf 1153060608667254972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583015338118) (lf 11274616839) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 2080785) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 1585320401323032608)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 8121016393)) (node (node (lf 106113677910173) (lf 3539315) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311901) (lf 16108044400) (lf 68723839311901) (lf 68723839311901)) (lf 1540282755446358086) (lf 140203773485263))) (node (node (node (lf 647185) (lf 141304358969569) (lf 647185) (lf 647185)) (node (lf 101716168319113) (lf 15033171975) (lf 101716168319113) (lf 101716168319113)) (lf 5570617411) (lf 123709890928845)) (node (node (lf 1677910035) (lf 3490073) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446959) (lf 138548666662936) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013001) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 136352864600136) (lf 66524279119897) (lf 66524279119897)) (lf 1712209) (lf 130307900137643)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 139101174472885) (lf 123709622509721) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 2089175) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 13422862408) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 67626341212251)) (node (node (lf 1319057) (lf 9482761497348356702400) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 12080021521) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 12913153249393756454942)) (node (node (lf 10330428900450345582600) (lf 3195179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 7315693605)) (node (node (lf 4228128799) (lf 3277149) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (lf 6107603027) (lf 130307900350637))) (node (node (node (lf 319495) (lf 1711436586065690716) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 16107217008) (lf 6912548903) (lf 6912548903)) (lf 11806208975238511067168) (lf 122060489179290)) (node (node (lf 84672462880915) (lf 3383707) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576596) (lf 3408183) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 16040911047)) (node (node (lf 14966579351) (lf 3211625) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026805) (lf 17047486560) (lf 35738222026805) (lf 35738222026805)) (lf 119311307415701) (lf 132507192090855))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 12482723847) (lf 26940786663433) (lf 26940786663433)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 3490067) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 3457347) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 131954281152576) (lf 8120639541) (lf 8120639541)) (lf 7449862223) (lf 7584129097)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714816837451367415836) (lf 136355548954736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 12617996332616565440534) (lf 8855513644349823500462))) (node (node (node (lf 1302673) (lf 141304358772929) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 15435874311) (lf 792726454291169416) (lf 792726454291169416)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 5838659603) (lf 3244315) (lf 5838659603) (lf 5838659603)) (node (lf 91882494582086001678942224) (lf 105564391079976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972888033719779464) (lf 8302034753247350751392)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 119860995244116) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 1071986469458493610)) (node (node (lf 6644097059) (lf 3539325) (lf 6644097059) (lf 6644097059)) (lf 139100905971869) (lf 123709622493385) (lf 1153054011731837104))))) (node (node (node (node (node (lf 286727) (lf 1007715) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 136903762026649)) (node (node (lf 1695879) (lf 141304224686273) (lf 1695879) (lf 1695879)) (node (lf 32438747504683) (lf 16107233392) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 9298167940976811344028)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 123156577386536) (lf 132503030849705) (lf 132503030849705)) (lf 50032947060803) (lf 6913040483)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 131955623329876) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573321) (lf 68727060930637))) (node (node (node (lf 73733) (lf 17249018073) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 14630469637) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 104575551798932480008470554)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 101715094462601) (lf 3211569) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 15839568036)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665754) (lf 15705260122) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151123) (lf 132507057823917))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 2080773) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 1917073) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 136351925076026) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 7584145509)) (node (node (lf 53328528793625) (lf 3457393) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (lf 118761551593620) (lf 132507192058063))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 13422878792) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 117661166649416) (lf 8120639529) (lf 8120639529)) (lf 13893198023) (lf 8121098313)) (node (node (lf 7084274890716363292816) (lf 3162491) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665325) (lf 17047715964) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 13577312605488510795824)))) (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 11275378728) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244527) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 141303956119745) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 16912539772) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 1826911)) (node (node (lf 963857191810515078) (lf 3227941) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607917) (lf 131952670539816) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184537) (lf 119861129461846) (lf 136902151184537) (lf 136902151184537)) (lf 132505178579145) (lf 13429734148748914294828))) (node (node (node (lf 1122437) (lf 140754200232120) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287591070) (lf 122610379350171)) (node (node (lf 3422740499) (lf 3326211) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3375413) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286613) (lf 138550545711156) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 1892455)) (node (node (lf 10805829783) (lf 3490145) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 17047437402) (lf 105015911211163) (lf 105015911211163)) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 1187975) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103820822) (lf 116561118134336) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1695823) (lf 8121098343)) (node (node (lf 53330676293657) (lf 3424627) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 136354877866086) (lf 35738221977629) (lf 35738221977629)) (lf 52232641470487) (lf 140203773485287))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 14362402902) (lf 101716168335497) (lf 101716168335497)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 3375385) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 15704719384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 126457259802696) (lf 66524816023605) (lf 66524816023605)) (lf 16040714439) (lf 13282196221107966115880)) (node (node (lf 8265006124671490523280) (lf 3309947) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021021) (lf 119311441764505) (lf 141303419363537)))) (node (node (node (node (lf 1204359) (lf 2040039) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12483338298) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 9150562459341049888920)) (node (node (lf 401425) (lf 9482770506747171569856) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 53332690001999)) (node (node (lf 10330428900450345598996) (lf 3309863) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320592) (lf 102266661453876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764056) (lf 15705227350) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8855378520966094717072) (lf 132507057873069))) (node (node (node (lf 1105927) (lf 1702428837122097210) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1916933) (lf 1368103) (lf 1368103)) (lf 35738222010401) (lf 122060556427418)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 119309428072601) (lf 3506485) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 6912794663)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (node (lf 103366643761306) (lf 131956428636256) (lf 103366643761306) (lf 103366643761306)) (lf 1531274456545656852) (lf 9298240007368015970476))) (node (node (node (lf 237585) (lf 17249067247) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 2080913) (lf 4228243499) (lf 4228243499)) (lf 8486466157489772093574) (lf 123710025212121)) (node (node (lf 102814874558611) (lf 3522881) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543157) (lf 125357211287616) (lf 4362543157) (lf 4362543157)) (lf 5302214727) (lf 8121016361)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 16644915320) (lf 68723570810925) (lf 68723570810925)) (lf 1540282755446358038) (lf 140203773485231))) (node (node (node (lf 385055) (lf 141304358969537) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 15033491552) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 139103322218709)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416605737) (lf 17046896664) (lf 35737416605737) (lf 35737416605737)) (lf 972891882211819716) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 138551887888456) (lf 35737953443865) (lf 35737953443865)) (lf 53331750412361) (lf 131407411765419)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 139101174472877) (lf 136903762043081) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 1892567) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 14227767301) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 52233044189211)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 12080783412) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 6778560549)) (node (node (lf 6375612447) (lf 3342685) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 17047404630) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 139104127639757))) (node (node (node (lf 581639) (lf 1711436586065690684) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 16643981317) (lf 3154436131) (lf 3154436131)) (lf 11806208974138999439392) (lf 1810525)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 7969822186296669536392) (lf 3424567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 16040911015)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026797) (lf 126459138850916) (lf 35738222026797) (lf 35738222026797)) (lf 121510330671253) (lf 140203907735787))) (node (node (node (lf 630829) (lf 141304358756543) (lf 630829) (lf 630829)) (node (lf 2751782921) (lf 12483354682) (lf 2751782921) (lf 2751782921)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 105563317338136) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 123710025179297)) (node (node (lf 120407194820755) (lf 3490115) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543145) (lf 136352327729216) (lf 4362543145) (lf 4362543145)) (lf 14027448523) (lf 7584129065)) (node (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 138554572243056) (lf 106115557187765) (lf 106115557187765)) (lf 122610110881991) (lf 9372026984762365821102))) (node (node (node (lf 1433745) (lf 141304224751857) (lf 1433745) (lf 1433745)) (node (lf 828755251310133384) (lf 15436144742) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 5838725143) (lf 3277083) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526761) (lf 109962437656616) (lf 97318524526761) (lf 97318524526761)) (lf 972891882211819656) (lf 9445746397716005191840)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 123159530176596) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 129758144315562)) (node (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 136904298930389) (lf 1085498367919390896))))) (node (node (node (node (node (lf 286739) (lf 1007699) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 1187973) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 136904298930377)) (node (node (lf 1433759) (lf 141304224555201) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 16643981319) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412128323) (lf 9298167940976811278492)) (node (node (lf 711652314142883974) (lf 3326241) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 125355600674856) (lf 132504104607919) (lf 132504104607919)) (lf 1486230763086635074) (lf 6778806339)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 172037) (lf 17249018041) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 14630821978) (lf 125905692598437) (lf 125905692598437)) (lf 864796144299262110) (lf 104576584825608357357961242)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 13422362641) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 88520954912905) (lf 3244337) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 15704948788) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 15369535652)) (node (node (lf 6375596055) (lf 3375457) (lf 6375596055) (lf 6375596055)) (node (lf 94905178115550791936065562) (lf 131956025983066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107586627) (lf 139104396091597))) (node (node (node (lf 1122313) (lf 141304224522429) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 2080901) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 138550948364346) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 8121016421)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 17047519332) (lf 68723570860077) (lf 68723570860077)) (lf 120960574849172) (lf 132507192058031))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 14227767303) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 123709890977949)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 981886983952629915) (lf 3162439) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 119860189937736) (lf 8120639513) (lf 8120639513)) (lf 14966972619) (lf 8121098281)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 123709622509781) (lf 141303419363565)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 9150593986187843240136)) (node (node (lf 1187857) (lf 141303419248833) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 2080775) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 53332690034775)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 136350717116456) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 13060754226330580041762)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 123159664394326) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353741) (lf 132507057873125))) (node (node (node (lf 1220741) (lf 8389615707) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 121510733373595)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 119307280490633) (lf 3391797) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 17047126068) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 7449927779)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637226) (lf 125359358771296) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545771588) (lf 9298240007368016167116))) (node (node (node (lf 6198790635083801870468) (lf 140754468700348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 10200743943) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 7896134315035445444742) (lf 1585320401457348640)) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396146674166186006) (lf 117660629778496) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5436465227) (lf 7584145481)) (node (node (lf 87045020344130017658339344) (lf 3473779) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311925) (lf 138553901154406) (lf 68723839311925) (lf 68723839311925)) (lf 47834326425623) (lf 131407411994831))) (node (node (node (lf 253969) (lf 141304359002305) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 14630469639) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 7822230220957885309060) (lf 3408153) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 131951596797976) (lf 1450033) (lf 1450033)) (lf 114912455598217) (lf 141302345474209)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 15705112648) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 123709622509769) (lf 132507191877809)))) (node (node (node (node (lf 1335431) (lf 2040023) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 12885991488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 9150593986187843141784)) (node (node (lf 663569) (lf 9482770506746634698944) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 11274616849) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 10330428896601853558792) (lf 3457321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 434227) (lf 105565196386356) (lf 434227) (lf 434227)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3440987) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424494424216) (lf 131955757547606) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8855446076609906966672) (lf 139104127639781))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 1917061) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568176) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3522869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 56631493189671)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 136354475212896) (lf 104466155389082) (lf 104466155389082)) (lf 121510599237829) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 17249067231) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 3293455) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 123710025212113)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639465) (lf 126456722931776) (lf 3825639465) (lf 3825639465)) (lf 6375989323) (lf 6912811049)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810909) (lf 16913350780) (lf 68723570810909) (lf 68723570810909)) (lf 1540278906820018198) (lf 9372026984762366017742))) (node (node (node (lf 647199) (lf 141304358904033) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 2080579607) (lf 3162395) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 98967321215016) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 141302345375905)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 17047289928) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192783) (lf 130857723322570)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 119311441666201) (lf 141303419117745)))) (node (node (node (node (lf 1597603) (lf 139654621610198) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 14228168788) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 51133398278171)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 12482723857) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 119307280507029) (lf 3260715) (lf 119307280507029) (lf 119307280507029)) (node (lf 483379) (lf 119858847760436) (lf 483379) (lf 483379)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3211615) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 123159932829786) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 139104127639725))) (node (node (node (lf 1122439) (lf 1711436586065559612) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 16644087928) (lf 6912532515) (lf 6912532515)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576584) (lf 3506487) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 15705342052) (lf 68723839311931) (lf 68723839311931)) (lf 120960776315076) (lf 132507192090831))) (node (node (node (lf 9887797121271134814212) (lf 17114718431) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288670245) (lf 12885426183) (lf 3288670245) (lf 3288670245)) (lf 9445602264933595545760) (lf 105180088500219139439820828)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 109961363914776) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 138551351017536) (lf 4362543129) (lf 4362543129)) (lf 14027448519) (lf 8121000009)) (node (node (lf 123705863938201) (lf 3473785) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 17047617648) (lf 106115557187757) (lf 106115557187757)) (lf 14967054551) (lf 9372026984762097385646))) (node (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 828759099802173576) (lf 1916935) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 84023517438318590189256710) (lf 3178785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 116559507521576) (lf 106114751783085) (lf 106114751783085)) (lf 972891882211803272) (lf 9445746397716005126304)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 123709622493337) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33145104d21878a0e9268fc57d0da134762d0868f0c4d346e4c089f31351346640785b29a2f0fa44284d1582c20eda689c7a300d934461f9884e9a1f1e3c3fe4d0d980220fa685c4a50e4534263d388029a0f1e8c4014d058f4e33d2600cc011261340e60089829a03336450e4cff8a9e141a67ec2e7011933ee45989aa99f3261441f88b713f133de4a8892f93e624ba4dac9f3136933d63d4806c99e72784479c9af11e533c6252872699df19cc676c4a10b7d33ae49c89fd129d33a645989da91ef279c47b4ce793b627744a94ce5837a10b2671c63d19c30ee442748f993d623e266fc30f08c533761f483b099b70cfc3944cd98056009c6694cd784521c9266ac4a700d9334e2cc85b2922f0efc41f48b5916a245a668c811125a27f44e44ccf8d5e146c31d449b893616fa666c7ad00d9332e33e884a99932764663c9f313e1331640d8a44990700ac0138c82998730744964cc1883a304a65fc34b197332e449c4cbd861e119265dccab066132e645d89d7104532de28e863a996b198431a4937917224da659c38b19630c3c13f4caf99522602656c335195724bc654c8b1194f27644114ca587ea01b2651c8b71309328619a8c9f930a32764d78934993727cc4c04c9986fa325e1148278992b08a41a048a991520532649c643107d324644f8919050d244e4ea8912928722ec4a14c8f90de212a646c319191700a401383349913129427f4c878f2e21324b4c9d512d132162d08699097a174a641c59b0b6531b63e18800923f31b449748a991fa22a448f8286990321bc1f9884c98ff0c641e2833098fb129c2dd834707e231ee1f7806c98e714ec6394c798e4e1c942a387a500d931de39387250a8e12a263ac29b0efd215642a8bb298e714f44254c7185160eca637c5af0962120c2404c6d93e62762635c0fd01f6302a4dcc9c71371319e05e85b090ab2eec42a8c6716f9313e1048728986b16bc614c4830e4521566278bb910aa30a41498ab9145630d429d867f00d930d66278bb9177630a442a877305320a6c1498ab914ea28ac428884b186a0eac1d483e307da0084036850f0a7202342e38857016a035c0f681be98cf313c5dc8c2910aa1dcc14c829b0526202455c8a751456319c1dc8c3507560f8c1f683e900422d4c0368b210a76143c04688131032212c5db8bb110d60db45fe89d9116224bc19980bd019202ec0808ae698cf313c5dc8c2910aa1dcc4288c4f177230a442a877305262ae4515853b00da06146334c4f90aa30a414c829b05262ae453a8a2b105e2eec5cf851d0a361454010808d00da313c0b0842518d306441d84c67909a21641d84c658762318e0de8634989f2154614829905362ae453a8a2b105e2eec5cf851d189e0084630c1610c6926de45a89b698bf03e41a64c5d891a16ba62dc23b069531665738c5381f231260648c458baa16c4615cc49131121565dd8c4518520a641498ab914ea28ac42a8bb9105e2e7c0af8159189e30ac0368633186315243bb485598622154616c851109e20643cb8791185921566228c31157228ac0c28c1918a621544264c53957228ac0c28c190eed3116629863b173e2eec4178bb9188a1e5c3c88c579026315640c8be6988b1ddc6148c3118a618ec5cf8bbb105e2ee43b887bd0f9a2ed45d88c451099314e6188bbb18a3218c1d84c3198520a6455c8a7507562eec6188bb9105e2e7c31d8c4f8d6e1ad40464c3197762ae45158c3718613136458892f066530c66268bb5103230c2626c7bd0eed312e06185b0989322ec4bf4c47917626242e94c4590d21d345db4c1f801a085460f4c398cde01b2614cc29076a29d455c8bbb187230ac3bf8779185228ac61b8bb9105e2e7c28d808d1883108c1db4c39977630a421283b6986f0fb460c4c35957228ac28e8513173e20bc5dc83ed07d601b2614cab914ea28ac61a81831852057c6198c2b177530ce3bc877f059214f40364c29986a060c55c8a2b173e30cc4178c28986b2ae45158c3702c205545cf83af105e30d45dc8c190ef130de55c8a751872057c1d78c350efe146c61b4c39988205940c28b9f105e2ee461c8bb710a21e443cb8bb518871d645d74c41973e20bc5dc8bbb18722edc5158ab902a230643bc87bd0f9a30fe5da8c3b8e9a2ec261cca2b14ea2ae41d781b5186a1de43bf853d1872008461d81590a3601b404682c7187b0b9c1034c3b973e0594417818517762ee4434884e98732ae453a8519186f02342118bba986b06d455c8a7505d602343e98bba98672eec3bc87bd0f9a2ed4618cbb10e9a204c5db4c2f8faa1de2616c86917cd30ae3ea87d30119234646888c580be228e45188c4985330645dc4c27913a0032612c51d0ef9308e0658c21801a307e02f889d13ce230a60ec9fd1271306e46789e712f130663cf879d00d9305e28d8c158d6a18ca609c3dd076130461e7883c981f130428b8480981b1d1c5d74c0b847e0904604c00d00f222844f588d0980f234403c4c058e8e2ec2601c83b180322cc4fa4bff88fa1dda5fec8230e9a2fee1b08b5a97f3038c2e24bf796ae1d345ad4bf586c2208a5f9c2290e4d2fc6592874d16512fae5f58be897df2e045f6c74d17092fae5f5836506c208a457d4beb86a60d045f4c35b06c22c5a5f3cbe717862f343a28bda97cf2f9c5de874d17812f9e3a387591795) (q (ReplayFast.packedGroup 6 0x384c41d883f0f020ee45628e2b10be1ddc28f801d02ca3142715c62b10be1dda709ce1d0c7a387c56889171542389c56481ef0d1a026c04c8063140e20bc55a86a10c5a2ae43b28cfb15522a543018e1310860ee41e78a9d01c605042e28347076a0e0c2528203045d384e301809f01321e0c7094e279c3a215c71349179062245a713ce1d1c42389a714cd31134d389e04f809d1001389611d834e995332a44f84e23900238863de8ac49c3f38540f7807f00f619ac33a86ba9c3b38540f7807f00f61afc33086c09c371d945544e19907e084c4fd89370661385e3ef87769c2b206c56a4e1389fe129455e4e1190462b32707c6cf107e383666389a89c1716f427b4e09862e0cc2703c0dd068d31164358c449c0b0e4c071839883df019403081ef15aa1a9c35886829c0708a41404e01813e027440088450ff937fe3cb87229bfb1d345604ddb81920cd26ddc57d0d95362645d89c9062e204249ec9dd127931be1ad88229303032444fccaf0b611b561bc882283df2b545568ab10b321a3431e807f00f6293450386d515721aec6ed862b0c5a204c42b8863159a183c3098d891b76275c4ec8c6f117622c44c489810baa371407880bd113e02ec0f780209b77027404d8dbb08c62fd4552489f8652043c2cc8a491406275c4ec89db117622c44598989130226ac2ea85d30b5e37140518469001a227444f88dd019a05cc3674c6f8b32275c4ec88bb116226244c08c6f0ba536265668a9d06b61a3431e88230b32027c04c89d713b222ec45889891302174c6c485ae9bf712dc2be85d3131222ec4d386ca9bf312c46234df5931e26bc49f4dd3931627cc4e54d439a8626026e7c599096e12342e98c2b0b5d31166e78ac48dab2ab455885990d1a18f404d80990daa31146f38dd3159a2a946fa882313ae276445d88b1131226046e280bd027237de6eb8a949beb026c04c835306f204fc54a4df3900237c640187c30f422b046f7c7471579374e5568ab11bce2b34622868d0c7a374c54a8dd19ba237b61b388229ba316646e84ddb955a2ac46f38acd188a1664346863d1572376c5528dd3152a37ae1b38dd11045374e2cc809f0136026409f8139071202f454c8dc512fe22ec4c485d309621dac6e94ddb8136026467d8a95027e04e41a980bd1bb533ee1bc81cd10461b3c67d89da9bd30ee441f48b7916e26146e24d339a6637126f3c81315a9379607c81cd0baa37864c488bb134e1b3a629c59918a531260e686ce988b03c45568ab10b321a3431e809b0132378454e8c49159a17546228989017a032445d8a9513ae36ec0a04c49955a18f43468de1153a03c455885991bca312454a4de5953a03c45568ab10b32026c04c807b149a043418b80b502820d4c1c78a991bca24fc45b898f0ba937961a7823b102a2b026f0c09b013201ec5268de11bca2b340858387028137960788ab10b32027c04d809900f629342ea8989117625fc2d78483021605041c18a990ed6378e27f8aa89bc303c455880bd188b16646224ddf9a62275a6e8cdd113ad37762cc8dd69bb732bc6e24dd98e462af26ebc0f90ba9375618b83329ba713f45544dd181f222ec4c485d49b97372c1994dcf813e02743de87910ffd37362cc85ae9b9734c44964dc9896213e26e3c3b910a137162cc85b09b8719944274dc18a4218ea6dfc86b10992556435884a917322e44aa4dbd863e0d326ddc353104536e631e85c69b6f0d2c12b84369b6b168c6134db381f236c6205834c9b5f16742cf8c209b5b04646d5c93913fa23b26d4ca491406023c06080c7184113762eb84dd022d22864f588a09b4f072c468c8d100f1369607c85d69b470ac4155843c9b4303e41a74d9f862e0d326cec3850501366e062833299a703246694d99839a1b426cbc3bb087136561b6831907760cc2636c09f013a21ac63648c39186017a6c9c68d0dfd300e60189da9b2310742304d8f8b32363606485b09b1710241d74d898962120c27c4c27913e309a6c3c4b70ba536163ac8ac89b0727e465185b09b030f3c41f4d7f81920cca4b8c9e712e1100623e853909590ffe200806707fd332e4428d7d194a1e9c6654d7d909e213433f8d049a0f163c6834ca587ee32926bdc5430a7e1c8a6bbcd771af319e43d5884a9aef3334425884d0cf632926bacc730a3d35ce2a4806d0cf61eda6b8c545095135be5d785f1172135b62a284ac9abf357c6b68afd0eba2daa6b6c7690eb62c1a6b3c06300ca027c3db88029abf357c5e04d639ac61eac3d68d669ad71c9c5174d699ac61ea43d38d67987201b46b2c3f7109d358e425884d07ea30e208dc36f0092046a6b0cb9d0bd62e2a6afcb710ec62c326aecd5b16da1d8c5844d5b8e921d2c57e4c398ce230e26acc5690aba20026abc7c90b0e20026aac38903c604fa6a9c6090e0135461f9834299eb062c2a48cf49a9f0c3c22e4d4d86da208a6a5c8031a930b7c3fc4d47916235164ec8bf49a8722c44d486ce9a83091413e496f938e25ba69fc7810e4534f634786ce9a7712942e44d39858a01b269bc5910f761fe2697cd2f147934d64ee898c9a6730ac2e94d3193fa2622697c8131489331607c8cc4995b00a40138317195934b61148d2b8f1e1c92694c5bd068d349e1be8cde997b0df465e4d2587ba0d02691c37d061e116a46cc9a5115f01e445788d8998b) (ReplayFast.packedGroup 6 0x3bae775808c9ddb080c1d74eeb9dd60ec2465c05f1346232a775c15b00413ba63218b7a9dcf18cc29e88029dcb1bcc4014ee38ff6150c4004ee19d5e2c6a76fc1b108c53b7641f8edb998e262a76cc0f1069d3ae60f084609143228400649259d721182451c05f114624924b1c9d512c53b5e16982d106953b5605e83329da725ec4b0c9eb12c13b4675c845e9d9f0f8c4264ecd8c1a20b2765c0b7030203b2764c20304613b1e02681369d8b12c427e4ec3840a0eba760c04d0c1a04fa75fc82f0c8620ea75ec04d09fd27c64f989f110793aee3dd8b829d733aa41d84c1b983601e275bc29b075d3ad61dc8eb384120cc2758c4990e453abe1148d249d5b0d6c58d4eab8b22078474f4ea9835605fc0f34ea783b6057c0df4ea58b422dea751c88f1d4316444004e9f8f62200a74ec15507613a6e25187229a270edc1d7818318651ec63d28d128f5f1ebc03587b092cf279c4b34e998cd6213c6f8c6350c660b240c18c7300d910ae6f88da4885310ac04384289c9f27d44d586591c9e20fa74bc4cf0abe15b43fe4e9585ca0a7a749c80919753a4633f867d00d93a3e33c867b00d909ce13984fe9d1b1a5436885510ba53a2e034806b07f93a261a28341031a03a2743cb41077e2d6263bcc771d0b00cc3934e838a86164a740c35d1cff0c7c73ec40b0695272e4e588109cf7136c3654e79843a1c9267ec04319f939de18287cb100139d602182e7049939ce2cd8c5c9ce317ac2e14e6f95120232736c81310362e62735c705179139a60c186389ccf1d245b748cf93ce233a732c47d0a41398e017818d1a09374e4088dd30ba5398601780330b8d397e40c8ad49cb712c472d4e5d86320cc272dc0f10bad22de06488b713f139663c78ac4931325fc07c89fd1312175a687c09f013a1eec6874e578c02322272ac783091a20ec729cd030b5d260e4ee898291e327744784e4d862e36041aa8e4c9ca3203c2d8496d93ba25b2705c4091c15393e0ba86ce9c9b27d449e834c9c973854558494192ae2502724c01d017237026f7c7470ea62af455485e91b913616114827698db03242da47dd8afa073436946e78fba2af46f38acd1b0a1b9c6f78c6d15a9391e04f8099149a01fc27e84ff092e135a6f7cde7159a2b043ee8dee9c8720543a28ac08dcf07bc04f86e70136018403286870e02386c56681ef013e1b9c04d806100ca1a1c38087dd157a1d64717cac910ee2b5270dc87315a937263a98e1a8fbb07bc04f86e70136018403287dd0d0e1c043448ad510e621dc5648dc91599386e6448aa89bc71d945664dc99912386a64ec2291539322604f809919111f763ee8c9d158927164e389c4993b01fc03287970eee147c23e87228fbb01f403f8c9d0fba2b3440988150fbd1f7664e86e703de027c04d809900fa018403f80651c8621143cb87010fba1a0c6e48e2f1bc5390e7218ad49c8b08243924e438e461b9c03280610136027c0f78e430d0637262528dc89c8721b43804e418b421a3c6fd4e3f9c52174a64ec6e703de027c04d806100ca1e8456287bb158238fc5668e41193a1a0a720c8830e0138fe3d0809f013a21f44014c9d8ea61c8c2528aa8930b261464e83329c77120c2d74e398f2e2b126f8cdf506991b9e56a86e71165263660e897e8dcf2634373806100ca38ec3448ad51c7237c43a68ac89c7b0d34635834a91a7234c03c4e3b95aa263437385fb1c47027c04e8e231c662aa271cc8191581263655a806100ca1a0c343898d0c0618145548acd1c5e2b524c6c98d1c6f379c5664df38f4236fa6f8c09f013a37ca4c6cad5152a16dc55c809d013618f46f88ac91c6e37242f48ab10b421a3c4c68e3113ba2a744d586cf039a2a9443783f308ca1d9c1be8a989c6f38dc55885e91b9137c66f88ad49c6f275c71ac9fd131238062d0868f1bad37c6435809f013a37c47004dc99c5e2aa24c6c09f013226346e485d29c671d945644e3186e6208a717c7530eca2b046368ac89c57180c713c753155126b64d789ac9137216444d4e21803a05846e0489b9026226a458c2090e4d226e44d806500c22b34458886b10ee1a1c56287bd10320ec4560862f0eee1e3c6f74e1f86a6116c5f54e1d84520e62705c0f1069937f624f87229137211c03180611136101c43c88751161226e44d8c5190e621dc458cacd159220646fe489b9026211c1ee8aa515a20ee4566889b06c218f404f809d1c42208c4ec88b113e2210c3c087fc92730ee41d848bb8b42375a0f7ce1d03de22ce4098acc8db31e0439241ef9c2a2ac470f8ad118a22a940f78a951bda275c45d89891272276c45989f51c3a1a3431e809d0136375c1b380f9100e203c2d0883f10760d3455a83b90f0210243158e2a83df1b646288aa51c4e2b240f7809b0132038c1bf81410c06386a36cca9d1c1631445528e1d0c7a387c5688c6f13b222c44f88e13154210740f7809d0136198436c8ab508c238b64178de89c1731445528e1d0c7a387c5688a9d18de276445889f11c262a8420e89d71176262470a8e271592027404d807f00f61aec3b2862b1552382c403883b107e1e041dc8e2b958a118442d87769c17385455881ef0d1a027c04d80990baa174c6eb80f109622a543018e0b0271384e41883c5107d31466288d479a8e27c2628ce1f15a2387431e807f00f6019403089171542))) (q (q (ReplayFast.packedGroup 6 0x27a24eeca4313cd275651589e493a728fc4ee49d1948e27524e7ca3713a5273650d89d0939728444e749c9941627324e3ca331395270651789c8936728344e349af942a27024d1ca271365253650389ae807f28144d1402d805a00fa01aca010069008e011894c811b00c4764405385b23aba028c02d00a5013e016804e809700b40284037812200dc02540198032023200bc0170119005600a808c80432a1401049ed94da00824f5ca69004127a6530802093cf2a3401049e594ea00824eeca8900412756548802093a72a0401049d194ca00824e7ca59004127365288020939729f401049c994f200824e3ca550041270652e8020936729c401049af949a00824d1ca4b0041020e0418020810302040104045808a0082021c043004100fe01f8020806b00d4010494d93fe0082042c08500410106020802080bf253402f400d929a0032483c94d120d238e4a688e280f3268c03c48ab934622aa464c9c1119122b64e088ac914f27044534975938225d2494c9c1125122964ea88a4921b275448648e993aa23a246fc9d511bd23064ea88c0906b27ac41a497393d625ca48dc9eb123525764f3895c9233279c48c48e593ce2392484c9dd121126564f989ca91ab27cc46a499393e626524a2c9f31289236e4fe88da92af27f44c9494992ae252247ac95711e923364d788cc816726bc0594999935e26624c7c9af131d11e64e3847883ff271c0ff483593d220d24aec9e51069256e4f688349023274c408495993a22042484c9cd1021236e4e4881091af273c408470f93661c3a23cc95b08f123564ac8478919b257423c41ff921207fa059c8db016501e646b80789193235403c405f919a017a463c8c700bd22b6464805e801b22b400648ab91560032453c8a700192296452800c98fb00cc63e4c6b807231aa605c03b18153cde4118bb699eb026c67a4e97808a3a5a6b4c8851ad12276014889c9acf02746b34f35871e3b32760c38f1d8132b61ad8cac81ff00e407f42fb812a0bea0e7c093039d074604981d0819f009c06740d1804e034210bc029042d090e01d8242897f00f425f449180561242249c02b092515fe04b857e8097009402540cd804e0332764c2b91d913b3e4408ece9d970e046924eaf813a3cd2741c37d1d5d35c604f8e829adb00cc6b84597806635b226bc04509ad133e02284ce89a7011426944d5808a1352268c04509a1014e01f80528b27027c2c94595813e165a073c09f0b2900be01780e681d700bc07540e9805e03a2076c02f01d90c4e04e83128623027418841e5813607920f5c09b03d5013e01f804e83db026c0f64051807e01420f3c09b03cd041e020810682170104085410980820422128c04304a10936021824c821b010408644a9806612a2077c02f01dd0c5604e8314846700c411941e9813607a2127c043049d094e0218252895b00cc25644ab806612aa257c033095d08c60188230845f00c4117422d806208b2754c09b1d5139960178eca921714e473244018066100244ec7050e161c340068217113a279c4854f35856e0c52799c7990e493cc60e6836b08713cbe0c8868b1e5b01ac2034925924a10745c54f1d910a3c72795c04d027d3ca628d86329e4f1e444264f1d87c633d42324f1b8a361dda78bc1dd08c93c462b7856110013bae3fd856310053b863af8b62997f08d465f4ed18eb22dfa75dc51b0f9e1dda755c75316c53a7e02684fc9d3b0d6462f4925924a2d8c74f8b811dd620545c387651d393a7e5568a1f0e9e1d4c3a48b85170e2dfc187838b111611741f083df00da1ec46bd880293e327c441149259e2e249274ecebb170932ee0268140924b2ab450f8b81197624941f083df00da3c545c38bef0e8e0c3c2c68e9f16fd249665d8b81155a287c74e8b8717de1d1c1878b7f08c23aac22e838912493a761c5845d061e3b4265dcb811dd62ab450f8f11170e2fbc3a387e716fe3b8474e83b907ba0f841ef8b1b00da0c5c2518cba9d3b2e047888b870e8e2dfc7758bef0fce29a45568a1f1d393c2611382809d3b1c8c3928e9d0946089c0364eeb9e123bac5b18f1b1e2e2e0278dcaad143e1d3c3a98749170a2e1c5bf830f0ff60e2c3d883e108b93bae775830f1e353bae77583df155a287c1f0806d1e123c72792cbef1e273c545c34eeb9e1229a45568a1f1e260c3c1818309170a3b441d883af102a2e1c3ac8b7f1dd60a7c123821d0e861c9c26484a3011a05440364ed1955a2fbc5c3838b1d9a20b43038ed09e273c2422e838b07123c4c5c34f238ee618e274ec7230e4a126410e8e9d00413b861a9835b1dc124c64ee893093b727744ed88229e43089c3924cbb8e56082465d4f1190ea2e2a775cd1305360c241818eeb07623c443a1879904d201b478fc17f08bd3c767718f1b9e2a2e1c78ccbef1e2f20645c54f1590262e2a789cb8b08c22ab41d888191d523a8c5f74f099e122e1443c8b8a9e230ebc392829b04c61d0c775c4c9098a3baa787c4a30e553c363cc87770a721c8a4f8c9f113b13c267848b8a9e1706141d84f098fc621d45c3881917dd3c1e0db83b09e0b16845bc4cf5909a33d44274f038f261e540364f019832213277fc293075d233e46780789dfb143c3bb4efb857a0a7a77cc1c10da53bde32c8ef587ae20fa779c0c507ae0cca778c17b06653bbe6eb880f069d) (ReplayFast.packedGroup 6 0x3ee624182090e523ede3cb8bd89ed7084c7b54fb58caa19444624fb386e20f0618c83c09b5f082c1088dae9987330c5064fb186de32860648ca11b193ebe2ce859f184d31762cd863f18b93eb62d488a49f572afc53d88d09f531dac5b54f9b9f36153c764881717c53e9e2d389949f37291c56a8f9b17c919063208fa58af21b2a7d1c7270e460b1c1164fa19af6164a1e0c3c104220cc27cfc96712bd3e7617c89fe9f372f647c7c7971f1e3a444254f9997a615f45b74f8f8f5a213416282bb0e521de43be849f0ad235d22a7c54f1f1e3e645f24d1b9a3616ba6fccdf91045311e62389d69bf337e44eb4f999f2a2f627cbc5b3066a22c624188b09f2b1e5c425884d0e4615140c886829f2703247c8c63f0b613e3e2a78be515aa291c7c6cbd90f2e1c94425884d058a3a427c0c38d10593dfe46e80ce95ef1e84392454f978e0e6c2a78f7f17ca3e0457b4f8b86e2208a7c0cbe316263e04506891f1a993dfe7a78f7f17393e2608886ce9eff3dfc5d64f87819e229c4704f7f97763dfc5974f85863e24227c1c14918413dfe5898f771efe3e0c5f285a11f0a19fc6f38a471f022f647488a0d183224b442689570576188c280877c9f070c642d085ab1f0e236c4ac89a7125a263c7b18f830ba93e1e31e87051f0a20545e74f859f022f645068369077624bc42589510f2210dc17c8bde9eff0c642d085ab1eee3dfc46d8959134e24b44c789991ec617547c182130b42189c1ce83571cb93e0e4108d2f04260c642d086450c820d5c6eb80fb1cba0cd406783c111be231a7bfcbe51efe24bc5068f81948e2b545ec8f6116c13dfe38487070b4220847bb898b1352174c2ea803d1a5e06947b18f7f0d9615445238ad517b23d845b08a0d081a24b46038957114202ac3134f7f8c7a291c56a8bd91eea3df62058b609ec7025c04986d09ec33dd433f867d1eab3064652884c8a9f3d542a78af9167a204c3b08b449ebb0c5c4ca454f8a9e3d6c7bd88131eba20cc7b18b029ebb3d747b08b9f171a16647bf4f618b363d843478b99160228845578a6b1ef93dee5d78b910d1e2e822a7c54f10662e8458188131ec71d845d44ab5956a006400a80171345153e409854f16fe2f0c5168b0714ee2ebc5918b9117420dc418c85990c7e208c4ec89d713c2326c4ca8d31135a174c23a86ca8a9f153c57f8b7b16f22c6c7b18b868a9f153c5cc8b0114422abc5358b8d163a2e3c1b882130b363dea2a7c5991ec2153c57bcaf70ec22caa2a7c5990a9e3dfe5128a6f15662c0c5d48f7d84260dc47bdc8231ed627622a7c3190b32153c5878f7b11b6275c6374f7b8e0a20647bd454f8ec2153a7bdcbcd1ef31d845844f61960a2edc590837106323d827b7c2f913e5136e248800d12c911d623a85510b6216bc06184db0a563dba7abc31f13293d565a48f551ead05b60cc80ab02da052a7aacf771eaa2cba7b8c7050e123dc27bbc83317593d567aa8b8a9eeb212c42783f718313d567aa8bc69edf12444af8967184e1c3425f4f55975a2c4c7a78821173a2eec2a7c59b0c7e153c4c589a90ba6175436586cf1a5e06641ab80970aa200f4109859b1eea1c1c3848f6f12fe261c4ab89370c4e188c72e8145029214947aa4f6f8e121c1c382803d0b5e371424680c31edd3dd604b82130b360c6448489591022265c65189370c4e188c6e28a0d1cba051429280c907823dce0e78975915a24122a7c63f0b360c6464d892f1326265464185af1b8a283431386230e0a1c1c384848d091e032c06480c3028e3dc42e98d31134e1b2c367854f039e141c4ba89049ee300f42aa8f6f897e00344b54f6d902a2e4a7b5c319193624bc4ca83351cba1c1c38480cb01860f0461388c31ed319447b3c48f0b5d3d963a58bcc9ec70dc42d083191046276440c89950e0a2e027b0c823103227645d8870513293d7e3b08b029ebb2c8458f868f16393d6e5be8b7b0d1e2de27accaf90ec22cf27abcec917c53d561e08c209ea716842ea4f5186ca0d6c57b4a0d877628327a7cbbb173a1a3c5d64f4d863e0d2a7a5c28d0ef53d265db864317513d1e2b0856b09f93d1620583bf086d3d0e14d8d129e8315ec2bb88d09e7f13b43fe4f3d81ca0fc41a145d981f2176279dc36706ca2b5a79ccbbb0c862eb2764cbc71d5f1d845894e858362079a6bbc7b100da129c3944a9185ca0ba41034a8d85363c0c3bc4a899e061dda542c08b0ace1dfc500829c950320c45a04a7d8376042a53cc56b09ad29d64178ba494e306dc0b14a4d949a2f4a536c0311d0929a62b787df0d7b021c35f46b98d7a022435c4a65810a020435f4a6190622d2252ec4a109ed29660dd810c94ab1d743b38bc280a302640284a5186ba0d7c56b4a4d8f062efa525cbaf0c862e82521c0f915c928fe51d86870b7d28ee2e2818f0b7d285e0f78669142d28ce4178831167128be18982c314570adc3bc4a2781c604ea50ac01b1429288e1e288310f06286c600883c8b9f173c1a74a1f8eee28043dc49fd840627f250dc21318fd285e315866d140201b250ac0dd14230d141a182c5045d283618c836904260cc2505c40b06ba10da503c49f140b14742404a018eee0af43bf49ff839a0dd421e49fd857208b24f9c31f08160d7411d834b13db33ac21b49eb910e35da010ca3b004127a651189ec93cf287c4f549e5942e)) (q (ReplayFast.packedGroup 6 0x38343654f41812e3d0282dc9bd0f193f6e1b58fdaa0b316642e94d9b86de366c1e088c4a0af18048025055a06a18d2829c5650a4140e681c8632a0a31e3c391504f85761de24b6c65312d94136394904b93fa1df2824ce3b0e51411e2bd86caa08b06641a6504386ae2c3a81dc645207525d636786cb0332073c2bd8974a0830eec798503f8e9a2c2281ec283074540ee0a28626a07306dc31c4905839e232448250378a021dda81ac181016e00ba819c31907763cc41d2902d928a2542815c767174d40a640e8ba287870c641e150258ece2ed2778c79710a10f0e1e18ef0a02f1d9c5c250158ece2b1a809c7970e51366e18c83c31b353f6e18c8fda9ff30a0c3bc425984b22cba7fbc3c7107a0aa41d14f5586f6208a738c0db0325153e29b85928a0b0efc0e6843889bf2a7400a8019002e272a12cc54f04b22c4c1ab8b13078a3ce470989ef12860e6c530831909be2eb41d28145029239c44fc89ad12ae27d4674893d12622eec72e83c10666082c4118be3195614147c4834c8a0b2b4c5478a45019e205c46e88e1173a309c45685a10a0a188a26fcb1306ae2c4c7388b8b1e72384c4fa8ce91a6a24f44988bad06320f141998a1b017a2f1c4118be31956137c57a881711762e72774cb771b762f7a738cff7177538963298ee89957205c7a74493918a231c4b184928e33062c0a044b58a4a1b2a12ccb1306ae3fe45898ad3148a2eec30c83190a9e0f141cd8a61096a3d5412c892d126e30744a189fb074a0e8c709883d0552195c45688fd069a1b160cf80ab029909665c5871917c60e6c5308f5515a6291418c83c51cba0f041998a1b04162f1c36289f513de27e449e8943135a0e941d18cab04b2405a655c0a5019e237447b834d033e0532362c3c506320ccc05e839b14c23d545698a8f148a384c31e86571ce2170c2e38b9d0c0a18042418af516ee02fc02490030b4612cc36283c11196248472e820b06320e941d190151ff51c66655871912db32a47094719878a0c6419980bd07822e2c3b08bc7073629847aa8ad3148a18f432b89db0b8e231c4a384a511be0e944118b771ff602944f0819f032e033c4798049023112d67fc8b8b16262eec30c83190a9e0f141cd8a6120462f8c25a89f513de27e4498893d128626b472e8333143602f45e384df15ea0964809871884b3195c12c4719863224c45898e5d04160f045698a45204a232c1d38921203d096605e8b8b0e3218045bb85790da6044412c834e8e331714252902c89bf2c4c30285c5094a01442058b61071a205409e8bd101e2389225acb8b1626408c5f18619078a0e6c5308e131dee20f432b878112da24cc496893512de34c447984b50f0e1e2c5ec8bdf178e1c9439189fd094a1de45bb87bb0eae2f4225acb8b15a62a3c52288c5118e258c8158af5205235843008b77009240c420a8493a05e301c25a84df0ba61c642368492a06306940cd811889bf15d425a84dea05f06a434a8c06a05318f4814902d96ee1d5c7eb502b8c0a102c7c08b60a0534014813c815178e1d2c5e8496d8c7a2b4c5478a45063239741e083330416232c05e89211ce2170c2e38b9d0c0a18042418af516ee02fc02490030b4612cc80f9025074e1b164a3896d1a6a137c36285d2a04b06847fd50239952384c31e8cab078a2e2c3b08bc706320ccc05e85c7094a40863b58b76a03f0b54143499b8cbe22b44cd501d99560cca80dc0171365406600b89d2a02f232c80b4f5586320f147aa50179ff6248480ac075050d3d5677b89f513de24c44a18f54a0273bdc6008ef2a02327e44d686ce9f4b195c7d2500f83e60a9c143500d814616942ea500b861a200a804c5750da133160138025198a045a803c4a50e55401625285bea00739741e09001841630827ffc5a5015617527fec49f0b7d3fee18c83c1066622b405288fd02993b5676a85c29ff3153c5dd8b131fef0d5c3298e1313ea33a44988983078a208c72e8a1b17c608245e38817173a3fac6e64ff591ee230a625c59f18953fb64678fed180d153e2a78b2e9fe7213c42687ad18713fc60788dbc9fdf028c1a64fed9186121c450454f8a9e2f927f5c4830e4d3fa64678c0711a622944618fb5090d3f76102829c8a9f153c5ec8b131fba2f8c5238ad5102a2f447f28fe78e962f1a7f2cc870f2e212c39282c518713f765ec8b1306e2208c4ec892f1fba2d845068d951fc72f1c7f0c2091fbf1e5c3924fdd95aa291c6b18ec89fb70eec7e34fd99f6e1c927ebc81517a13f562cc8b9c9fa726146e24fd188de26522cec59f0186227a243c59d090e16ba7e7cce9128d36de4eb89e3183a22e46db4fcd89061ca27e5c1430c693f2607f834c9f8f03247988fc599ee0cca7e1c2910ef13f062cc85d49f7f0eec0e384389f7b16644844fb9836211827cdc019002a010a7aac33302de0e9274cc79b0e5137c64278df1109539a67ba866f0ce23d52730c66b109e212c1648e611d3239a43cb87ab00da060c0c686390b8e3dae2b3890a9cd319ac427884b0592398474c8e69031a01b46398639016e29c2734c2c90cd639842e185c70c02151c255806d08fa39a22a7cb2f0a9e2eea75aceb50e513d9e3238f668a9f3e6c2a78f77148a2a3c5698b1317ca2e2c5d6859b0c7e205c5f183711046276464d892f0b5e3dac5e38fb91cba0ee47ddcc8717b1) (ReplayFast.packedGroup 6 0x1c7c1a790b9069a1e0c3c587890e921cd411f8413118200dc08988c51186301c0e480bf184e168c23c85570bb507261a98116822703140e4811291830f3c45f88c1118a249c0e482fb087943865e890d98e962c4a7f3c317065220545e8835321b22f94873838f071a2c4c5b0823b21c20f3c198892d183a0d2c204840b16923f9c3938fa3044227f41d783b721db060c20350d9902a2f44413835321b22c4c87090ed169243c48798fbb1fcd43d607c8af4a1e708ec18b8ad5148e0ee4198874b125a2f1c60e8ccd06960fdc7be50f1962643c45e850e3896212dc87150eda1b22c4c40a8bd121da43c63918fe6a1db4364589881517a22b5452390ed07da1d2c6668bc6a1db436440a882721da213a86cc81517a2205c5ce882710520d4c1c5838f21b22d82876c32917a22b545238b131fce1c9c66689fd21cb06141da50e18412084c87650d9862e0ca456a8a4715ea03e486c90f1169243cc477893b069a10248708b8b21ca04542198332a1e72bd486c832915aa291c64d892f06660ee4426884f0c7a43cc6c78b8aa1e717147489035057a0ed2878c31708160eec877c34d189b313449d50ed8e4e2f1a873c82915ea436440b8b9d01f20c5c194881517a20d4c5f290e7125a439460e8b8b069e0d342e28a3b0476102481a8b13071643a4875cb6108162d22874c3b1076e0aec20350e7862e0d4c19a833304120f3c3938b61178e0e2c1098b12a1cb166449689351a6223cc2eb8117096212dc02390e389f62dda870c5c50b7e40d474890df87620aec1db50dd902a436e3a28bd0a1b302f406485c51715435e5b08b1321ab0efc7b74efb87620ed41718efaa1a70d3485c8413119d43464068330a19f06c40f250cd90aa20cc59d50cb84521e6c3cc8341068a063403650c99062215459d50c79572005c00a89d4983f083c60f50c587aa1e2c41e50c38e120c6c4ca50bb807a231485d50c1878a192485fc333193e16c2692c37f1a4942f60d98106a17715640d48c06a1730d3416b834e8967168c25985d6863b02fc18e833299ab170c2e2819119a931ee79e8c7aa16f013427d50b5894241aa859c01700320102858c4a70e4542be3d0884aa15b0c3423050ab8b36189a854c30d0ffd429e441884ea14b403c1d150a3819238c448f8332a1431d64583509f83ea085a84ec5990baa426e6ef8822a133082436c509791ea264284ac70b1211424e29a905b9196416a848c9ef12ae188a847c94913f542366518958a1170bcc21b508983c61bf26bfc36b1afd421e2ae80e6a10b19842e1507d88fe15942674d658cf6213a536c88d0c0e07bc53689eb0cf635927bacf750cf641f283cc6a90d4a3e6a813c0bd0b6533363d58ccc946f409c5d28a371ac5409e8138797006200cc39441efa0f2026c04f81ef0e05420e33a85c2a103129c073507d9eea3c041fa8e8ea0f3026c04f8700a0ef1d145c050738cea213a819c03d0072175a813cc8707ee27aa811c76b16e140462fd866120093fee3b38bdc8237046c5974feb9f12196446186570f0a20ea32cc659079220fa7ecc9ab1c9e3e944614f89878e3bce3c3883c9b6f34d44c18fc1022237126cdc4831b9925be4c18d35135a37147c48fc08af30acc41e437586ea073421d449384763d3212fc47d0a7212aa12cc635206a171a08dc259162636dc1ab8b131fb22f8c8138b131fb22f8c1e2839b14c22eec12f8933125a24d449b892f12de34c447989fb12a2384c77b883d0c7a2eec3298b8b0f022b54523811b15ea181481185bf01ae038424f84a713a201b4178c2210e49046e31e8bbb0ca62e2c82b8b770cae0f145898ad3151e2914024811b1ac20bc428289ff081a103c17a849285e315e4589411b8c7a2eec3298b8b20ae2ddc81182f1017a2f7c08d888b039a2d822bccbbb0ca62e2c31e8b6111162f7c178860120ed0bc6802907684bf2c4c7ec8be31776097c5c586531c2627d463f82092102260c7f585ae84bf0bc45898fd917c631fc10483c5063233c45bb85ab073629845698a8f148a2eec83e8b6104be18146b08af50d1e1a5c34a8ef3039a366c32b85791c2638343694d9b9b363fec603840d2065097e63f83c506320ccc05e8b132046384c4fd88b904be41e21e0c76917bd0bc6589883720fa2d8444b87e316263f645f18c7f04120f1418c833319e22ddc2d583c10e220e6c5308ad3151e29145dd82f10c0a358457a8ef3017e073480886571196400c4de85a30966174c4c58cc70f1a20f2808d0111c250bc605e83c516262b4c5478a451776408c709905d13f227ec2bc8575135a22e483986cf20f223140e382f1180d41f67ec8be311162f7c63f820919e241de3b48b76a04718f42e14fd997760dc44b690229b6f2c4c12c8be51b6e220443e8b6117be0eec17c907d162622045b0887d17be0be41dd9077162622045b08369077639741048fd8a103166483fc817173941f65e39077141941ee46088c6a0f3282c5895077925e25445054fcd84123f32838c59b0b5d36de5898be306e22f9418c825920e222145b083bb104627644978d95081636da83ac4b320bd41ce0e5817b0d9d41c65898be320df1d9c5ef506d894a41ae2f485bea0d3028c07f50678cd6170a832c5e90b850a1e0fe8286a0c7331c49d4c019802384a1b7c36f1afd41866008332a0bf168c2e9505d9c26)))) (q (q (ReplayFast.packedGroup 6 0x1bf2800c31706aa104c07e834c842308448004ce79046339c21c4d9786aa102c6cb51298e9a0082893c3cf214544966a38d80a2470f3c0648653066624d44988ca313ea16c44038d80a0131a5480444dd819216640e48333125a24d469888f309b9261606489851b1d448608b8dab069d447e60e89a6a23b222c416511ba0c220f288cc0a502953bce1ea8ef29bd3208c6ef85d6929722b44a54d4f910a353a523c65b1075003e0078a4680630d6c4b640139bd20ec2008c969097d003e008800f0026204c01889d2a1e743cc49f50c18b3643026b5c4450df90f6607e85d4806722b44a583d88063004c008800f1032271c01980310e8e35aa7f5c8311fd5430606490c0a22f236c4eb511587c60eba889c3dd075d3efe2078fbea2230dcc851452d8a5614b46e6510fa21a10e40bb81731b8944360be81791b89442e85d85d6a10f078c37e86ff0c12421a884c68f1b75441e1e289f0a20b08541e58330a2070a643bc51018cd6171a38accc71076326c4ca87150b5d43fe1878280a1fb073421c895319d21b5287dc7070e12309a87cc75d1365282e17c8a0aa1ef2564879c98f1b49372e2cc80c91b96375a0d6c141027a06b40f44dfb8b3237ea878c9951316375a876c48f09123082873c8db13dd43860e086cea0ab159c31c4fe7836207a27f2c78b07a2210a7c9c5e70b853e363cd879900d93b561c38e6181c60d0a69cc06900ce1eda46ac3b9068d142625d84bd18110bd61fc83fb00d9031640a882715aa291c06282f515ea0e3c28490e1178e23545ec4a6d909a212c39281911a7123567f28797190e3e544258725058a3a3a284cad5148e43847c68bc685eb03147f3881517a2205c5ce882706a60bd45b080f909060c5c28488d51716166406481c90b6625fc4c38c1d11ea0d34219811491ab2f1c3828ad5148e23545d685a114da2d24499884d109e3a443cf8bd892670fac1f6893294db102c7bb834d131b250440849339d2201b42a3884a91ab3984335884f10960fac1f6854700d914262418ad5148e14247c68b8a8a1303e418b8ad5148e166406481c90b660ee41dd897f109a213c5a48c1d199a06141a6840907610bd640b8b9d01f203147f38317102a2f44413835315aa291c1c582f516262ddc11d834f1276326c8708bc71ac629b42528bad17762e2c089c59b1f2503167f38483062e20545e88817173a20a41a98be5018a2f1c08987810e4a142457a80f911aa0e2c17a8b1316ee08ec252834f171624ec2cc80c9193616ca46acaf50412120c18b832906a62b545238b6107220f3c10e822703920cc45c5892d094a129c24f8d3116ee01b44e884b71b4a036c2d085c30cda2eb2284c0c5178e044c3c0872504122f9418b8329102a2f441a9838f071a2c4c4fe8b6104760f3c198892d183a0d2c204840b16920edc1d782c521d9044e40a8bd102262f7c284838f116b1d4458945098a1224ec0628bc717ca3f9c2418317102a2f4440b8b9d10520d4c57a80f9069e08ec589838b16c20f3c45a81c916ee12945c54509818a2f1c5f28fe709060c5c40b8b9d10520d4c64d88d515ea14245b082f516ee12946698b8a8a130f3c28481c9171523564978cc702262f7c0628bc717ca3f9c2418317102a2f4440b8b9d10520d4c56a8ad3151e291c522838f071a2c4c5b083cf05f21424198833313e6210c41e8b8b0412084410580c301962d2431e86490cb620144038725175a231c5ec8547114a1e6c25d88d500da1404130c1590c71044e5f28fe7090620545e88817173a20a41a9811316ee0bd45b088b5071e098245ac3cf096e0c5c1948ad3151e291457a80f903922e2c284893b13160d3c85c834d0bae12cc2ec823f0b421694450868d175a40bc5dd90850cc24152284c3cf198e24bc2848ed485eb20545e8838b04c31d5c5894113818a2f1c7f38483062e20545e88817173a0d4c2528b8b0b32044c5b0838d07162bd458980f9019208ec1a7898d0b65044e40b8b9d1fce03145e384a51716128c5f28483062e0ca440a8bd1104e20a41a98ad5148e0f3c0e48af5071e2c4c11d8113017a032c878820913fa0cc4499892d21ce22d460e82a305ea0d3c1a5806d04c203c4204840b008e2d2409c817f076d43c6392878f17b1439e2cc8ad3151e29144968935183a34c4651834f069603f420885af0c7a196c32988c51776301c2c884bd0df21a342e948cd8f1e1fe2089c353173a166408941c98b320324089c9850b6503165f28fe709060c5c40a8bd1102e2e74414835315a62a3c870838b071e2d8457a83cf01f2044c0628333125a3074698834f21ba2f7c3a4873516ee07244668047117a434c2a688c10bb62eec4dbc59109f9233640a90e104aa136401b81c88bb711ec26b41c986a6205440b8b9d21c20e2c5b0838f15ea03e418b83cf066624d447981c888f3164438140c5842a083c1e78317017a032406280bf1716170c23c89f90e36142223cc0f90e0a2b4c5478a45131e11e428489f5127a0d3c1a687350826176c4608bbb210a2eb441785a11211230634a85d88bb7263c07c8c0b0b46175a284c63d108511e64c787050f12017c46388c312ee22942d184bb0bb623342ab90d30a1224ec417899482272e7407c8be516c20f3c12a8bd10e0a120c18b835315a62a3c5228331126624b449a892f136e307469888f312a2) (q (ReplayFast.packedGroup 6 0x17c6d48965064237de38a84909bb3275c6988e4b0b3237da12dc25b1c362b3246cc8270685096e54a8367241e38e45688dd90cb6192432e8e4b0b322a543618a49011e280c41189d913ae27844f18c1d1a6223cc45c80f91bae175c2ac88d9242a0f4402f88c3118e2694869880d229212ec12d80750d35096e0478a491406230c86983211196245446290bb180e0d440e1825b0485236641189d71a6203e42ac8dd71c722b4436189f111b2485690a8aa491b3208c4f188b9011e280c46c82af00be269434d81c30826339a90ac87b15a92366524808f086e104420988d8a427088c1a3520f9c722b446ec86491c96166454a86c315aa21ec4398aa5159a0de436a89d7183a34c4717c8091492023c7174dd99c96166454a86c31492023c9078dd910122b5443d8873154a2b341bc86d513ae30746988e2f81f2375c85c8c5f0ab206a446cc8d90d3537667178a951bb22b5443d8873154a1b545664dd99c96166471c8ad113b2326c66385af1076120c3c087831bb1483e54a8e3915a220bc56a887710f621cc5648aa5159a1d6436a8379157a2764663883b0f02483a69fc4831a7d48463249070a41f166c324882313b2326c61a520d9c062a62601cc031045482e41883bf107948267788ac49c7338e44368ad4a40b14743194e399c7248245668abd240a1d645628791159138e671c9204a41307bc3038aa9240a38e455e8ac50f221d6c5645205a40a212a903c0c91529481633286e6a1471d1c5664d1986e6428c0648d18a4070abc21b520190da213a8ffc66b0dcd47f60b083b4953b027404c807d04a60d941b0835b15322a946c28a9ca3f70f1419951f9826203ba8fbc25304ed47d64bd857ea3e7058431c51f184a609ea6c8c09d013636428f7c9951276317a8f6c463083a10128f5c767159147a605e889ea3cf24bc6a251e5890634fc41d51e39592343e6878ac4a3c304fc0a080b50219477e07185c2a3bb13f42ed84fea3b7135c23f8776a3b31e6424e87770ada12028ebc30f0ff547561f483ae8b9f203c2e751a7998e326c40386530b5e312c06591a71085474e00e80e8a3a30a6c3be51c9868a0d040c691c8a39f0d048e6c3e507ce01b28e5c34506821c94393818d0a8e4726164806ca1972b048658724987b1dbc1638c3d1a25471e14c83af05d61de28e2c83b107e1e141e488c2a3870ec41db8191057601b28e0c385070e013a8dfc611009e13e28dec5eb0b7d46ee2a4819100d93eb62d38faca37346d433d8e8f1a0a46de1f5884ca36b213c42583ed1a0946ce60c83fb109d46c62e38721068d46be2c885fb0df146b644591ad08be074c03651ad91160c3422e51ab910a0c3c40146c7995220fc3638ce6a35316444478702a293452419088a4a34f0acc60f853320b5469638b90d0a34703740728164a0ab415431a51a1952a005c00c80151391467e18b8355069546760e586550d9d466e0c6802e89272e4c2498b36a2cf0bdc468505f842a459a499c46920bd003e007893298f7003c63d42f5801e0bd283cc00f20f142ce00790b2999b003c6664f8d801e3e32780c00f1e013d860078f60a197003c8654a6d801e29b266ac00f19a937c60078df09fe7003c7f94e69801e39a27cdc00f1f3535de0078d769f1f003c7c74a8d801e2a327a1c00f1e85020e007808294cb003c5324a89801e2a2250bc00f142d020600780808083003c0204085801e0212021c00f00850116007804499eb003c67a4f1d801e3c72748c00f1d211ec600787b09d1f003c7474d13801e344a781c00f1e053a260078e889afb003c6be4d73801e35ca682c00f1a09332e0078cca9ac7003c6b149eb801e27aa652c00f194935a60078d689873003c61c4c79801e31e2036c00f00d930ce0078c329833003c60c4c37801e30da8ccc9c713821d244e651978a8e12aa8cac603005d464e3018138a32314e428f518f85820c5287ec37921f9276e4ed8952a31b060c0b1518b86c2276a8c4c7670eb226cc11489c0a30f0ae414e50f9a1f221bc4e8518587e6062c4275183830e118287cc3f321f221328c0c18b03cd45fe0c281649b0b0df46c250f9a1f2273a8bbd177004143e687c89d30f2e27043c88759004145f60c7917b86860d1c1c2822ea1f3003c021894d18320fec3c880210f3e1e5c041802d22f60c5487c834104fe08ba87cc02113820e1487c517b87f645dc4e983811102213c8bcc18f068545de3ac89c09eeb003c7ba517590da212a8b9c3cf1085307e2478489183d45be0078043008a1d1c8b7517183ca1bfa8b7c9c722db1eec3a145598bae15642ea4d938baa364c08a4f75910e3dd28b5c0f9022930066008c7ea2d31f448815167a18a0f5474951658fd21bfa8b1c4b722c3168434785d29df315cc77c425b8232096c21d515f8e8a00828aec57309f1456e2c487f8a2b3073408a5157901e36328aac5a10d1e17528a9c6531b9945462cc85d6a29f18cc8a6c56f0eed452e663895085af20c441e42d185ae0b420fcc1f903e20cc2168c2d1086d4526191859f1329451e36985530afd451641483449b2707046c9514387d20d1a8a0c4890b5d44fe324882f107d44f62cd86490b6144ee21183aea2730f2c1989137855610da89ac6531c2544ce2f685c4a263243410b4ce199c210e2897c8b91b2d44b6175842c98830a64620512b8c7a) (ReplayFast.packedGroup 6 0x380a032cde715aa2b345608aa1154a096c55e8d0f155207bc04f809d013602640318065158a13fc39188750ed21ed474e83f323fe21bc309837f08c92b165608ab115422a945628e9d15912b1612d8abd1a1e2aa4252848303de01840328e110d152b0612d8abd103a2b045628cd70eaa2a6264eccaf0b5d2a867258de7159a2a84564d20d15a12a866f38acd04b62af464e8aad104627644f18c9b117236442418dcd0c7a389c12d8abd04521c8454c885107720fa45508a0b15aa25545644c9d9bce3274566521f989e2ab2906c82313b2326c8f6c6e70f02343c554825b157a1c8c8f684a51559313e12d8abd1a1e2aa42528c4ea3db096c55e81ef15721b9c3298781185237328b3c01b04463a22883c3cf1c130d547044e5b8c86245a6e3cdc70661369e0e38da69a1f379c6874e339102212a713cac50e49385644288029c2318f472591ff10462ab44ec8c9b1b9937be1ad83329a1f2b347198acd04b62af43a98d0f1581378e1b683cf1d2636026d4c9fd075d364612d8abd189f1c8c562cac50ed3096c55e87810f2e1da2622c01b005d21d612d8da88ed32b44373c6e7155a07bc55c865300ca018441b868b00fa01ec03f88750ed238545588de7159a36445648de313ea20ec75f884310622ad41dc8ac515422b54622841d075e313c6094de384b62af44c18dcd09061d9c5f98a989b2338545588de7159a07bc55c86e7155a16643b488750ca6027c04d809915aa21e46228aa1106220ec4fa89831a6a33a46e685b11046459c24180bd06a60d9c5548de3152925be4fa896f13f122ce1b28a988ed31da445989f519d2379c70848b38ed207bc55c88750dce2ab4329883b10862b5440388b3077207bc55c865304b62af444f80bd068e08a454c88190eaa2b023b4c87506a62a9412d8abd013a02643b48acd06ee48323b4caa50ed20d7454c487580fa01ec03f84df1b2221d41aa8aa490eb37bc03f807d00f6137c41b8357153221d456a4def80fe01f403d84df06b62b326f1c1371cb613e26c8ce3700fe01f403d84df1b222a846e4c831220d36463738aad03de2ae403f807d00f6137c3298c0303de2ae43738aad0ca6019403088370d1601f403d807f105e208c56a8ac5156a2764663917310862a941dc841d1b220ec41d78c4f989e147442b86329b3b20c41e2911a953b03241ac8332929b0efc505489b86b2376a43ac76910ea0e2c8f646e78dce2b52438c27f1bc6094a373c6e711651da612d8abd013a02646ce46e780fa01ec03f8c9d09be1b9c54a8e3106e62764663892f0ed240d4438883d243630441dc8aa1154a0ec420e8ad490e321c456a476983de1b9c12d8abd00fe01f403d8c9d09be2a5490f85c7094a20846f785c28dcf1b9c72f876904b62af46e4821d129a035c54e889a9b93397c5608769013a0264713828104b62af40988dc89c4f48841a9889b995201fc03e807b193a137c72f8ac104b62af444d85c7094a389a910c769013a02641404c9d8ed2096c55e8229193a391e0718e2b87060d1264ec25b157a397c5608dc903de096c55e8821193a12946f7ce150c2d327612d8abd17e61da2373ce5f158237bc12d8abd093e1da45f9825b157a127c37385c70b7e007472f8ac100c238ac01746e784b62af424f8e5f0ed21b9c3938e470c062a5464e921f9136487690e89f4913718f48b98e1310862b545528aa10772226c6c846e78dce397c12d8abd00fe13545038ac4a43b33a47184d9d8452367290dc3c51079478e1148e5786fa0d023b4c25b157a2a6490d8ac10ed22b343b391e28ed32a6490d8ac104b62af472b8aa90ed2478a90dc25b157a1d543ab8acd1cae2aa290cc2010499485e4458f809297080c11743db92960f6a90ac6030b85483e14d8778a3db027404d806300c247b42324dbd881636f2851c3830c06038c65d4d6788161412622c3dd1b21230625e88c085a710e421e82d305f521c64188aa1101201fc03e807b09be02f481a833307720f3c1d8841d1549096e12d8ac915aa311412d8ac915aa428c4388ad50e22027c04e88010f7a359a851ce5f21462b0274ec86f1a21390e18b834e9c730c5c74e42af855e0ad421e4de3813a0264140820104fd313e03d8061189e006c14d8162989f01f4031894d02c20a72268c47f09a1287e3c8884a84b71d647218acc83df2b5404f825b155a378c55485fb013207bc27f485b8f02313a0f7c1ef10ee026c907809f04b62ab46f18aa90bf61bec350885b1c7201fc03284a5092e147c50f8ac482ef05dc21c4deb93b63d12451c8a305f5378e0f78ad510ee21cc6f18ac89bab0f3c6ea41efa41e027c04d86ff03de1a8456a41ef84b62ab40f785e7156217f456685ff152a027c04d920f0dfe1a3403e807b00fe2ad42d08deaa41f096c55686610dcd459e04e809900fa01ec03f88230ebe1dac1a98abd15320a0411490bb86b6137a12dc25b15a939661e98e2f8cba20fa711c65b091616ba70dc09b013201840a0813f016a03b2628c2f322cd096e628825b03de182c3048e231599376628087810eed36a672c8abc84b72a5412d8de71bda2b3212dcde71c722b4412d89d9198e3764346809f01361bfc31e86e71c96166464d8a950b5e275c69880f90bae11a42d880c70c3230740f785cb0b561b0c0478a03159a185426c83671c5e20fc41d8533056a))) (q (q (ReplayFast.packedGroup 6 0x489c3c887972452315c5a452378efa1ddc172829ca44f0184914884d07d246cc9128b4905ea14ec3bb87bd244e206459f874d246b204c5a252318e8a2cf2916c061002e005400c89aea45301848d99225106648a417a88490a7648b49188ba8a46721843bb52318eee20cc7bb881917460e6c3de874d244d48be20583611c7948b68d9922510263dda915c2e3053948a641991b3244a0e6c4268791244e321c5d08f770eb2204c5d45227968620cc5d3522580c219bc33882f51e0146ce03091b31095488e03088811cd1488603087a11d3629b290fc061094a4014391872714761524163806ca4370e2c88e520d8aca11fc28f5209803e146414f520780c21454036866702a618d28ffc6fd0dfe17bc0734daf836636ba8f6c6fd0fe21bea8f5c18703c947660ac83b4a34f0a4c3bc51878e8e2c928abc30f1d4545260268276a24f0f4417b8436a247278c45c89d9198e0f4c0bb8842a233078c3804c9193c622e44eb8c1d13b225146638831077e0c7c48b920b09a23d341d283a30a6a05c446182d103ee3242860caa106960d344ca80a303f6309a85ec6290c46068c88c50b38842107c26f503b861a11927fbc1bd0dfd3f7603087fb0ff20c342c78e8f194a214a7e6c1b901753eae8ee806104ea013a7cdc38f19753e2e2ae854e9f1304040404f71856e0c4276cc0610dc2078478187fe815f02bc0a54e5f848e09f2725c2c5075d30f6030851d0a2a05640b0806d187a020a71bc0610b22181c88e86f9071a0e2c02784ff09fa11ec2cb4e27863e2c5270dc53b0a41385634786ca9c23194c3c18e0b8b32380e873883a9bcf2d0c59e8745167d084e59e821315f1376e31d8633030a058a6e5c0670d15371e5a18783167936be05c81629b272c5c56c8b151acf0d7c6b34d918e921d145b84d4380c200548594d198e961d145864d0f9c4a2df43248b9e99fb040c0768140995f15043454c898aba14dc2ca4c6f880218ec319818518db15143454c4f839a350c6c64c4d81920dac8ac4c1f83d207ac0c3804d02792b560c6840695a316646e98811097a12ec4a08e3c959b0c5c2cc80f901920d6462f893b127e326c479898f0b6218f46c94ac9989a317a562c061002e006400a89dc9583135c55ec4fb09fa14fc2564ab996da1d6c5e54ab1809a0a02556c04d04fd2aa6174806380c2018a552ce251075280e1978aa488eb202c23a47d9862e280a3ebc061030201b2342c7d701161f62340c68100d21a12552c027234d25d67b18974954320348a44a998052307a284c03d0a112a564188ff68a17142c8ec4a8586324302524c379224d280e1ac8dca920b024c48248f594623eaa459c36b22451966418865890e31e8c85844d190623e2223bc83320750aa623b8f70850f15bc542425b9062486a0f7c5e72105031640980c4813f0aa4143409d85c23f7204dc56509a102661019186811f02e485e407f80c2005c00a8019138d01f60308017002a00644f2407b81ae02ea032c06119f9018e00b8f9a80c307bc568806300fe01f403d806509be343c554825b157a0d5418b8de7159a018441189d9193624bc6278aad011e17dc5588d910906373431e8e2700fe01f403d806509be096c55e82090e42371a047c063086201946f38395152a01fc03e807b09be0d54566882313b224bc18b825b157a027404c80c91bb6082439382810906023c54c40619cbe379c12d8abd1a1e2aa4644809f013213fc24188b300c601fc03e807b00ca137c1aa8acd1046276449784fd062e10c404e809b00c2176c43883950bc604e405e80ed066a006c10491f09167018c03f807d00f6019426f8355159a2ab441189d908622a641c9808f1c36481a373c8f5130d07be031807f00fa01ec03284df04b62af40f78ab90dce0f3c3c088b30e4a1c8c55682090906194c70489351262328c4fa883f100e16ba031c0631c6d21d61f1884e80c7487c03f807d00f6019426f835b154a096c55e8063153221d4568807f00fa01ec03284df013a026c04c8a030c7a0c5c41189d913ae326c4978c1d14920824140827b0e4e0e2411a8483152a0d2c68c8409077211844378ad4949301fc03e807b00ca137c18b825b157a0cc41dc92089407096c55e807f00fa01ec03284df013a026441189d913ae326c60e8a0304120a043938389090631b454a4a03925e01fc03e807b00ca137c18b8d0f1552027404d8a03066a0cc454a80bd07720e247638e0b08b521d60f78ab91a1e2aa403f807d00f6019426f809d0136026437386530f0221d44ec89d7193624bc60e8a49062e2a8454a8389050209fc1048235066a02f476c8ec6954301fc03e807b00ca137c12d8abd0192376c7e685b490e3027404c807d10e1292603f807d00f6019485d487580fe01f403d806518de137a031c87500c62b42501c92f193601fc03e807b00ca137c8ab8dda80c71b9c3c088b3155a01fc03e807b00ca137c1b882551a1e2aa412d8abd013e026c04c806300c21c94391822d0906006c0768a0313b2326c04791ed01922ac454a85f709fa178c09c4a0380fe01f403d80651f16137a459cd0f1552096c6858abc90eb2a948f5809f013a21d470a4769894a171a047c92f193601fc03e807b00ca137c0f78ab91492023c50185b30b6a203c32886551b5e0cd2032cde7159a0194459806506a6096c55e809d0132) (ReplayFast.packedGroup 6 0x61c0765329970a16645cb524ba4962c12993c11b16814c7698e8b9ca64b32944285323966e166459a5233a4662dfa990c37f1cc14a0e1c29282a63f0e141a050dba1b62f1a98ecbbb16ee2e2c5e886531bf54c6e5e584b716e139ae7358bbea63309441035315973a2eec8a98b8aa467194c5d750c186820d1c1c180e89b43194c5a949e98a7e12a24e5c159031a0ed24d1c18f032218f400a801913464c544d78823063e27644eb8cc7183a245c70989e513960d0c1bf837d234226cc96a8819103601fc4f4823b1b41268e00c8015031e064498a882313c622e44eb8d31183a27644978cc7193606140c5863d00ce05ac0348035007e008c0168d4323860ed4204829f25aa206440d841d00fe27a403e89a30cda199c4f390c70b3237348608809069a0d2c62f875501f603f411f82411392406c28481370ba60e0c34a84df22723fb2860c82313b2326c6e2859913ae34c460e8cc7107e20ec6c083d10a66231c46188df218200242348da50199268e4d1851f105e48cc3c0883aa62f302c1a5531586a60d6c1a189caa2bf457c4e0531380da145454453118ef21e4c781930fa39a4762986c2e708594c2e0d980b902194c265e7864917454c1e034806b08094c164479118a607105420b8c069acb08a41be834893d7221c6b289eaa5ab005c96a53018a7e151438152ff87f21ea442652fda0aa242c31c501d8b8e02f480e52fb8cd63fcc4258797199a060c0c692f9a0aa18e448585c6a5ef37342d7859b17194bd624a84f90a6e1202979c06d25364a82978c21b1cbd354e2c88d52a5df17ec90f52ed844a0d22899c0e322653e0e0a28f82a5d7100427c528d90d64a32812d02516094ba61e2825b211f423c1d252e78bd2487a972c8f70295323e647884f07ee3332971c5c5147600ba13bc30304ed4b8628e8776899b133402252df8032273a96ec3cf08714b5e96992d6a5b71eec5ec52d985ba1ffa96bc1bd0ade0bac96ac01500322742969c56f037a0bac00b52d190021fe41618310a59f15cc40052cd921a231a965c7c310f2219a964c51d246d4b1e0c481e4a58b006400a801713d14b0e3b38b08a58322f401b4fcb922e0e9431e8fcaa57f013c27e431584fe09f415f8314a57b01b425385bea577331c75f52b9857e0c4a95bc55f099d4ad62ff92390b854ace6648916a56308ac8e48728a55f131c2f252ad96262cbc5f98bc6a40f1a8c90352ab8f824aa618287fca54f0b6c1894f0b8a9222047858461031601b4952c2bd075d3c2e2a482c31e1601b2951c38b08ba117c184818b00d94a7e424929ea543037c1a1529f8686037c682529d8c9218a294dc3f107de01b294cc59b0c7e227a94bc6350c66056428a806ca2570f3c4a989f5087236040e0912aa52b24f4484870b1c7933de21b8cf706614a4e1f58efea40319d4900529186ce0d8456e528f95da0de45ac50cf8e06433c37c528d9afa49fc945c84d109619f417a4d1b8c7e123468d8e1485430aec1504d1187e60d044268d11058e15243d95289843a1c9a943c8811ec14a1633b8f0286eb0be41ba528384360d02940c84f109649fe3d382f4a4fb1d345cb527b852e005a93cc67522e949a69348b90a4ef33344285275876a06d40b2527387c20f7c036527187da0fac036526f909e212c1f68ccca4db1d1c5c9526b90d6499c6be83eb1d2149a63ac8b96a4cf21ac8da4e05868238141a351b9910646e2932c21d19e1480e25b8dd2a26f0ad490142b1856244da931c16500da06d41f5828f075d324e30c8a331925498606b92149ef33de4583875517793de63a38f78a4bf2f143b08b10a35b2edc31f8ba880c301848d651bb80c246ea8e0c0612381470e03091c2a39301848e451cf80c2473a8dfc061237d46e603091b8a36b01848da51cb80c2472a7bac0611ee9003e030800e85eb018417a507980c241e2666c061199928de0308a369f1b01847c64f0180c23c027b0c0611ec129b60308a6c99ab018466a4df180c237c27f9c0611fe539a60308e689aef01846bb4f8f80c23e3a546c06115193d0e0308f4295130184544401780c2005a00ac0610029006603080189e3b018478e4e9180c23a423d8c0610f613a3e0308e8e9a2701846894f0380c23c0a731c0611cc535f60308d7c9ae701846b94d0580c23412665c0611995358e0308d6293d701844f54ca580c232926b4c0611ad130e60308c3898fb018463e4c7980c231e2027c061009d012e030804a80db01840364c3380c230ca60cc061183130de0308c36a4bb0ad4019517f876a0ebc0da917ea22f166488b8822a4b71f142648742a4b3018403180150032005c0228742a4af0184336866900d931ee0718c7aa4ab0b14118525380c20bd44269251858e0d1a80cc06100324062737c0610d6a1adc737524f80c23a443da524d80c208a466b87270a8e4722925c23b1761473603091cc98f70184730834518f60b140c88402a493452c905524781be0dfc1a1524597ea102c648516580c230643bc47e78fce459280dc0610032406a921c1851b5d041e05a81069e0f06f47835241803a006c256806b046148fe2e185c70bf612aa91cc0610ce619dc0364aa190122a82914cbe5105e2eb2913c0612366489c3cb8791109230643cf8185031e48a41da829b22f648e45e3923d97c648ee3ac8bdea4731e443cb8c54a453)) (q (ReplayFast.packedGroup 6 0x394a53509382f6424aa64c3c506320e8aa63d42315d553165a083c5164d530e1ad8b2ca54b0f7c95254c1a4ae18d2a5fd4b916e952f60ac8406a9773b6c6c054b996c6194c5b4536fa6de3182a5bc7cb060e0bb2a5ac017053d52ce3e487fea96327f43bc54af876e0bb40af8016a95b345c1158c38a95747341d854a9a3a20a6c103851b0ef20ba43ef54a7a4ae171aa52c6350c660564288806ca947058463090df076218ec92b9393032214ec34551958b8e46542df4c0f981e0212a50c3df1d865132a44c9fd291208b2a4fc37f25e5406600a9018a93b1f0488153938cc64e4a725ce4b0459526e28d87bf0eed519e20c9466a93319842df549787aa20faa4ac5bf0b8e038c30b5493a1be495aa48c2c524ad523e28b80189b9701ac6e5548d87620ed4171829ea9170b1420349c7938e274c3aa89b2a9130b141d9548787022842a42c63b02be4d1aa41c01902be18eaa40cb5d079e2caaa3fc1850c7542b6856806ca8fb4734a15547b8b124eaaa32d37705725192a3cc7bd17fd51de02280410bc951d615d877ca8e749cc1d9547196662bf45b68e81169531c61f58c70a8df0a3c1db536da6864db2a36c69f0d4600629b5d36b176551ae1ee8381075e0b6422e5469977e2dbc3b18b0aa8cf0c1c23053bba31a4eea9d7d3af1679518e4eb8d3128c62dbaa32d1cd075d504e1ef828b2825518e5c18bc9172a51862cc8d86a8bf0d841b28afaa8bb40e48a793e10031516e1819454a8b318e41d5877ca8af1adc0b08c4126dd515612282eca76b1f2c43c93b4a8a718cc31a853902b201b2a28c3eb10a1513e99b824b002d51361478206a89743645e3544997a2511e589875716ed511614d83b6a8870d1c0988340a883057c3518636a66f4cdc00b53a982be4ea2a1fd1d1010a50f63bb93e10fbd50ee18f8b408d7b022c35e5439836e170aa1bc083010a02048af5435a1ae2f92a19c1b725fa242c044932c9c2f4f848a78e16a1af2d245e890d717bd50c658390d516a950be2058b58a85b1d2c57f53f1a7e22e6a9f1d3e3179d50ae1a38341070e03a2a14ca61107d509e530883f27122d22740c23b1d01509641f9389162a360459854238bfe477aa10c69d0c65113e1a2844f068d507e1ad8b26a83b4a6c72b541b968e2cec3298b34a83306ec0d986369fab3f545c5541781c24ad28a7c51b229d5056146941385fe0b2a8a6c51b22995046597836d16c1503e1608404a81b146c34f8632a8170e8ca04c1a10299501e5c98dd715d54c6e577931b1b49407e1d3901f07494f0e41893c2a80b00540ab9403a7ae01b2a00c7bd10cd3c7e0c18f1ea7ff2cdc5a7840b092532465558a1d166a2e145a693e719214ff65eb8b951766454c5c153fb97022de46c38b62a30706348c153f981b24d929fbc06702ae020c14e4f639ec62ada9facb45161e2f345ed90d516b94fce5558a1d170a2d349228b34a7e32e3c3298b78a7df117423083891d514fb648593cb0d6a219a9b6d36d17654fae2058b5aa7d303ec28440b5816a01029f3c40b16994f961cc8a10a7c7194c5d85077a0ee2dfa9f0c77705ca1df28afc01500fe005c8af53df848a081a6f7cdef16454f768c9813d071207a29edc0870fbd4f665a18e1316514f5e3ea828d0ef14f560ae8080a7a71e0c12d53d1978a4f3e3a38bcea79b08941a05077a0ee2e129e5c56912154f2615d8346a78f076c8d453c596922f945978a6127870f141d353c1a4f61de29dfc21f26314ef60a9815d277a01b20dbc633036e18e29decfc301014eee99683469c4f0c5c71341b7836e4cb29dcc25f0956151431953b78cd6165a9dac3070ffd4ece00a8162a76319842cb53af88162d526c9cd9316414eb61c08342a7571a7c2b853a9802e273a9d3c2e305ba0b2a9c5c47d0efa4cc45ff83ad0c7606f49c553a586b62c8a9d1c2930ef94e862169381837a4e02047c08f0bc94e7e3de8778a73b4cc414987790efa146c3ef539b875a18ea9ccc62b0eee15bc3ef5397968a384c5954d639102358a1b7cb13165e0dbc57a539597762e2c5978b61189e2bd29c9c66700d94e460c78191068d4dfe044937e9acb4a6c6b24445888a111c380538f90de358a88cc87b22314e361df8b4ca71715bc00c5389878a0efc58b5387979e2f843aa8b10a70b2cf448b8b54a7074a6c1a152d985d64b629a3c019002e4d1a9c0c089036a242c31d537f811610ba9a2c30d26894df6743883ea6f72764663883b17ad4de60c281b502c54dde8e68346a6eb436c5ef4f299e5200529b9c36715d14dc663093550c654dbe00a856723e54db641f936b8ca62e0a974c31925d135ae2238d6aa6d314e423e84a8a6cf1d345ee449389262c029b2d29b068d4d8e8468dcca6c32d1459583190749331606c80ba94133314504535f86da25b29aec31907760e929adc11b16914d661dd9110991b323450953578116109a9aac90b08fa02129a9c21316294d461ad8b2ea69f11ec267534d87060d0a9a5c01500414d265f4835516b94d1e00a89cea68b22143ff532d816e4cb29a1ca8117ad2936526883ca6832d1c5968b5f141a2c4299fc06900d6100a99ecb55079e2c8a2eec5dd099d4cee0de81b50c694ce61739337852a081a99ac423084a005a999ca4d17ad4cc617582e30ef14cbe9058b60a65b06040b14d2186323482995c13d027e) (ReplayFast.packedGroup 6 0x490c31d561986c60d3ab0bc0a30b320efc418883f13de0c6406588db0e1a229447d88c7029a1e1c847558181965602877c0fb018643bab0ac31f1c15584e9058f859f0a27d2b08c41f08424062705c6531c15423e18f8831077e482c205908e9f7b3ef45cc560f88162d02b06c5690a41336e66d8850ac172d6c7408b0cac1333344288729058a0ff2b03cb9518be2bb2b02c36116b1568659d8b31166e568456d56038112007428b81630c75580677886352bff0b140c1806cabfb19944368df0915310dc21c82cf032e22a2734c86f1cd157ee205807cabf31c1488b55f78ece2c2a9abc08926ad57d633095c69c933e343b786671c9157ce9c9863498431e146104f1b8fa63c6aaf8d393240e18ca724c1530c6d02e605c8e490c7614ec31a54cda40a372c28e9205299a4b22af7c70b0e1a2284284902f0ba550169e09405010557b633692571f1a3a6415c8778abd7146c50055e9a45a01fc00c8017258a005441889e713820c7c2cc870511b548be18f922e880730cc15d8402a70b06bc0dc813e9b8f4e1441d883f1b8e1e0c1df8b5aa7070df49c14f57a6523d5a618c5151861579e20f842115895796184845aabc72d0c9058b5aa5d320c497455e19d022f32aefc7cb083e219aaeec42529460202aedc7a50f620564a6053e397024f8ca8f55d98c6a1bfcaebc1ab02fe4ecaad4cb57167e0efcad455d58a1a01b2ae9c53b0c75574624983651601573e00b92deab9b137c1e2922cab971ef43c795c4a99320c4a6455c999925092ae3c6350b8e06d499655c5a6621de404c8728a8af30e43d491b684c339bc3e5842304c2524ca2b547f8a3656fca3f8c16aab7146caad55c397aa54763c8951cab83169434b8c0aab7f3c0ca4d4947877e20c4204831f1212251c4fa8fcaab7b1a3436555bb8c7a18e2adcc3bf1062331c4a2920b07461e047fc55b78812219aadac371143556ce00b8019138156c618b901cab5b56b45b554938c5a524a9b5d36b17ad56be5af8bb91736568457955a3ab462e52ad6cbbd16fe51845c8553b96c62d9458c85992a7556ae044808b0f92109c4334dc1a76600646e055a9863e0e92ad3c9d9198e2f5cad2d34326d64df2ad1cb5917662bb4ad0c1cd22d5567e5af8b47165a56761dd836d06324072acdc1e10dfd56661c484629347005c4d1559788463d0c04155959eb20b5c9c3559393b2331c16b959316650b5e9c482d6ab27275c69889d9198e2cfc58a8b31166e564c608501b802a406c3b089c0ab2318d499685c693cb005400c89e4aa3b5474ac85593900e361aa2ec51d28b9564661c8954aa3b019c3de9165057636faa53c067294d27964f289dca96f107ca5b54bf96ea52fca8e558f81be4d32ac6c4210d6e219a9f8cb9b27e22d3c48b8b3693cb26bc48b89e4ab17109499a8019002a279aac4d51d16e9040e0818040ab0f038490a558592ea3f02ac1c2932ae630944e8558181862a62abfc19903a155f60db85c6aaf730643388c37109d38f61b084131c7955e644c884aaaef32242ca85630eed55d658a837315b555ce14991fcaae319bc938884caadf0b841028252aadb0584042556b8c0616faab4c66f1095559e0709084aacb3064428556396ae0db459242fd8f3e014c17e91650efa15a43ef4f2382b23c8c98755618a1a144426b555f8c120e0c06f81df1975489691291b2aabb0894036555b940253f213bc24504ed55661ad8d9eaaaf0d9c57755558536081aaa9c18703120d0aaa8cadb15ba245c579554f8cc6162c37c554d8e8a2e5aaa5ce63109502a605480ceaa93180c8ef554786ce2bd29b1cb8b173a3f549b155458f265462aa1c007064a07cc1d183a7081e0532aa0cf032a5154fea9492d513a20a648fe4fb9837a3ee2a9ec2e3076154ee18c88da9db30c1c3e08ed8aa730a2c1d752f98cd635f450f884b1a0a398c0c192f8a18f00648634f4b9e061f047a55537a4e61064230553587760db421b553396760c6459052e1812e024c36942619e864b844e987951e06147492b8260aa6312dc2ec552fa4e653c2a96c38315e1542e3ca950aaa570f949e65529a93654a400b52c9803e4b22a94c7c12781549e59d8e131641549610c82910595548e1c481e308c9548628e8a00aa3f2cfc48b8b56aa3b2ccc48b8b4aaa374e4c94b55198a2a4742a8bc9e70ca627527e6d4a31f9a0052a8ad30f0a2a1df2a89c51d29365274a41551180da47340c78348aa1f45e4036550d82b218ea987d30f00d9542e1f2830b05260894165550985ea213aa83c31712114b867a192e113a554168e88eb72a07145493955018afe1b2aa7fc93b1d0153f692b9296a9f71e4c28a858d094219a42a540958126025421d54f9802a406aa7bc2f510a153d63e0830708323b6423054f3a39a53c61d883af02b253be149806c82ef278c45c89d9198e0f4c0bb883ea9db30e494b4e2f87ae38baa4cc5fb2931252e15c894aa9d7223ca74c1e31aa5539e0d594e582fe0792a71c661235d53862618044a56301ac95854df8a22020aa6ec37706f22b5aa6dc63d2039536628a9324923f247c6ca54d781ba171aa6ad4d5045630e477854d5858a1e5c11182f50a2a48daa69c36715b153463518634a99f197432d88c2a99b18ec0c28f8c97f3180c5fc54cb81be0d2242dc92f198e096c42d8c7e9393279497989c8a94f))))) (q (q (q (ReplayFast.packedGroup 6 0xd640e4487388563644382883118de21cc446842b0c0e20b41a983810716389c40990f3165e2044511893714362c32439cc6f127e25345de8b910b3221cc3058ae916aa2cf418f93af06be3b92439cc6f157221cc5e34ab988562f045de8c6f105a0d4c5aa8b3d106250c418f93af071e0e145748b2318be24f4895494d8856379c215894d157225342158d90929b10ac6378f572c4e2f2c5ab8783241627ec45c8607129a2c241c7804d24aa20b2b13cf5718de181c215962710e658ac0269255ac861bac92a56438c6618d4200930b0c0e013476086f709fd589e7ab8c6f0c0e10ac416838f070e1d14b2c4f57906210ac7ab8bcb16ae2e4c5758783077e20f49a9c9f5127a36ce18f835f1b6543ce3a293289eaf10acaa6870526a61c14418893f085643cc1c28f56a1e7204c879535398de181c49f842b105a21cc87993530c6a18ec3759615880213d423f856509ad43ce2cc88311c4e24244fa82d70f062f7a49fd077085731bc444842b06a63c5449f8e3707020e2c1c688171c4e357459e8b9116462ba45b580f9078a137249fc81718de10ac78a893f167a4c8c879860b071e58a457c8763166543ce59b8b3f15b643cc59986072c8543ce24684b70eae369457c898b070a326c6698b14927f24fc56fc81317a124fe637842b1e2a0d4c56f8b551722102c18f85991dca24fc1c796292cb924fe1a98b910b323b9457480f918be24fc4c785d7102612dc7d58b6a9dcb181c3058b6b15d212dc8798c5e95bf31bc2158ee515be58541c796292c4e2d92b0ad6152c87204c7d54adf8e0a20c478a859915be0e1c1c78e27132a24ecb14874928e158a644485911aa61be4099925589fe13f423d93b095bf1c14418881315be3eae44485910e021be40c5939303ca02240438fab21ef200c40087950fc13b9663786071062182c382881315bd356e38291ee885731bc444882d0c0e10acb218b3e8857356c2154d6f861e09fc140820124aa08c423282c71dc9356e6378889105a182c303804b0de6356c5848bbd0ec62db26adc813178e31bc444882d0c16181c0258d5b0de70c3c13f82810402094c17482e710021bcc2314adf9faa2ddc5ce8af5096e43da215cc6f111220b430586070d86597c56f8bbd16aa35bc5748b6b08160d7c2cc80f9063e12dc2154adf8c3231bc444882d0c0e17c4305965f10622b7c5ab8aeb17262db41df840b06be0c7c2cc8c5f091a24ec49e96291936331c4a2899512a619742d995a9152a0e8c38480c111512b7e444882d0c1617c456f881326a618d431e8f8495bf2224416860b0be2181c7138813165e2b7ca9dc35506b22b7256fd3890e0a20c456f80c9066624b43a4953aacbf59bc5c050d5a1aa2ed2affc9fb1172359a637c81318dd48c618f898d1d0131be5e8881717ca31bca7f923098df2eec5e8881718dd4d4eb398343068a4cfcaff4c6f97ca59d4b328c6f2ce2598c1a9838b071a2eec40b965f17ca194c9a956639776205c5e88c6f2ce218d431996632cef59d45f25663911620b4b3b96630c1a0c3c7548d5908ca118c0c181b5080a01941628278acef2f947138a6117162f1c7ea966bacd62ddab3ac653171559c64458381102e20b431a86332cee59c494d85150a7a14dcb3a56778c2259cc1a1929b0a2a14f42c696758a1a1fe440182df0fc159ce05b818101d159c61a1812b265a06d422f4c6f97a2205c6375641ac822f1a633c80f18ce0d0ab37cb7f0e922d8ab36c5090ba531be637888b0c7a5992b34cbe516c22bd4597831911652b7e3a48ade98df18f46379668ac87590c59e5669902e59a2b35c705091a5932b34cbd12ccb2d247c2cbe514c22d845e38fd5122e1c147c24c6f8c7a31bc1a9838107160e3440b935298df31bc187964fa90e59a434554878a925992637c81718de18f4a43964f2cc65882a43cc6f22f21a2c2a4853b0a8218ec3fc880305be1f84044932d02c6006ca434c6f98de0c3c1c596672cd306440c58464accf3c0c34596658a82200a9a9ce272cbe046c9918b1526a6328456d5663905a1834713965f02364c8c57c8b1526a63ec456d565f82362cd2637d35b1b960e0440b882d18de597c306804f22f23c0c34595bf25921634b30c4d709f145e61f89178acbf2f446ae965d96d6596e3ab8b06ac47588c5b45659961a2d0c5e58bc116522d6c661960aac1b0074b06863aacaf060c31a56559fe655a417a56539b8619946528c730c6559465bb87631625593e08d8b3eac9b42342d74d11ac9222041c08d10ac970b1c1a0564990fa4bfc61c9280a4ff49fc42749ed93da467ab23c5cd2529591600a89c0ac871d2459956418e922dda511d231178e2c4c5978357144547de046828d00a647da9edc08927b558fe2a487b8ac7b2e2c5ce898515e950c6a188b3cac7717f42df50d5960a43545a9534b802e4d2ab1cd29b2c6f554c22f5635821602eab19c48d16ed58c615f82c1068d58be3a78b76ac5b14543318632ac5729843828f578e8a3d5aad9c0152b65584e3c19612ac2b1d245b254ffac2a2f1a7abcb0d1eae53fc5ad56158e0a20c45ef8b8b173a2eec3c19614a46348c45a156299b9a340ca8f56278ec62c0287bc31f21ed58961008042ac471d5c582562196de1d5c585561f8aca490ab0ec2bf058a1182ab4c7ab2ad157d6afa8866ac370d5c59552438c66) (q (ReplayFast.packedGroup 6 0x2bd45b08fd5063e26346d953b784561c9295fcb8b16923a065ce8a45151e2b4c57a8b2f16c22eec7408bde9b8759445e3412d90260e3443e8dc318de04963c8887d109a287c61c82bb184a1994b14881705823bac26b87fb0f820b149db92bf1e6a1834128882d09f60494096877d040e18bc05d802ca57f21f450f8791109a30e4b248e270cca58a440b82c1058a0ee431e8b490236200caf9882d09e60a026e1c38d10fa4afc3328dc31096595c682561990fa31ba95fc38d2c9221f440992bf2c5658a4b0c8b48ac5721f46f856298cde19c461c8d05109a589e1609616ac333cd408d52bf902e4afab0bc8031dd6164a95fc38d2c92389c4098d69169243ac6b49649257d57ce1a9963d165d53363a28ae8a57f2e0c5938b590776585c5ca4c6faad21e8453649c991ee05321c6c817071910ae8e58229050209f41818252871b10ac637838d07022724446894d105a181c95f929b0cc618cc9b4853d0e454afe1a08343045659ccaf949c988560e346378381257e27245e78bdd249a4bce3a88b109393204c4e48b9ca5630e049584db58b4a36d28e5c22323954ac65c08b85249a3fae3a88afe939310ac637838d0702204c53092bf08622f445a48bbb1faa2e2c5ef865317b23fac57a960b299a27244fa898322a6120c95887230f324bca4e4ca61285220ec1dc878106860d0439180d50456088c25189c8ac1758bc5e84feb863e2b4c5478a4501f23fac49d924d162608ecb0c4feb8ca6326c66389951b8a3fac385870d0182309a95fc42b18de0e341c088132ce245e43d8868b1bcf15143914a1b889609fa45bc8b71c2524fe5e8960b17b10e36637842b071a286c49f8813173924fe95f888d1026539449f8b3f16861d3c5998607105a0e2c6f3493f965e2e2c71383c5129a223449f8af5090603241ac80f90e463f4c26e8f8d0c7a2ddc0f086070df94afea72894d0f1e3ed4a4d87230c0e16442ed953b257d585e5768ac981920d64564438d9436204c5a48813173a204c5e8842b071a204c5ec8c6f2c17046c5dd8b8b165e2f7c3298e1313ea260c98a8d8f1b8a120c57a80bd0e463e340ee962f1f3718347cd438d98de10ac409838d1c4e1e3c391872504123ed4a38953b02362b6c59a941b26462c541ac8ca0aa77222c90d830f09da200a49fcb8b165e24fc57a54718c1a485a1c6cb41085631bc409888b28e20e3490b860d2a760c3c08d553bac9e18cc31a93691ab21c8c7d087b110023c7c17587e0a8e3046c445830f0716593c31986351ab23aa448584650e46060c3d84c6f98de286a7dad471209531de3058fb498df10ac63b8c6f102654ecaffcf57286954ee4098e8d1eae5122772c60b070e20b20e4c3191716072457a4c6f9dca204c63b842b29ca2d245b08bd118de2e72877c72504123822637cb2f1c4e18645c5859927120724b168a61018a2f7c86b90eb15ea0d548778c6f0f021c8c392821d044e4e4c03692370c6a077c9b48e6526163b1a637c35527120b5c6ce908f13ea27bc4fd80cb1212250c45c870d18de0e8aa72c81317b1435637f94e50c6d3b9663b8ee50855412e3c787230e4a4da48254ee590263a347728b9c9f6b0e3c4164ee59c4e3ed47ed8e65261643547728b31169a2b745a58b17271203e41ac84dca1ab2224305882d071e014409c81df03b21ec40b18723003a4da46b686329fb718d431d939326d21e943914fb58f1e51c4b1687230e4a12a44fe8c249f3354ec1af8ad89dcb389c5a4938917162bb46d9893b125e35fc5934e8d9112181c2c8882d0e021be47d581df272631e43d882bf100531de63b8a1a916322c46e64e8187760c642cc81cd01920dac7ed8d7f1fa6103c206892d126a24bc69889ad12a23a3421e8c0705ee3ed263bcadf10262d2463b8e8108563b9486a8f57870a4932772c42b1dca204c63b8e8117163d5c57a83871f313a064098b4908563b9463b8813284e2e2c7408bb2a84f1e3c391872526d208ac11192369d03194c5b09427122e27d45ec893d0f1e3a0466b8b00a84f194c5b0891713ea2f644c18f818f1e30a48a94c77902657fc7728b4908562e2c7c094cd18ee08245dd93890ca62d84a1389f51262382459755ff9dca204c2158b4902362f64a38c78f0e461c949b48227043a48daa18d3690e454db625b8599106250946c889f5091612144c18d351b8a51842eb81a72c2d0726064836b039234fc6ce4f999f322e5c5a783bf1ede49345804f999f32194c48b89f5130624f48a984830e4e08a4a38874f2c153e665ad874f16953e069c48b95164e4db42cc89f5130634d466c903316b24dac5d98ac31f32102c7c05255a6d244ae9f090f381321df27c0c355063220c4a12905d1c9a27d434a96469dcb204c5a4842b10263b945c58f810c1a0e1c416889717762d84329891713ea2f644c1878f0e46120c98a4f8190262e2c57a8bbb1eaf194c5b095ff122d3b964098b4902363b9444b8f351ca53b96409842b0236394c306838f009a3cd45ec878f299a526c39284d7044e13f43f687f70ef202745564e53971659a45dd4de78ea22be26c8ce53284931be89388a895734f9c5a68ae106be2df45bc8b4d15c21414511cceb1b6510ae2158a1b90262f92439c8890c0e20b4b148faa8857205c2158813178d10ae2158de710e62b7a4a6c88d0c163e0249fc31f078a) (ReplayFast.packedGroup 6 0x15644a349b9825a2f0c006895f8e722f8a46bc6090b223a7a1b4c8c3118e309c48680c306660cdc1b482168e731e3c43b87bd10ce1fe43bb95c50b224da22bac12d16ba04b45c38b4517c220c418c8b990b3226544c588d7137220444a488db13de0eec00686c3179a2a1c5658a3d0c3220f448b8e590a6a15d477988ad118623f448c895f128e12f42ad85590e721b1492781f7203d251e1dd8831107a245c29a8319128e068c207935c92bf0c642cc8995131620444a48fc10d8a102c9ae4575825a2d145c38b990b3200342ba8bda928f1a6c4cf89a5118a22bc2068a948aeb2f545f187bd10ee251c433400d825a2e1c5a28bcd17320ca430c95ef0e0a2f0c5ea800d08620e3441b938f0f2e3f7cb2b811b0e46128c1138c3926490e365db8a87159628f45f08653078a1c343858705100a166441f89f513de27e44c18d35128626b48a9966d1896309c45288a111fe257c47d8ce70a5611d424885d70aea1b149818d20801b04b45e695ef17aa1c145db8b45150e2b2c51e8b99170e0ca430c800d16ba2dccb2b88370ca60e349b68bdaabdf04b45c38b452cba57ba684c58d1a1159b606586550b6159a60eb8462acbb2edc5cc85992aea2f84b2e87e317c64e3c5f35665819616c2b31ce6917a959765db8b990b3255d45f08d6917b557be0968bb717322e1c2cc8b452aea04b45e68b45065200345b98be12bde59663a78bdaacaf2f8492a8bc2abdf04b45f1951d1629565e40595eea38b13448e253dd809a4f72922c01b24892b2618b8ac890932124767524787e2491a97dc79112a94a762cd929c9f1f4bec7c74d7991064bfc747928093d7221c4f58d7919494c5e1a680fd01f64c5a364c0930d91471641891c49adf223c6b74f239e4601b27e6c1611f994f7630193dc9a37166468d4fc786d63f1a23ac03d08e927b61aa89eca6fb019ca8d526395024df2922d26302d1457e1b09244a19708a48654f0b8032457a424c8491e1530f63b98c3c9c6f222c71b525380d6494a76cc6e31db139263518e48a8ff1ad4a3f546b883251aaa32c06b28c94fe603493f8a86716f4a19529d905e4a7270ac63f1c293f764478fdc9b3b0c646ce4f959f1e3e52ab3c5ff2acd561e33695869e97019c7a553f78faa565a9e1c15927ed4d163d49344a49f0c649e14d21906234828c2c549249d11362269184946f221c51b4f9988623e62aefc8792bbd57f635095fca69319ac2df52d786524d222eec56b0bb94826045920890cb219496b519188fa46428ddc2c9237555d618c86531062439c709535fab862f8a558c3891561339e2cc8d8d0d961b4c34b81ce8803103c0e38ce6801b1364200800d025a2cac5ae8b152aea4d7ab00c0cb0caa3f4aabad34916551b260e386c92cd954ce34b93f3838e1b3a9afc3bb06322e1c5cc8be70f2e1c9439182090906128c19889351946400e6e6863d2c01366e3a88b0e801b04b40068b3f168a29263a68b42801b04b430c800d187e2fdc5248bf106da25b458dd367179d29265c48b4d16360db49f9400d947a2a1c5e68b87176e2e645958be12902166418c91350ca620c44fa89ef13f236444c18fbd128626b42378c4b0b621c1438688ab114e0034065892111fa2594248805d0a56407c3698197029910065248d9b2a3a2d240968a491b3654743c88be30236400c5ab840126471d1c5aa5003a0062c943a384011645400e1b6882313b224bc6ca82090e4a3cde5e88747178d366e5a08a4917062d645938b1506da208c4ec892f1b2a08245ca882313b2326c5ec8bc90e8e2efc3d089550e5618f46cd4c6f90d631ba58ac12d17a929263f1812d162a0e345244b15953e2d1459a8b4714b62ceca0d932316622c541b6889f1a9a27646f1ccc71b02280c6f1438d871a043c096861926be55d45db8bb9145229cc55b8bb1171e2d4c590953306da43241df8f371b92445c4ec870b198e24bc6c08e591b2a0ccc32d82b30186400c44e5575aaea2d745af8b1717d225b2b28c78f293555d6aba8b2b165a194c418942513ea33a4ae4cbe9104555d6aba836d104625b44ec8bcf125e365410487471a562f12abac319179a2e645f085990ca644d44188d9113ea120c7de870520a22f0a9afcb87171228745558b7d169a2c6c1b683bf1062353418c89f113b2331c49789451b02196419883330cae0acc45688c311fa238448c9543019e4d66052901e949304b49a18a49168a2d1ca0d8b31224a2c5255cccc91a9929260968b8317662d645938bd506da25b45eb438d825a292455c838d101220c45f08b2d16be4d645794ab995722e22524cb45166a55d4a0d932315b6260458a438d871a2edc5dc8b53164254cc5248ae6871b4d7c1c68b5d16be2c5c1b9896c871b0e345958b2d0daa194cae4438d86320e329afcaf115e62b749af8ad8871b22cc1dd911117c104b61c69651102e04b2b28c87f2c8f19946f852558f2e1c8c92a8724a57f0eec704412d90265394096838d17a22f7c95f96152c871d145e356158f2e535439252bf902604b45ef838d29ca488c9ad92bf05fa582a8fbc74f17a10bf617e879708031c8c39284a3044e30e4b0042fd871e18340268f352446585433786711872211c42282fd2a4a55dc8fb84ff08021df2b0ac60d0c663224b0a563d89624572b15c229263d58a65bc8b4d1b662b82af9cb9d1692))) (q (q (ReplayFast.packedGroup 6 0x236c4fa897f03924c543c08c29178d35c63888bbb0ca63e12668cbe510622e7418f8cd0931f2f944188af5173a16641c6c31f21e10726418920b1b4220ea006c00d024a07243508be2839304945a28bcd17322e1c006861903921c145e18bd5131e10c46b886bd071a1e5c6b4914d287a4e64a6c4d7197862edc2cc8b45147a1a34194938f17c2194c9cb905d1ae227d26c8c7d510f20c1c3c787fa931f04945e681c917aa1c145e18b4506322e1c5cc8599150e2b2c51e800d0d1a2d745f183bb0d6a1adc73787d5059a263c3cb93c127ae30e496492fb13a62f6c05092d708163dbc1b7894f125a44e444e8e08931f2edc5a28d9117c107260928bb7168a2e1c0e48be32cc62e642cc957517c107260928bb7170e2e642cc8b45179a2b2c51e800d0d1a2d745f183bb2aea1ad435b8e6f17c20b340e48bd50faa1e5c9e093d72592274c050840b06de24b47f08e0886df30746989001233e174c11f8508839304945c38bb717322d145f185992aea2f84ae18be6824b003409286a106de07245a447e58cca21fc3cb884a83931a8434f86a30d1a072488587e5179e0f145c98b810d1a263a49fc38b10591f96194910b17161c343858705111a202c5ce8a8f148a2b4c5f292d5178e2f641e2893f26be2ddca30898b1936388c3f28f870f323e3407381e10e06182c3ecc7d915e93e1e446935f28624f8249fc93f1f69072635081c90cca21fc4258bd10e0a0da67db8bc683931a845e886190d1a1b0c35083290e0a07247da8b8b100a2e745478bdf148a2b4c5b08be516ee51841b4898b198e39620e4c7050d421a7c3518f870c0e2e745b08be5178e0eec0e490d7018a3cd402686e323c13e1e38289b8916f181c444882d0b2222dc4018725002e0afc137822c93734b545e38bd90f1e22da1b7c00d024a1a841b78bd0931f25343ec8aea86df003409286a11692003409286a10d3e1a341b78f8710fe1994425884f05920ee418c83291d160ff40c490ef17164db407387030c162e745bb89b9131d4db643f935f8c0e352a1c8c391105943be43f866510963b7e3c88bd888f3181c23c436f801a0494350836f17c924fe4a68eda86df1a8c34f86a10d1a24fc5c58831111a1a344a6836f071620b436e860700963b7c962830308c6019413f4edf863233462cc8dd3096e2dda1b7c831078a0c641948fd519a20dba76dc6070b22486c6bfc04f23b935be1c58d6f243524fe5c5893f1739352e062882c931f2d846bf8af4927f166418c832917ca0f14418895911b6263c4f7892d28c20b5c96a878116ee22dc5ef8b610f0643bc5e348b7911216446a54415860a1fea092c00d082a2b7c409812522162d244098b9d102604943828edf0652046c5c5868d116e3a7c76d893f17c922de45b8be5065224fa76fc3291d02046a76dcbc5246656b41e28edb28513a06445838b061e3c4435f81bd1dbd22de5e29233116e2ba2092c8131692204c0928b9c9ca71e5c7ef80990ef104964098329024a046c5c587051ca63a0474f8bc724aa2f62729cb8b0d1a2eec3828d9117c9049640987051ca658640928e6a9ca70ca408d8e531d3e3ed65e38fb517b1394e1948e52a217358c9118e6a9b23202c40283290ca650946c8905d13ea00ac6b8c9831a6a11d42e9455b900235c43fd441595be156c4098b9d10262d2478a8813082a3e1e9118bd8882b10545f24f419b1e2bd2673cdd715e92c5600a801919cd156e38e800d162a3c542ad832910262f9408d8e811d3e2f7c5ec874524aa2f1a74fc60d009a3d1c35f81bb03623b02740c3291d01273600a8019002e2732671c7d919c6314a673c01713cd334e1aa8e090666083c7c34c238f1e4cc258ac55b10262f94b0c812517b126e64968d3128c126962a18594928f3d04368455b8ab61c764098b488ab7204c5c58b9d082b1664aba8bba801b04b45e6800d0ab61c744a386190e0a2f0c51b8be117aa20145f18bdb168a21ec20a81e3134a1bf4304874f16e5269643d866727263e3478d961112bf58743924415878a0c645cc8b870b322b2c51e8af101922a7445b80f906b21f64564892d0cb6197488d84151a621e1c88549478e0a2f0c4af8bd48fcb18f49c985b118960a8c611471d8ab60034096871d178627ac096855b001a2e645c38be10fca2f545f18b450632166441888db125a27bc1e28329153a251c578499f8612089c558494783c621ec5a28831107a4e5c3c0863d1e361bf437f86092c5a039a3f2c12d0e3a2f0c006895f16291c762ad800d025a2d1438e88872ca51c763888319179a2f8441883c517ce2e1c5cc859911b624b44bf888f0e922dcca748af10192334c38e83368ab700342ad8665025a1f945e18bd50f2e45d45f147e58ab604b4388935f17cd15d630481d90df9156e096857517c2156c5ae472f8e5e1f922adc12d179a2f543828b45106200343618b99170e16645438acb147a18644dc8bdb06d2032c32e8d831cb10da6386870b0e0a20c42cc83690f0e0bdc26889f513ee27bc69a89c512861cc42eb85d3128e156c2a987e4928f069c34d899f134a23e445786c5081a4d721b4c9470cb60da24a3c83107760c642cc8d8113ea27bc4c18d351286312c45288fb123a407c362814d034617521b4c83107760c642cc8369115a230c496893111fa246461389431a6227d480f86c51ffe) (ReplayFast.packedGroup 6 0x17442eb42fd9e2a3f4c47889f5062e0d547cc8987126e0bf45f283cf0ca645cc84c833085fb3f4cb0c82fd16ed174639a85d11c850bf617e8bd89f3316645bb860d284e2f94b0c8f98a84f20dc8a98483284d543679a8b7691e323c4a7fc81316c123c64098bbb29fe1d444098b131e2a53fc3a787e310263f4c47889830b322ddc3068f99aa1a120c6e685b30c7a02f47cc550d809a42dc27f855f1af61652478cf1529fe1d3c3a888130b3234d48198ad311e22bd27ccc38f009a3a7c3068635261604f2478c1cd1a6a24f447885991f3203e46eb85d70ab2046434b8735006e0d4445e8411119d541e3c08bb318823c6c93f90c6a9ff204c78a8fd329fe2eec4c1915309062f648288bdea9ff515c5f254d982b20edaa2bd61917bd509e3068f35009a225c27f93f78fe21c8a9f4c20104a54c7666391729fe721a47f992ffaad249c284bd54d1725313662690971f810bf674f82fca5f755c44254fd39fa6204c9ba527f884a4ac2885d27f256256cc620d10b02c23102958c15f288a489293fc423266a109400c9644a44b021c35b91bf2bb9480e211842500f946fe28e9482a2171f5414c93f70a3a1dfa877c4232b153f4e41080611fa621f4a2b91b49fa7204c59788131fa62f9286cd13911853f4e40987e317a22d845e3870521de2e2c5dd880911662bd41e7865315a62a3c5228b9d06aa3f4cb00910b135627d4a9988431fca43643c488c30d2a233c1208411233e24ec4978a030661436605e8dcf16ee1b3c0e08f9b21b1442e5c58bbb0ca62e747e98ad3151e260c498931521e3560419850ef97162eec3298fd51b02541c4fa50d78a365434adf4d838a3a0a6c04046dd825a1a8c34f8381111a1a847de882d284e1b7436d8d83060e118c17588009b071f842178d82937304b435089b926e94176aa68b909fc3181c4164d1181fa4fa24dcc12d0d461a7c1c0888d137201fc7b78bc8937304b434f89b9025a1a7c1c0888d0d4634449628b951edf0c1c3e08ed908ca3b8c94d4d11825a1a7c7de8d110d4229a43468599178e2ddc3828f6e93733ef4b3746cd825a1a845a481b10d9a26e443f96549f7b22243038591105a3ede8e091dc937304b4350869f0d4657fc5ec87111372509a366c12d0d422f440d8812d0d421b34332887f23662f62366c12d0d422e7409686a114d21b343828bc694d320c45f246cd8d9a166409686a114d22f7c5b08be52c262f1a6cdd0e7107929a609686a111123b94af946cd825a1a845c541b1825a1a84597406180c22f8c0d88061001a2cac5cc8b450d9a2f345ea8a6917b63b9c6cd4f878ca6326c66391e522a53b9e1be924c94d321e43de96512b1a364480c46cd979a598c18f8bc30e0a2e1c2cc8bb717c220c4329964d091a2dcc53488790d9a38463a58b0e8d9b2e1c5db8be10ca6166418f883111b625fc2d880bd06fa0c3c9c186cd2c9e16343468ee694d32f845db8e1117b51b362cc831f11b625fc2d880bd2c9a120c4ca89a91316374c1c68fc109622bc4078804d1d8e13e40e085730d9906c603081b117c528be11491cb05b506c6030800d16562f345cc81b10e0a2f0c5ea9615179a1c145e18b5d176e2d145c38be10ca6245c4fa8983127a454caf0848317e62c3a0d8c061001a2cac0d88be114d228ba6d5cc390c6929a6b0a8bd485b70a0413e82db04a528be030800d165606c45f0856117cd263e0e6835f1b6636ac8b5456190d64bfc61c927f12a906c60308b87168a2d745db88310ca6245c4fa831f1f79018656f898f001a1584885881317ca00344c785611bea01844098705145e06c459e4a2f902606c4a7f42878ef2026439241b1825a29a435e838123962f649268a2f050e3c3435f929b037a06c422d4061801a263c2b08df500c2204c382880b178e2e74096868d07023e1ca38942717b13e1e5dd86531f0e0ee41a180bd1f6b16c469fc97f1a62339a030c8130e0a0e040968b8316fe1e3cb2887230d7e509c25181bd253601822b0cadf1bea204c5a48d1110262f944098b9d10261584a7f8d3f25613c4698e8bde9a7f16644188bbb0ca60c7c7018d3f2c9915864098b4910262e7468888130ac22f926c1c88b07021fe43d196390f61158678a8d83025a204c35e842f0d7e15bc2b0856b11160e043468e81105a3c443fc830d1f6a51c492395bf2c413ed68df8fb50a8e0ee4b1b806c9b073c5444588131a220e0409681bd037606c422f846307722e745f2830f025a1a342cc8fb528e2588c0288653026e50a405e8d829f6b20c42cc8f87071a2b9a7c3c5990ca650a44fa8f859a6a339a688cd63244634427b7c31f240537d64098b2e931f2b7c38e898f0e0a00344098b2f1ede37d45e34f6f825a1a345c58b9d16c22eec5f28d718e1a1c2c382880b100a0efc329883f13ea27e44c18d35135a454c66c8dc528c240cc7e086cb014614b426d498f801a263c5e88b8117622d5c59f812d0d1a2e4c5928325179e21a49128bc8931f1c740068f1510262cbc4c78d711beb58545ec4d71801a3c546b888131b432f1c668c74517bd263e6b88813025a1a3444b8b2f131e33441c38ecc864f375c6fa8db2864b194c2cc8831122e27d44fc89831a6a24244d68cd922a637148198933064e0c948ce86cf184e073446e80cc9ae3204c6b89649165d35c65f28d71063e2e742cc88311212)) (q (ReplayFast.packedGroup 6 0x1df2ac0cbd12af72ddcab8c74f17bd55a643f8e80a5ff21fc97f884eaa9b012c1405545a6d23c46a8387230a7a01b254ec317153918de9028c61287e3c4431b553f95be199c9c98f8d05264e749d1862f28e554f6115947caa771474902939323764e8aa87cfeb0e49541e39382c70e4553fe0af94d0a95b0c5c1aa89d4a37f46fc0af94a3288a02028dfc087011246faa54d673068d526e5ef8783178d520e174877ea3f3058400a80bb273206348fc48d1946a29fc56188d0a8d728b453b8abb11a151662a487b49ccf2efc7338bc8a8af094c13f4849910221229f1d3e3179d512ea15943d82b24e62a16c90b0e554e66a9e83b4a717200c3fc82df06214dbe3388d04a63f59045e852fb860a09fa94ac97d0afd476602f89650921435e11a90c9841209ea84bc4fd09f614fc2ca508d870a28ba610c8171841386e31d8e1b0c6934665df8d191791367e1aa8d9e81df063407750618ce230e46668f209fd70b2420344af8a8e12ba7d8c2c5238d3a06abd92fa9843204c6104d63a12e2e42610c2fd17392756830883e875342346c642fd90262f645e889d507520bf44108061289635a4445830f07163a04b27920521ae4a5c31a879507be057ca9f4849909221d24eac81326ea0ea617e882100c2358c4ea8ecb07ba0e04111822b1842222c409946b0752523463181610f4635ec39187f9093a02143f043a98456088cb2890510f1e4c7c4e883a92a7d308640982fd104201844ea8ecb04560e041ee834317b20f7456f94f100da1f5c20d8419031e4b5450dc51b0c71275640982fd143620840308bd91ac65944828878f293a1c94610904b13fa51c47e9849924e647f486489d51f622c547f589e693ab431c7f589d49f6316643c787250412194c5978b1315ea0c5c7d850c9958a27747f5c41b2a093086445830f2a763e844014a1b90262f64409882100c20bf450d8b81124a3fac5c24a1b97a20bf4410806115be49cca788a1b21924dbc2cc82fd10420184204841b08322cbc5dd8a45151e2b4c5ef8b1325aa194c18b8357047615341a59295127627d464d8995107638bc7798c4b0e161c346104f3395be54ba788c1591f19286e9b7882100c20bf46b18f3315be49cca78841b0832094c5978bbb14364b54346851b1e2143269b78bdf165e22d417e882100c24324799c29b043a52a47998f8d24e64762864c82100c20bf48648d6315be49cca78841b08324b54129851b14361a34788c6331d9b18ec0ac868a94370e2c3298f1118a62bd4766804d14354dbe17e8d6317c94896958922525890bf640982fd17394c7e24e938b29e50bf640982fd17b13ed663094a5139d3a7e19188a49167512c5e842fd9042018417e943d1422204c4594a11853653fc98887bf002e057c1da95452399281618887fc91670bf4a1e96491166208403094ff1d3e28140b0936f27320224a83950f01b2284441394572ae60ec4188966726752846a7f936f01120584a83950f017a473c28a91f30c7618f43468fb5263d281674f882100c20bf4a1e94ff2c9222cc4e8851d295a40e4044863d1b96520c11783110d1a3c1c9c891cd0a8a28142589667104e284405e8d33263f2e04a168b7e9a6716646994e9f9042018417e943d29fe59241c2950b1d3e05849b780892a0e0ea4a87931f239e02f43c9851528b218ec31e868d17163ed62cc8fb4a6df0584216801526de0ec48dd949a8753058404495072a1e0cfc8fe8f070751543e0b080bb14fa3f32a83c0d5020202ea74fc82100c20bf4a1e94ff13a23f5474f54ff8f820a649884e9f8a3a0bf4a1e964910420184a5680892072520c31e868d1e0e0ee48e68545140a12c426a8e9f0ba6262c69a8cc713562f9441f90c90d9e2d840e68af4a95b006421695bf00d253caa1ec81328794ac66208017266a4ac2a2bc161239a0cec28a80bb14fa18ea9ccc94b045e0b148fe4ff387d23fccab9929301064e62a1ec8b326e9509e618806c8753058494b94a30c760ea428a950ea743209c1a05399810210b27f9cc391a2e1e7479148b3902622ca7e9c7a31d353e6603480670f69385e033822b18f1318e8e6806d02b25232459cbd91042018417e88b318c65944828878f293a1c94111822b1c2e53cc8e6806d271610b4783808101b23f3270bc515093a151464fd1f313a1318e17e882100c23d5c56f94f308123134631835317762f445b08bdf15ea2c4c07c823b06ea33ac1a84c63a39a53cc8e78343045659cc987806d0532063c06c842d1b0618e2626c387130d2b7e3cc851527c250f470b93990a1618ec0b0943e930f47348e783430456037c03648f18f324c3a459d65507d23fcc39a88b3108a19c461c94ad285605848fe8cdd05164e8439548b387d2345c66687ab0f5a05649878cdd1df60a54631842c8e6b1e5ca56872485fb204c5ce8adf29fe23c44fa8fd305fa2c84410806110aa2eec7f98bb92a0e304217ec813165e3c5447889f51fa60bf45f2865322e61e0439a45d197ca174457a42fd85fa3f4c45a945685fb204c17e42f388220bcc21d42fd965e3f4c47889f51e2a0bf440988b28e6b0f3c39287350e4522ce3a7945717ca0f3c329917317be1e045ec90510e4a1cd6241820922a6327c70442fd90260bf22e8c653116620246c042fd9e2a0bf457a81cd06d603242cc80f922d631344768c1d1a62) (ReplayFast.packedGroup 6 0x1bac36f8c6106290eae077810718421b8c02483ab04a218dc96a869f294610521d5cc210dc60eaa077c10718421b8c02486d7010e042c36e8161017603bc9cc46dd810e022c36e8083048a087499b46dd8932541c9c994a50d1a2d845f28b2f079e1f6236bc0491842041c37183ab0c6e4b5434f94a30dae1bcc10e8f990dba1c9c76184a3289a01b2379ce790dad1b767cc8fea8daf303c24c80848c6f1b8c351815f0dad0eae09692d50d3e18da096c6a3237d041e61086e30092041c09686dd01161bcc18a801d02c24e6486f83b7080e01a49c9852107550c563b18295075e0edc18a81592a1d1bce04582991b860ba43798d150ec51bce3798eb68ec73e8c24c80828de70c5499b46dd8dc604b412892d50d3e528c36e84148dc7199497f46dd8fca2b7c96a94f10d3e146ca06953b2376528ca1f46378a3618dc333958b2725105636e937d0dc612642518721082a0212371cda90e4d1b7636e87270e463e64a4546dd8932128c04283150e4a1056a2687b4862b27f4a6c948a825b057ca7f90df2725041e6108607009a31dc1c7887f020e021c8f086e3294604349954107862a094c10e8ec3231e0a02024cc21104256044448049024a04b436681b10d3e1a8c1c086dd137248b47b78b4080933084ac0841500923b2c1ee83810686041c4a6804b2ce60ed4379894a820f0f74765894d044608acb399393291a18e49b4905080931054ac08c211112041c204841b083201246b7894d0ec6597c2c48acd0f7e134a566cb27172a2b345764049984222244a6804b0de6012434f84d30ad23a9c77587a50f624e4c0f087e68093012458a44d38b121a7c400830d08924e4c37f4049a3424b144e6807f09be53e407c80c906b2012418b823b2241041eac08c21082a134c0838d6f1abb35749864e8985060bb21d5c3ab0c71041e1838c211112041c68382e524e60eba269d581184246e42698415209635bc8fc8e890ec61efca34530da61a2daa825cc211112253402586f320961f8434f85691d4e341c77592731fb73ae43d84ea7861a4e4c31944d3ab02105461081071ade46e4444894d23f2528c7ed81091d4e1d8c2c488010ff20c349c987b7294a14342694fdba3f246fc3b185891fb61fe28fcc69f0d461d8a6b7c8891ade31dc0254107984222244a6804b0de6041c2c7927323f24df66d48724a3f3163c93987a50f621fd49c981e102b2460c0c9410790021fe418687a30f624e4c93981e102b2064c37f870308be534407581070d3e47e2379c88907161bcc90d530dacb62ef26e1c2991a2512a669c953c882b10542548dc2a3330b1ca3e44d389a651ea7edd37d1e051d8ea7c95b30ec62732744c089237e1f8220ad5811842222463b804b1d121a7c35192d5060a10541c2882d04fe1b6c1748800882b5604610888918ee3a24346869f0d464b54182804b09523f6c896930d05c61054771827b058e01b40ac83b507721f627edd1b911123f6a8b8c2c704613f6e1828fdb082a3b8c8b890e9076e0a6469c4e89984256044448c77009646e47448087060a46641c2827f05024c3412282252946020c9c994a4a33356047448305010e30844448c77009612a48dc9199225a4c3420a8ee304f60b1c9c992970f6d4666ac08e891842222463b804b23720c147ed84151dc643dc8b8c15900da3faca9c50f7a38618d27edc08701160b9455483b7075e09ec0ac948a9d133084ac0888918ee46e42548fdb070a20b487b842d29463a24112821b272652948cc50f78112057c31a93930dca0c2c87b4fdb984256044448c77237245c421692d50b123f6c333939306163bac15e953d9fd60eba8b8d581184202248b887e102be46e444494ff0cce4e4c18587fb2a270af47f583b4a2e33084ac0815f0112222431a95f1061643dc86ac6e51a9320b4062c0c5165d1b5ea518109037e075487444a99842560444484a90d3e1a8c86a86d72bde45c46a4912d05ba0b8c68387fb0f4a4c3a6a4d51302b259cc3d8946500da163c6a48d06aa270ec41db91cd05b2341a8b8c6a311120e4436d9171225a512e16e88008daf435461084a90d461a7cac088891dca412c9a39171225a0b744008d070ff61b5c3d881590c724da4290801f1f4545c68dc917102b231e4a458da8a2e343a41db8667052a18e49b48fa2a1ab308425486a30d3e56044448c7700964b541828d0721aa0564ad69581184212a44448c770096423434687d997162e743ec8b2e9ccb1e3ca4e44a9ab02308444495c50952022c2c4842d22e239947ed866727261ec477582b705820eba8b8c589111231dc7ed866727261ec41858eea9fb71bfca73863489533084ac095c50952544c7328fdb2bde45c4331866727263884a9e5171911231848b8944b044608acaf9428b98c20a5414595f3a94a020a8b8d1cd07ce163c8b855ef939a01fc3ab94f89fb739948dc888925aa0e447ed81590f6231e4391948b13fa4da41d786330dca4b62732c051237222243058ee51fb605649858e650f6231e409c8723291627f49b483af0c6644b421682dd0dda2002a89cc21111231dc02592d5060a341c86a866702b218d286ac3050f6201b420a8227155209ea254c88920a21e3c9b495131ada12a42c786f90c164352ae2cc2102be3f6aae1d29b07de14543cc9236ab7f0bfca9b55ad87724e62ac5c2931f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc6a6836d07760c6441889d913ae33a4ac984011c9e331c49789451a6256246ca83330cae0acc80688cb115a248447e900f029a493a55fc619146229ec55f8b5716da2e4c5d88b25179e2cfca1f807f2a563534418878113b2275c4f08ce91c9e54a449789451a6226b40418d9520ea3e9405082b3118623dcaa18c26abdf517450387812ab654ae5ab8b25179e564c6a654d9ab461ad4350933f0f7a206440995dd0d621adca4a94d92a55577633692570cd218ac7818593107320e43bd552baa56556cacecb57164a567459f533f90262064ae28b732cb22f32893c4d12296449a715c0e3269a38ac99f82290955512e5e5944b167d574e35b86b529b33104a6c55c5903256feadf95c50e9a2dc2ae2c7532b7f2db43b28bcaa11317fc84454378e9a50daad1c8132b462f52ad6c4131815568e40c958197924d863a98b6ea05b2cac9b0902d1e6154b6af08db32a5a2c3a784c3091e1155ce3a98b74aad30c2c1128280a81f18f493151fd82c212a4b06863b0aba1ff415b82c123f94c36025827a826304c40da9590826321e4987863510ce1f24aeb95910b8e16fc0a990350262503a84cd09918fd3f3e5af8b2d168e102c5af930d1f9e3532aadc74716d5553e411953f93c223ccad1553d999a01b442882c50e4946661809198aa7753fca6c552b8b8e16fc0db861701c23c42a87c74717912dae3a98b6aa9ff1f2c43c83070ab5536603f94bd8ea62732a5acbc9295f1d1c5df54adab6652963a3807ea9431ad40ac818d0c724e647858520a9270c2c14082c70ff951f600b8295266a0ebaa3dd43d17a551a61c1924ca89728c455f8b5722be2f3aa1fcb25078a2f3aa07c45f281e118aa1ec74d179150de3a98b70a8271d343b28b6ca757005c8fc4d9390262f9a41cc2b70ff9084e16b94251b2620c441c82131d254e760ae8e1aa6fb2dbc3af8bbea6834a44411475b8eca2daa165c75b17850996184845b04ca0b2a99ecb9b1b662d7a7acc92f198e498c9a08bc485af0b5c7ac530f90d64be2986cb4726ba2d7a97fc0dd1f554bce2119492a3f33c2c4e751998b261ff26f7cbc5267a37ba8c7c75f0ec22bf2890c76516dd447626284f49b5f490c2908e1b00d236ba825c2490e853f360e584389f574ddc1f282b907693dbe0e68ae89e8300740b095dd021631842dc80ba888b10940af84449e673a348f04f2da69216fc97194932945176e2ed90969e171ad435b80189db70f3ca564ec38d6a1f4caad4ea7802a00640164e8d83d2061c0c585c29c6f005400c80209c4307cc05288a89b5357ec9164d6f81ae1712511ca231acd34a68dd82c71a5135ae0e680f915bf0c5c56f4c0f870a54aa56fc34d19d64b72566cbaf15d22cf44c78b90959358845e4402fa30600ba4dcc7d10efd22de31d8633030a580a439cb9526d634ca424c5410b291f9640a80488fb32c8c3b1cb911c722ba237bcb9d165e38e457a41338266013a379cb8b1e822e72371c2930f2a1de2254c1610952318236ec73f0ff91b5e0348f2c8d9b022c044842c8c6f0a3c1da44a9aba6388223cd3991f99111608481ed037d0b966c68b1c84eb0c5c59141b18c6a0564666872310a2128c938404990260122096c38f155904964448c76820f159427a4049902e0122077d4af075e0edc16094bc80933084410804901de049436681b1111a09d2077cc210092181c0778107223a51c42c883811db61a7c71b84450259041e61080ef111a0124083827587023f82083cc2101de22340248607020e106c20c82751e161a7c2c28445105909d620c841b111a181c7f082750d3e4b5213ac419083611146b585852a7e4d1a083cc2101de22340248275020e1a7c3518f0b05ca2234303893f129a35fa172c58b0dc249ccadf943d00d9041e0778c21111a0124303884904ea0b943d786852946553c93990f7075e057c0ac808d00da5284a099437020e3c2a172cc21009203bc4468607127e2534027952f0cc6162ca0691dc84eb3084077888d0092181c49f894d009e3ccc096869f0d4647742c586e124e611841d782d9056e52d2096c607111a24fcaa7927321ee0ebc0ac89fd00da4a9439240ef9842012430380ef111216444168275025a3ef4772869f1f5509d628886a3035e1c02096c12d1842012430380ef111220b48dc859108f221cc34f86a323ba18dc13a92d51002200c17284a888f32224746869f0d4622dc3d287b12726056423c841583120ec2096cc21009203bc4448591025a105443986a30a2344b4a25842c882b3a343518414825b3084024860701de222441691b90b2204b420a88730d3e47742888637872204cc23c86630c5a470a288c27525aa1f044004415aca21e3c45b40ef81de14445ec8c212ad218dc20a86d7239a1ee4033957323311b5e3318515288244b421682e30efd18de56f84150f364e4c98782990ee651042164511a6ea03bc2888bd88a971d44585451195be53ca20ad331273a10b49c983ab8d464a5a18ac5110a9503be9ba80ef08123084371831507562f445ef8b61165e2c4c1e782f9047627b21d5cbcf25e62f7218acc210dc601240778409062a2f945c58b9d16c22cbc57a83cf15910c56303804d071e4e14216808b0c0e013463b838f23ba1bdc8f041078b0a1304a4793aa81df4dd461080490c0e1b8c08380ef009e0e441d5808b23ba) (ReplayFast.packedGroup 6 0x1d8c5914127902608dc7da8126942f1adc35a8a17002d41d699e8b469d8746ec9284e999d8649fc00a4d6f8c0635ba093c12724ae541c62b426d8112146c6ed41b7872a09e2093c1b7024e08dc4098c17240a18cc31a8515191241d4aa494a729ae41ac2e3806d017a43cc94495910102206410f829109ae3a6498c8207283a13e413691c929ee2b349bd874728954a26093881302be53cc80c841d10324cfa879c0871882058a83ac1b71b27465411b41b7824e4f240db862b1b26315a50bc7d5142d364e92b866d2bda3e3474c87d521e5283696b8be9165506de9e4812710322834a5385c7036e145403690751b2528369e48a0d0d6e1ad411b88130b7e180c9448e6f158a48b426f91a12b9a0c64a9f52898d6220649e485c7036e53fc64481270a2a147411b8c572512036ca95806ca51316fc301808325124ee2a4ccbcf164a372459f51fb86b6534a56cce2717d22b64ad091fb2b5d4f2650686b70d6a049c4098c41256239bc78580150042440640c84738e9a01fa0e2c5bf0b8e180c05e91a11bae17648b585a508e6173c25e81c51815283609388130cd6440450681b70a2a20649e494a7183253da9e4ca1917ce58240c68ef0a6f72edc5a28b5d1732263c5784ad996422b6458e95a3162d283642b8e80824f08dc50686610d4217ec65a863326f6242c04485850aca1be437d84fd10f605fc0f2812721094dee5069499046d446e5958be129024b5c88d4a0d902608dc5068fb5894a3152506cfb5141a315ca538f112a0e495c3194acd959a2d527dac2371f6a129462b4fb5941a08dc7da95ef23293ed64098fb517a94cce2b2847f1c353ed6ac4866b1f6a4d0c999863d26f64f22ac4c237141a46529e4c823251f0d6c9e44f2b87123caa8cad56b04b13ed662b9589141a315c8ca8237094a18cc31a85c7251e1f5c29e8fb52bbb088c3945539884654e289dc28b22753d0611b85e90c06006c7a05195846e2834aee84a5232a57bea839256abbb204cae9d5b117a9465631a8c6102b24652ae2c42502be437aad8cbd32b531d645df4a0d902628345ea55a3839a0d7c8b5559399f62d7a53eca7d017528365068c572b13495c947c237094a541a8fcc603243d283611b8c57094a171c94794a7141a3c440db4a0d98ae4a3c35b8237200a180c25294a703ce535c35a8a0d083a0f74a3e83af23f20b6442b8460941b315c3588237200a180c2528a0d0b8d4cfe86392c5234201f403f8367039a2ff4679916aa51f315c11b84a5200a180c947933f164e2f5c5a08aed06320f14a9fc37320394cfe62b8237094a171c8028603206a18e499f939907722c9c1ad95b0a67f1adc35a82371e16005499f8520a51f08dc62b84a5271e171c05e90050c061ac45938b59251e54fc6a65573a39a51f2a7fc47f14f114c6298852b0d9551fe3658bb8a813131424053af903239aa3b1d3af0ec54f26594875916450b5e66382d6a773013c27c533f80d212848ca519981ae170630185c088a3114422b91e0941b02f4143d2912a9d08de50695a3267e1ef4a048287046e204c3308cb52c5a21dc60b92052a8657d480c93b90f1e5012506d5a3267e1ef4a048a0d0f1e59447d087790e4a1ff416c8098941b204c14395a3046e4cfca8e8be10f7a50245a28bc323320224aa193c90c7a19b492b866916564e5c781859313ea1fe43fe893110f20c2c5ae8a0d161d466640982872b464cfc3de94ff0cda495c3348f0328fe466480c54ffab4608dca0494feaa77107c3ea8866aa573e349eb5409850e08dcad1881329fa31047618e2b116f49fc80c4287846e568c45b8661196a305c90286330a2a57143de9543281253fc3c79405050d53063a68bcea8a32f2c5928b3f27a62ef245bc2372b4657143de94512a764f2445b878f2ca2414470b8f0d0e4a1de4a3c94c1280a02629e4c0892a8619b492b86691e063f0c2c987fd056e0b0415f8c251c0e020245bd53b2b8a5144ad187bd046e53fc33692571e0654ac7e1808b0a3622dc042877b01ba02649e4552bab8a568c11b945129fe19b47819257103254aca565543a40a18cc31a851502a63c0c9de553bab4657143de945129b21e3cb288fa10e4a1de43fe8099060a27f2a6cd55b29b154ae9eb95a2a9ff48149dc9590a9b32064a5ecb6d0ebe2ef2a28d5a3046e50fe3de94098dc653f283ac22b1d3138ae335879f28a108de11b86a10d6a204c7158e6f20ea53fc5ed5075902638ac5b988190e9e2f32715c2370d42206435b86b52a76571250cc86f1ec11d5ea0483a6846f204cad186b50d424cfc3de8819046e39bc5e68b730eae1d245878bc3060a1e3c7d087fc846f568c99f8a19046e281eaad87530eaa1e3c66b8afc846f2864ad1881916da08dc411876b0ebe0d4c58490cb177908de99f930f10322f3cad188130d621a8435a87bd2bba5364ae98b3f10621adc03f8bb116ae281c50c868d0c3227644eb89e319d2331c4a28c1d1172393c90587812a52020c05080dd0b86185c7158b0906ee2d5c59f83bf1062102c18f8f4d046e56a454a88a90745281e40c95a30d621a8499f930f0d6a1ef4aee95d309aa1474a2e8a070c721e040a18fa5aab62afe5ab8bcf211e2cfa50cd5a30d6a1a8499f87bd1032577498786b109aa1adc34695d32bde2afcab994bd0c320b343a98a19154e2d2c5b28b691632)) (q (ReplayFast.packedGroup 6 0x11160938879046e5634ac8866d24ae19a41868d571b81041e9ce8dc081df041c077863d024209d209ac8232ac604d43a38b2287272edc5958b4517c22d7457893972296410213ac127261e204c144410781de495ca83823701de19a43368121017200bc4098107011220649c48275009a049c077925710264c3c31e812127120c2c9a180b9005e206c26b801f08fe094c31d827f02862f541a98fcf1952498a083c2370c06049c6e081071ade376a0f3cb5d290240b457841358e8e38c45744121817200bc11b81270726048443c841d14b2219c3e491950cda495c18683df2b8a1184a3e845d00323a9c0f38045026a13ea1c9c127046e576c6854121817200bc093812101de19b440d8a5907261f2422295ce8727204c11b8127005e03bc52c81210cd202e49878a5d07252966093930f046e3d045384393872a495c33695cf0b0e0e4c52c92e28727013c1c984f894b3161c18594930ffa13ac7f582bd0ae218bc1da4121817200bc11b81270c0604843348a7114ba2962538c4a902c2041c31d4a59824e08dc40980b914b129760af84252385296630195cf0b0e13fc27a804d072713249c441218c6618d4630815f291e041c00b8521008a3a9c2c68a5c820f161c08340b99026049c987802f046e022c04395df01de18f433681210726007405c8e1b265a0a24279c1e90c064f721c9c12101de19b4043802f1bb63c444098237024e03bc043802f0242376c33681632666206431e95df261e4e2413a828990362f549a089d913ae331c60e955124c641d213ac603216d048609380ef24ae0c04336802f2bbe1f2c4098237261e206421195072a7246eca4587fd02420e5479684f305024e22090c6030b8a02f45ea8be910462764497950f04e903be6c9802f846e049c35a86b7005e00543e58a591ed603bc06e839324ae04841808ec310f21fea090c813046e049c01786b50d6e005452c87cb1ed603bc1c992f30c7a1ac4346930f02420a221c9c4a125fa47cca1c815700da0c0499e8f3e824300bc07780dd1026049c987823714b2128435a86b7002a1f2c34695490c7a495c97983011d8631ec3fe8353072503be52c81270d6a1adc01780150f9603bc33692570c5a16f41808a7110f2107c3fd91bb08c2117405d81211d0929c64098127005e1ad435b801501de4bcc31e86b10d1a4c3c14480ef0cda3f9c093930f005e1ad435b801525e64d0c92b830114b216f42db863d046e1f2c358868d10264f740788857100215cc27791e106a629c45958b4517c22d742058e4c94e329c44114d39809a09ea077c1270d6a1adc0178015046e296425092fd02ae01b418080ef1ed61f2ca1c84ed10ae200216bd34124be0b5c4ec4a7193b2278466389ad284a51fa52cc02f0d6208dc52c94d701ba2fe43168a7c94b3049c35a86b7005e00543e5823714b219b492b830114e221e420f87fb237611846b78e8494e3049c35a86b7005e005452c92f30c7a1ac4346930f046e204c6b7828894b3049c35a86b7005e00543e5801d01de296443c83071dc61484abe4a598d6a00bc35b801501de204c3588237005e46642e380bd050d03be00e8127261e08dc0b091f308460ec4290858d0a7a4ed436b402f8d6e1ad49a3823701de128424b802f0d6e1ad4358868d024e4c3c40987cb010655cca198a710c7a19b492b8301043e3b0c9b287fd1fce29642779193051129c635a86b7046e128424b80832ae650cc7b584a5024e4c3c40992fd2a9229c48c69439277634e41a184ed04364ed41cc40ef8d6e1ad407793aa9bdf1f0c3a140ef805e529c35b823717f2079c35888130d1a049c98780ef0c7a495c18092f3051221e420f83ef08c10e4e2b9839310462edc5f086cb1c1a498a1c9c9d913c2331c4d6926328fd0a261448b4517c22e645ae8af126a6498a144d34113b2331caa892632b262ee2077c02f294e1adc11b8bf903ce049c2e380ef10f20c1c20f846306761182077c02f0b8e08dc5fc86b1102603ba143c28726f503be05e828717a900be35b86b5268e08dc0178497094a204c093930f0d621f2c04180ef0c7a19b492b862d0b7a0a246f783931032107ca2d8f659ef23d665e18f65161d0e4e7f38393072a446c7ac893b13b24d045a28b9927922d7288dc301048a086413c4def884651ba077c1270f9600bc7b582370942129498780ef10f20c1c20f88010ff613b43db92a5287103be0178237092e020c25288130d62446c0778295903237bc5ea40efa5fa204c09387cb046e129435b86b5261e108ca3e8159052a522c077944f048a4e267bc8bd4a23700bc97e8237092e020c7b58603223650e21c9c60314b204ec8c9804d0725446e11b8603024e1f2c35b86b50d624c3c409842328fa056414a8feb080e3f9c0778301048a1ff41c984ef23c100be35b86b527561ad40938237283a487c68587271fa6541c30187810f62495c2e390350c72148400f822d060a446c43c841f005d446e92b85c7017a204c093930f0d6252849a18e272236567c5f4934113e227849c488f32b4150764098bd5103252d29eed3dd072604ea9e4cdb315e137be9a089d7183a543c7da42ed84f20234176427584ea37ba566d59d0e8e2b329dcd54f17a9049e40c8127046e204c8088be6a67f086c1cc533d85920b1c7035289809a4772928c761161943ce1cb845a9f6b) (ReplayFast.packedGroup 6 0x13b43fc88011cee1e04177839910320d0c9c383b9239208240988b4516ba2f344f98b0e82634d0479d89f113b2201441889b50e3e2cf2083cf0300da0c0479f40ef805e049c07781070253495c3158f4a81df08dc0778497094a204c09386b70d6a00bc7378015002e45bcad94107824e08dc01794fb0f7a04c41309587024e00bc3de823729f6204c0988261261e041c1ff80ef092e129435b81eb072a04a440c80832a521e0413a8e77060a0914277827e84eb0b5c7ac42619e0601b418087fa826b1fcc16c877882632174093930f020e0ffc11b80ef092e129435b86b50d6200bc3de8813026a06ac0f58131176e2d145cc82610252274c40c927b28aa3d62130c237024e125c0d5881315e22d743de8f031e7e170c05e898e82631adc11b8127005e03bc24b81ab03d64c3c08383ff026a217425286b110261ef413088190261098611b8127005e53ec0ae41aba4c2561caa08082826b53ec3f983012a5201b4041958703d604a2083c23701de129435b86b51026049c01787bd261e0984620910b24b25292077c6b70d6a204c093802f0f7a03bc083866d24ae285caf6862b1e0654847a5877b1cde018c7538099056e09ec80d4107824e03bc3588813005e041c40c9051026905767819402826b171c05e8acd26f504c61ca83ff026a27644f08cc7125e23cc56c80bd032618c43bf93e105c21e0417695948253055c7384107aad608da077c6b70d6a1a344098237024e00bc987826118824ac474c8f0b218e01f4753804517d2208c27c84fb13c215cc30189ad1b32468205cc46102521172017c127261e08dc01780b901de577c43c815d094a125c2508131253609d4319863b0cda495c1868d57020e575c9bc846082bb00bc09380ef10f2577c05c8813046e529c5fc815d0c7a495c334830d07de355c14484451b821f0c210846108ba07040d5835306fa18ec027933309f215cc5ea882313c226b4369828f97621d54582428987de1074ae28163a30211820aec02f024e03bc43c823701722fe440d94a72bbe18cc31a8ea902ba1114ae387c302c64a6c85641638b1a14f4ab0880309f20c3c027415d846e2fe409388792bbe10741ee815f1a464b2c4338461291e013c3e487ef2cc103be05c80ef0cda495c334823702c6125c2de82871026049c987863d051200bc05c80ef0cda495c334823702c6125c2de82871026049c98784a50b6e05743e193cb0f961f2431d92432bae289c8518353270e206ca0789f5127a4ffc7bc828b968a54b45ae415d817203bc92b823702c616f4093815d0b0e3b0cb1887fc82bb00bc05c80ef0cda495c334823702c6125c2de8287024e386c1458087103205740d580812146087c9df82a1068d0a2e24b8daf0b7a19a492b866d03d237048c98ec3060213bc3fe4287846e204c8e693771f5657141a18225043e05840f48399005a01048c941639026049c9878163046e02e45fc80ef0c7a0a220b1c23701722fe4077866924ae00bc4098127239a5714a9c8a591036058c3e491cd2a72058c2c3828726ee3b0c15f87fc850f02f42dc828f09fd058eab992de81df02e401782370c6618d4aa480ef050e50cc2e184f1103250cc4858089046e128425281271026058c1cc8343142a46320b1c90b011602240b1815726aa086c9dd416380da058c112830b003647c2143c813017208dcaa4802f01de206c250937128a6473410f8347068202f414540ef817208dcaa4802f0c6a204c09385c720d602f407787cb0f920a1c14ac81302be468403e9019218e4b14ad18cf317e903be05c85c7017a08dc835954910260a1c05c94a7005e18cc788802f0172171c05e823720d6529caa486331026049c07785870a1a159427c806d239a0a3e02793cd05170d4c9dc40ef8c6a057c40980ef0846496414540ef8c6a057c11b906b29ae5524319812710262064145913b01de4734027858d2ac213e2145d5b3294a4062077c28b22760c14a2a94df239902e60178813046e049c98780b9094a128407795df10f204c49a182750c6618ec31e866d24ae0c346ab93b327024b2c538427590f24f2c48585871aae1fe418687b68263049c43c95df083a219c9f687c929090486026919281df03bc090863d04ea048405c85b70cda03bca198237092e12940178813024e20649c4804d026202242c384f32c3e13f2098ce1b1b5e13cc0d591928243048409841e783ce2eda098c813046e02e440d80ef094a0a52090c237017203bca19921481df08dc05c8497005e049c07793cb0f961f2431d84a9275103be11b80b909421294409802f01de19b492b85bd14ba0484279881b051e102440c813117a90a3e4098395046e128452e9257092e1294093930f2946437c3178819051e573c2c3857109ca524c9c4428f872a020c88d93888243049c987881b26160434a8991fc81df00bc11b80b9094a204c093930f0c6618d448585651032161c40d80ef206a04842048131176e2cac5f08b9916ba2bc496b8d6a82634d044eb8c1d2a1e1f62090d45326e20a3c0938237075e0b241608f3f0b8503be30184fd009a4e2205cc02f1026049c98780b9024203bc43c84450f861f24098863d0cda495c334830d1b821084a83934314e32f549e88a7110464e941ad918694e327644f08cc7135a20ec41f95270f020ee44018ef908c104c609381310c69))) (q (q (ReplayFast.packedGroup 6 0x4f8a1b7cb3b14b62a7c59f8b4728362fd44ec89e104c2326c4d684bd096e454ca9986cb115e14c494a432596f22d345c48b35077e20c49f3836117ea0c7c0bb89d913ae278c6638945183a34c445c8a9507460e947a681f71ffe22a2176d44b17de1d345638a8314722ed45cb8b5b16864fac5ee8d7106c20c7c4188ad08513041ca8e810710321f545f38f0d0f2e215c5364275a8be208a083c02f046e2f540178107083e1a340d28d690f9621e41838ee30ff620042b981e906a6208c4f089ad17664dac36541e988ba118c939929b0592062420241ab8b322f3c5dc84bd0d961b446eb80fd0caa2412083c81303561ac4017881903d2041c0308275169e0a24157cd4727e10a260178b79166e2d3c5c98561163a2fa471383bb1046102c88889d913ae1d54571892f183a2c2c0268d95233e0c1486b427590321ac4017810700c207a40d5868d04ea0a245c182ed10460d4c15787470eaa0d8418acb5515f60c141148281009a4d02176c32913b2331c9f18bb316b22d045eb8d7106490b5e0cc811112090a26017827510321ac40838061170657244ec8cc717662d04593913517ad09d640c86b1005e041c03081ab059a1a342b08b830b322fa441189d71a6228d45618b5917922d045938fc1081603ec1b7410797aa1ac45ca81ab03d2206408394b50d6e1ad47e98e172ae6318a083d5c9005e1a340d587e3170616640f484d9059a27644eb89e1193634c44d690591f8240cc7b18bb3020e194c8a986cb0d9e14c42a8857f0332306a083c1ab020e2f5a0f4c819005e1ac40f4806104ea2e4c3a98b6484eb00bc34686b1103206ac13a856103d201845c185990512208c9b082af86c22d5a14acbb10ea62da2144c9d913ae331c69894bf1b0e4f8a0f4cbd504ea108c01781ab0d62206435b86b50d1a0a1ca31882306a6472c0f48d15075e0edc04191cd0c5a3e843d1849d062907a621182e105b24d0464b81e8850f556ca5e427597aa5724017868d0d622064a3141078846041c933426193b2275c6638d3120b24fc2122cfa9160d07a6028860f23c207a40bf8414835700bc0d5823790320122109c31f1ba5079e0178b82838b169440783612b5a4c5a0d5cbd5034b2f4c0aec819287904a62cc892f132a25744ad80792a66069432890d8824f0bbc7444107987218b463840ef97622df45b49461171d00be11b8127005e1a8443b94e2805f049c01787bd02ba19b492b8f0301de21e412240ef82ba495c093802f0f7a19b47818fc32a42041c98780ef025206ac04084030ef2026470341ab825203bc11b8127005e1ef4409815d24ae19b478181c51f8618f4083930f00fa40645628ea7245a245c4fa8ce910460d4c1bb956929f104a60778237024e00bc3de815d24ae19b478181c51f86548408394fb261e49fc74c82871d4e01142de85b909f503be0ae9257024e00bc3de866d1e063f0ca90863d020e03bc409823729f64c3c09481ab01024ef440c81e716ba2d1403d840b0725079e685877904a62fa404c82b7104627644f18cc7117201ec1ca827904264e1a03dc10100f506ae0178813046e049c077810702ba04a498787bd24ae19b478181c51f8618f40d59018838b161c28d8838835701f426f8ab913c9057608380ef102608dc093802f29f61ef460b86352a86496480c807f02ba552475481ab10f24a6c65e875529f106ae01780ef024e1ef4aa18107182e08dc0ae954923423ca400b920510264064022881b258a4c3c562803f006a008c863807d06f209d40e6882313b2278c66388b9035648b44f2920b0cb2141432b82af118a103481741ab846e0574aa4802f01de049c0838c17240a206c31a94fb29fa056414a80bd050d05760178c171026041c07781270f7a550c9878ac5002e18d40a192591e52481426f815d10f2219c204841d138e48b48eb878125d105760178c17020e03bc09387bd2a86137c9878ac51026406431a814300fa35344ec894502ba48b46d48d2082bb00bc0778129a87e049a083c237024e00bca7d81070cda0572083c0ef024e00bc3de95df1882021c11b94fb1026481431a932d02525524ac885c3020e055c0c1808306864cfc1a34129805e310404380ef0c6a4cb411b81ab20ca04a20d5c0ef0c6a050c0179205024e577c6208087046e4c3c4098b4517c22d74418840b0356079a094c2370252049c98780ef0c6a00bc90287bd1032577c62084a5010e4cb40a194fb0356170c9a0810713ae055c60e80831f6a54a43c08747157d04a60178c41010e5644077c813024e00bc3de868d0d621ad435b80ef10f204a47378f0b002a431c00b92c5004600fc0e2866d24ae3c0c122c30d0ff50716093823702521ef492c807f29f6071426f954923420d9c41189d7183a34c46eb85d9101e168c2d284bd0b9e317c6058409082e53cc91641c5846e496403f835b1046275c4f08c1d1a6223cc122835b24b201fc0e282368253049c43c823729f61ef4183841f04c2200433691830b8e13b42e140ef8d6e1ad4358868d102608dc093802f0f7a03bc0948e6f1e1649646a190c7002e01f47538a7904ea468407186031d1a04e213ac0171d4e496403f8379039a208c4f089ad0da215cc27c8245894a04c63a395b2825300bc0938129005e31040778813046e049ca7d87bd261e552442b826101ca529c2e18483094a) (ReplayFast.packedGroup 6 0x268c618868a8e631ef489446b5820e079c318ce8129da158642c929283cf2f545ca88190ac21cc49a186b5026251ec0f3859917ae273c5d98b4100622c9c4858b0b06ca208c31889d893e74fa455849cfa68639ac5e489c713b250ec4ca49c790f2208c1a98f79061e1d1caad8d5706ce56cc57484212cd1242e187837d1932472c1294561820e1cc435a8819083a05745e9887910ce1f2448594b50ac21c8a485c02f121618ec319815918d920161ad88048eb7231c46188a50eb603ec85c46b58d6a2f524c7cc0d17611ad60178731131e2f5c9b58b5916821ad46a249b584521caa4c7cb950e62057440c81e716b252d42cc8bd306c2208c4ec89d713c2326c69889ad0fb22f5c5d9865322a6227c24180bd25c22f243aa8b0b12ba2c9c114872b0f464dda4aec6531bc5256e6638c9b0b323da47f28489115a231c4708aa1069a317c07d80cc919b2d648af8b40919328a455b8bb91676457c5a948af85720a7a398c73117a920e6114838306811cc640c815d17a62f2463794ae897b12f43984805862e445a3ecc03d00724544535475b919e309c07d85588e631a5482c471f8eca1d9c57e46d1884a4cd471b46c7862a2f6c316d25117810c5652a90a1161d0b2e0d88bdb046f2f043af8b7083630c541658b72826300bc11b8131036239b2130c31f095106c608381b104c200bc31695df0262206c15746c58e8e2cf2358ccc7128a12a2316c1311032206c2dbcb970e9a2e4a254c3bf1f950dbe3af8bc484c306c4083836f04c220642548be689e32cec2058b5284c3206c13043158eb21d6a130c131172906c60988c4110362e52098c02f0b962064098806118822f52098c819005e06c4083861909e209842db862d0f96577c1c98131082a194c358831513b2326c7c086b48d6f1e3c61443158e22208c3a9875517d22fd44118353062a2d2a35accc7122e2d62358d5df16622fd44ec8c9b22a6120c8288b40882b2cec5a9831f17ea102c4ec95b9176504c62cc85cb059a2b3c5208a8b17722d1c5af831f06c2102c41189d913ae278c64d8945183a34c445c8db31cfa0d341de910f047e03ec28484150d2a233c464813111fa230c17fc6c505fd18b630c802f020e06c440c84f10b6e098431693670e9a2ed45a1883100623e1c59489d910461d541a9924d161918c67c38bb28c5b2ec459f8bcb179e20c40188f87164a2764411876706a6493458445b78b962df45c48b3510622fbcaef8b4d27ce0efc1b086c70649098640c810709e2172c01781b10c323154aef85b704c20e4c2e78747167a2ebc5aa8831077e0d8420586c68bb320c418f87148b9f1d1c5e2439387262d5a2dbd5a717921d1c411850d86c22d52176c2ed170113ce1b086c689e3206401781b10116041c620842309e213cc28685610e46242c2a28ecc8ac31ec43d1815921ed143604586350c660564282c90b1e2113ce62094b489e331040d244ef8e9a2f4a1eccc79044e01b21dec69707b106c6083836f020e06c462a84a9077a2f4a254c08701161f543cb8f0d27ae4b24a028daa877b00bc2e58819036250f403041b198822f5440c810718aa0ef4a1b874d0eaa06c458643bd97961d943b38b6d03622c221b7c7cb10d60dbc16e87fb26de37c21d0cc8925d506c683081b0838b12ec25e81c518d617521b7c7cb10d6219a17fc3bd086e0a941d041319192238441189d9125e326c02e8651113e3fb406681f11b2904a65a187591679041e01782370d6e1ad408380171e16005486386b1258a00bc3468e6f103204a4562951700fe00bc58a8017002a018c098807d0e9a008443c87472b660bfc411875506b653e426f830f19310bfe4f089ad0d9615cc4e782898f7a2332098c07f002e0054022802d17ea27644eb89e1193634c44d6915328c21b2c241915d139904a608386b50d6e206403f8e6f218e00bc35a86b7162a1ac496280171e16005401f8023006a1a343a680210ac2137c1ad882313ae34c47e09059097a12ec094807d271e04c2094c02f162a158426f835b1046275c60e8317262e03f407d859913b2326cb3689e3117227844d68d31106e186491784112b2e04a2083c02f046e041a0d5d5b912a1041e0838c410d6200bc40c8061051206ac5c9874d172e364416bc747172106ae1b7810718821ac4017881900c20a24734841f08621f54166868d0b3212a416b8879060e3b8c3fd880103d215cc1a9882313ae278469889ad20b23f0481986cb0ca606aa16bc59908620b3458d865309da20c416b882317ce0d4c1ad836717e2472c7c38f0d2b86262c4d490591f8240cc36586cf01fa15440e0890508b605ac17f806c85af194c2cc89d913ae27846748c9b1a6226b47278dc520b23f0481986cb0d9e154416b44ed968613963a68b3e8953041c62086b1005e2064030828917621d343a38bb51b222eba222c59913b2275c4ca8d310e1a41646888fc086df041c62086b1005e20640308b8117da00bc0838c41051220645c086b100c23644176c74716fd0a2601786b110320a24346810718820184176861904c30c9413082af855e2d3a130c59906de2d4c5988b5f16ae0c7c0188831162e11144ec82610e622652222c74710461d54503835306290dbe3f182cd06de0e4c20a803d097a12ec5fa89d913ae278464d8c1d135a33647b1922e882b09845fa43939a8e)) (q (ReplayFast.packedGroup 6 0x21b45ed8b5d17c207dc5a28831077e206440d8e6d179a4fd400685991656102c18f86b112760a2c9268bc30e0a1e0c6cd426186be2bc20fbc1a502ba310445b41a582ba0184350863102ba09840fb80610d42206440d802f119a0694a9d839308e61ef4279958d083a01fc39c89c72bd2275a239c0610d4223341c9953b1032206c0178b85172e2f2c26e927f0842076c5a18831063e58b4af8844f08e65874594872506b657e45e0439397ba579c27941a582ba09840fb86b500c21a8440c81a51036233401783930f7a219c39c87db2be24e4c213863505ba4cc40a188010f0216447d247db8f2a28ac3fd4393970a2b1c5418a3916b62e5c5e58b4327d620c418f836107262ff235ac0610d4205741308819005e23340d281f717ba2f3c39c85ce834b233403086a1034a1ef4371951a88e70b0c164846083ef057413088cd00c21a8440c86b50c321f6c0fb962d2a7622a4485886108e6113c3a687e3164a0d6c4118a2713b1113e03086a12be2076ca9d8819005e4a6c230845f06120afc15b82c3089e0dfc98c8c25016a59cc0df4a27925e331ca4c8b2521325142485c0610d42186440c86b5119a07dca9d958d08e522a640c86b509c91f6e40c88cd29811ad63f188cd034909860ae80610d420984318c08b0fa609b428d87d300c21a8463a951b0c765484ab644dd80324d2a130c06110da21ec43b815d034a206426e8b4317ba20c4130439393b2275c0bb8cc7128a30746988917152a196c1c944dd80c221dc43d886d034a18640fbd4c103ee1d345ab41f783ee0c7c27241f786c2208c4f188b913ae30744ec894509ca20c41df840b224e39f46d8817707460e940fb80ab1151134e3b28b4a834b310440c92b124fe006400a868a82bb2f5440d80610d4218c40ae88191792069426984ee834b00bc318815d1032069448580610d421372269c7c909a6219a26ec8372b561ad20aec81b121620dc0d293430c6205740308b95268e2d04513842103b6563440c87db09ba0d4c1b28463061e2c2a26ec83726862d04513881917921374517c755161513769a38061103256343ed81db08422d0418f802f17061a841878d27064a53145938aed130a03e431e84dd2bb216445b74a27863e2d642058bf50d62276250bc667272628561138c78939f1d4c5a546b180c21a8435841a58c6205740d29347103251ec03086a10b121f243fc880105864e4c37f86330c6a05fcaea49a395f60dec56e48c98f0a291a0d2c0610d4210940af90f70cc618d20aecbd51216069454080610d4223240ae8bd30f96577c43396051d0e0b743fd895b8f0227c20d2cbd511920184350842310ce1f2c0d2490b97ae57f403048cd80c21a84b23426196b635145a193eb198e251403086a1168609845ad48c98c622f5235ac5b717062f5ca258bfd13b2326c66c8ac3119a2f4a318c06110ee06921c9c599222e1c2c386875b00ee38f2192c1d72b310186409806085ff24c4704424da72250aa030c81b00c108de3d287fc83cf3b445c241b1890616d2083c1b1046d01860178631020e20640304131993624bc87885ae820f09340f38107026218c43e9826d8a3657ac3bf826d00360a72157c0bd1d8d09360f38131020e093440c82af258a2e4c21084f324f90abe01781070262079c31886b5049a0c9440c82af05fe0e4c4648421245a005c8638ea700621d5485994f906fa28ba464c02f03ce18c435a8325049a0e4c083813110320abc17f84f3187e232427980310e9a1d545f89437161a335c114837d1f1a1c9c8e593f909320082464c4f3103213b220ac4d1299e47121c9c1070262206401782af2bce13cc9b382ff97622f3c59f883100622c947c389d910460d4c1b290cb16110abe58a842109e62fba126c1e7064a00bc35a86310c320abc12688190726232420a890b10620bfc0188755162e2bec66b8f870f1e27645fe42ff8c320bfa464cbb916be0bfc5a34415919210543de8bb492170e4c59d8b3117ea276464d9153090641445244325805e1ad431881310c322064192890b084252b2485c619005e079c31886b510320c940838be709e721e4a004325855e0e4c6069323049a1b1417fc3610b32208c4ec89d713c6326c4a28c1d1a6222e466c87d9097a0ef418f840b1cfa0254887834d048208fc60380fb11f20bfc7f4424d96fa2e241928b35169a4f9c41883bf09e50816102824c8d6b1ad43188b3703ce242c9c78b4f06c2208c4ec892f2c2a3f7c58e891f84124afa485c6b503ce54749344731923e208a35ac1e7020e5474318802f0d6a1f34398938f0f2e58547ef92550e462fa424184a31046276464d900317dd1cc60f3951d0d6a1f345f346d196b61d645aa46b58c62079ca8e88190262394c5f3468ba25201fa318c1e70262041c017868b0c621b4445b468b83ce04c4083802f0d6a1a2c91286d18fa6146c60a863b1b960564a13468b83ce041c34588610da2146c9cd877e8da31a2c212802f0d6a04c40f38819158a005400c8017218e01fca8b87310e9a1b42398c425158a00bc877841d24062fd44ec8c9b22a6120c1b0840913c622e488789d7183a166444f8015002e006401f803500461f8c4ae895b20a2442a345c1e70d161f4c78d8c17237630c4a78468b8d6a041ca5181e7237e00bc09888190032005c03f8731237e2b146898293252e) (ReplayFast.packedGroup 6 0x131424c84f927ee0c9423281b9031a04da080c38901a6271a05cc06900d6163411884a30f621b7427c4041871201340808451027a297497885e300da01041878cb1156202e403181d7026e035409684c52c4902e62c68a590f8a151c3fe40418172035402040b988a2178c036813d0712013497880b90c1a10ac5f983a1098a0b6a215c4a3092a0b6a1d0c13d0712013497880b90c1a2fcc16d80b9009a04f4301860917e60e84a0442dba2ee274a09ec0b90c1a0e24026813d09ce10ac5f3830f05b621e473b81b288af0b5c5c942db9e6e2f8a13bc74717a104f622882db027a022c05c860d07120134215827688a304041c480df03ba3b1a16dc389009a10ac04380b90c1a09de39e81b3871201344f9827e827b02e43068389009a04f406a80150856115c181827f15522f9c2c687fd0a8e13e209ec04d071209dc05c860d0d7604b61c4804d2ad201b41c4804d061e163455684f9092a010a05cc1010712013409e8d5503663cac06a81d7025a114413b845901720b6c05c845102023cac0eb804d071204f4071946914ba006455e42dba3ba13ec84b853f2ad201b205cc1011e5601341c4813d01aa35540d980e3017204b422881d704ee116402284c508fe160400c8303096202f48ee82db04fe10ac1128aa905c201b42a1858d0ef62f9c4098f4f10e641da2c0c633195e477222cc5e5098651da228c12d02024abc22881b3009a132427e85810e81114604581011e56075c1c4804d0bc23cd422884592506515a2f0c101009a0e2409e80d50bc21aee2158be68bc30e24026830f0b0e09fc55884fd04021304021412d809a3d1c0808f2b03ae01341c4813d01aa3554082827729c201341c481011e56075c6aa8105036604b42f04277843609dc00b45e1809a0e24080813d01c620742158abc825b041400f881d05b64bd4aae41058d76003435f40b9809a0e24080813d01aa038c0d9810521f20fcc79581d70bc2130400c830301722ab41738d4e817304040268389027a035407181b3020a43e479581d70982006418184c5017201946c2812d17cd02e60808f2b009a0e2409e80d501c606cc08290f903ae130400c8303098613141f980b910de220440f45e1809a0e24080813d01aa038c0d9810521f217843a0c06d0bc708941848ab08bc3125427d42138a921a0a0d9c38901be077465d411f823a1d042d8411d8b3616645c6410584360fcc86041018202047c1c4804d023a022408281d70856428c0d9801f158106ce08f8389023a075c65d80df017a428c0828101009a10ac04491dd036606e405a85e105b613ec112833f096211fc0368d230b1615042a19419076244ac4288e6b26862f9c4098f4f20ee358c2cc8d330426506a08ec0410202047c1c4804d01c6035406f811d0bc602d42f084fb098604322f1c01f0436472c6a08017021a131c55e45e1816a125494d806d0612178a080c11f0712013452e81011a8613242f080d5103a0432080c389009a4bc408f81010372075c0408cbb098a037c27e84fb0a7e4a6caf2806c94bb0924181827e94b313242c084f894ab35942518bf294932f145ee875917c1291e5d38bb522aa2e5a515c9f513064bda513c8791979047e08f80408e83343c31f8baa8e7b0c3c5f345e3a8ae022c043830304fe019422d45e18712013465d84fd09f6077429f8457a5364bb40364041809a0e24020827f14562064513404187120d1410d834307ba4e0c6a8924d009a098c22b8f9b197618242f0881904921cf43a092f50082271c217806308c6160444884f90a8e3cfa2f0c389068a086c2f0808704a5115e1c4834504c6086c1a19383009a078c0eb844108ae3cd42f1813d0bee291c129808b05d2207c00686bb10cd291e1c49383068a098c1a1845707e2493479a83ef07ba027439e8c331dc6574a2f1c04d0246178c124874100c6160427e45e384a6022c1748ee3212e178c26b801d021917861c4804d1f3604dc65d85e10c12207c129800d01161aecaef8be694570e241a1924d061e115479a8be680830e2402680412c4a3b1c229827e944f0e2402692f1144e274426292f52705289e40a8389249a2f1c02689c71aa20d0c9c18be507720f745308a2704924b542c084c909fa13e430486030bee120c5dd8b8b262a194c67c4a2797c632c491d49c78202075c763494993b2275c4f08c9b1a6226b46e691610d96120cb1e49158ac615bc3804911894a28ea485cf57116e22a2466c3811e7922de300921e88e72eb42d0847291532054a2448618d862e747a78dfa8e73166c5d646b587e6220442646b190fe213442586a18cf20bd2318c38501890bf65ef8bd105fa12e63a68be285fb1b0c2e58bd105fa19ac82b964289530d0c8e780e5058e01b2239c6c30b962eb47a786431bc9113e31f8de48727090c4888915114201e42d186950972174a145cb2f0dee2bd449e89531e6107de1b583cf0c9226120d2cfd5077a2e720cdc19b208905763a68bd080c300345ec402f971658cc5e3400d90260184350815d0c620a2c0d280610d4205741c98819103600bc46681f7001a2cacb1696112a76113c80c428b834a018435083931032206c01788cd03ee00345958b45063e2f844188b87173216645e68b5d08161ac449d95e105162c3c9268bc30e0a2044484894913ea12a21c9c02f034a2e1c030887710f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344480c92d5001a2ad400b8019002a067441789dd268e2064031868a833b344480c804500fa06748928ac4833b4b546a092d51a22406400c8017002a4d1c894806390d61ef40068791193100b600b8019002a4b540068ab50b36344480c8021008a01f401f802306c2227c41189d913ae326c60e85af005a26bc4198dbd063e3d340d380a3132a2064237807f18161a644db402d9a224064022807d06c2208c4f188b913ae30744ec892f25aa003455a859b113e02f400b8019002a26cc4ee80210736121c21c843702e60674016806305620bdc70484dd09be0fa46bc934d218e07348d04063a5aa003455a859b1a22406464d85af1326011403e83610042006400b8015007e008c01a8063047a230c46388f7119e42f476b846b1541018e96a800d156a166c00c8017002a00fc01186990aae1a4496290bd218e23f42f788ad09162732016cd112032011403e83611046278c45c8021086e0bbc21c92d5001a2ad42cd889f0382275c60e89d9125e02f400b8019002a00b46a1806310120d3408891a1026e0e0c26f90c90661121e1cd8d112032011403e83611046278c45c89d7183a276464d92d5001a2ad42cd889f017a005c00c801513662774010803f004600d40bc848715aa20241a5834d034e028c40c807f048208fc7f686990d224b1486387530bde273256ad2d5001a2ad42cd8d112032011403e8361113e05e441189d9193616bc4eb8c1d1366008400c8017002a00fc011803515aa122c11e89cd0d321a44637d2c50bde431a243c3b925aa0084022807d05460f2c15684df08764d348d081cd218e21b4747884e847b166c64d85af1326121c2938629217a02940d188fb11f222946038aa1047a0d2a56ac361113e05e441189d9193616bc4eb8c1d007e008c01a83db11860c5c8cf859d132a07ec2378c2693674b540068ab50b36344480c804500fa006400b8015007e008c41789b313b2326c6638993227a16bc72c8917107620fc15a8533118623dc4b890bd08d62b52010d2d5004226de40d92c480434b5400b8019002a26dc4ee85cb081231bc4d79347004221ac3de886723720412637c0452bf526de0228da9008a01f420484110826011403e8d1120324b541b089b313ae34c44ec8993198e003455a882f0b42005c00c8015007e008c01a881900fe321446789b707720f441e983b11186050c32686290a5220ea4dbc015002e00646889019008a01f496a800d156a26cc4ec8cc7125e03d426f882f007e008c41f89f10c9e19343c088c30f16335cad940f5905e00fc0118d81062e0f3c608864f0c9a0cc415988c2817f34446379018808b4b5405f90c71a22406400b8019002a01140168063001a2ad407a84dd061e37bc13f827b00fe0d4c1be838904121d4c3a384df23422734ad98317126a279c25284fb136617a44eb8e35258924d631f859b194117be6889019002e006400a8045005a17bc40e807f136e44a205fc019002e005496a80bf0043008407acd112202406205fc30f25aa018c43d8d112032005c00c8015008a00b413f827b06fa02fc4e687531bde01fa05fc59109f2200c390917081670c642d0814901ea02fc18e80b31269350640c807e9a4f1a3c2d08de49a4719ac71592969a23204c96a4d0f8c7e1a3c6294cf98cea287a679d2010cea0b248ba49b3904626cc5fa807c93670d4c00c8017002a00b40318365136632c413e8021231242ea662c7a112a932be2fd86752009327e6ec8622993335d43bb4c9780ce0a4c8b24c89910a3c9a63dc79b234d31c63a1881e98df1d649a38017003200548b784dc98db18140268f35071e3ccc044808723ba1fdc5568c6ba7d20a02631d22917b2495c3dd86e28a7f14fc2a286fe988333a49a04c31877244fa614d2491e89309602784fe983703948d84c178a8a0d1c9c885bd0d0530565ce8a5995ea29645b04bfd902e2054303859111123ef47f0808b07024704968856d09f92fe605e80e30b622e2a49fc88d0c0e24fa5f6d1bb03221ca42a2847d28ea01b25b2d45d193d2ace5598b31801a2b4a58accc7193620bc2cd913f107616bc15a81790a66230c456805f11c225944df8b1516620334195849513292cc600480a71bed2c5664d859b0b5e14cc246878c95b320bc00480a5253a42ac56ac5570a0d2b362fe908495832d4c5738db316752afe79c8be4957b2e3c5cd864317192ae67ea800d13a52a561da83af036a44b2540c409075e43aa4e9c9d3023a2de2538ca43171929661938b4893e719245c149d3823a3a924e3cb5f0c922d32228c451173521ce7be8f4c8fdb053c662473d862e1cf23bdd0df15aa0ec23a0cb61165e37545f2473d87763f146cb46dda79a01b235fcb8b0b361f945d646bb8e923f5a2f2c81517a2205c5ce812518f22eec33691631759178e4988a9d17150dae1e5836b1b4638222f0d1ad170d16066878bab177218fc5c444e7909a212c1f58e8e892b43ec3c64459a3764a2a228cb37211e2d3a215c09d29050e860dd810485b72e2c7ea85b284cb2f8c09ed351104504b6262849909f104060368ccd1d3502e6026838914ba01041878cb11562018c0eb80b900ce0b1c15c82c5044e0994232938503721084301813701da4904080873f09ce524a080c4f90fda1de45ec40b9809a0104187838919622ac412380b903ae01b411881012c4a) (q (ReplayFast.packedGroup 6 0x2b563af8bc6958b1eec8b689c10efd2a863fd88010b221e3c4f3cbc713cb1d7c5bb49dd81ca171a14ec087053a2736939841b08c12706903920c936f078c3048f2a936718140258c6b04fd26be55c8b9d1a7e1bca48dcb8b0c922eb2486cb870c922ea247dc7c70f8a008a46cc6ff0dfa164430a48bd967e2d5c6d98aea836f34e40db482b856e0c4a413cb9d22aa2eea412c0e500d91ece2fd90048d171a6498146478c9a21022f7c0e30bfe420a2cad2572a91155e5b0800d16a1137e4ab89ee8957495cabe403b807200ec721448b8712337a227c91b1142052480f429f89ce333433d83ed109d09361c0888d105908f63cb819f90961c8c2a28a6c833b0c2c40140f5909e19ec78040e981ea1cb407480e5033a01ac76a8595033e4f346bf419f8e5a03a4072819d00d616547db40f58e5a03a4072819d01ba03d40cf9283043e0d0411e8827109908f6396879f1a310676748806d10a2059e2a385be81eb3b5424b84c10b7e3a4407a93cd009e13ea07ac497238213ea074ced500fa0d0c1a390670b8617148e08e910cfe125c10f819f0bb602240b3963480fb0fa411e887f110221a443e807d00360074227872d091603a407a80dd102e0d0c8bd91c1105601ac2e292ff0956056c2ed808b085903d611e80f5053e21a443f819d102e09345ce448b889e1cb414f807d003a006c11e887d10d2220443f819d07d258ac245804f102e137c9cc83b109ba3bc43cb8825085a1c8c04485db1ad9137e11e83e900fa02dc46c44dd87d20ed4a46806709b9113e40b844e89bb01ac15e86831a2d113e2278f6c891701f411e83e901ba381c1a1822b10563a442e1444f847a21fc434829f1e9e01f40ce83e901ea2eec5d68af50b42122c2278b8a891703741a1882b0b8618f46f2429f80fa007400d823d10d222043f2848b18c247cca6b8ff31ed503a603e801b07d2337405b946522f501f611e887d10d221fc0ce807d01d203d43f28815102e2f4482e824d9e9e274c5dd8b8b175a113c57a40e9849a03a468b87ad0f2e0fa403e823d033a59cca46882722cd09361f488d9047901f60748d17047a0fa403e8ccd0f5603942549143105602fe39085c880fb09340748d17047a21f41f484dd053e02fc03e806d0f66039414d917a80fb06742a38543269201f461240bf847a345c43e80bf0f66151c9a4807d1abd02fe05f8c18853f08f443e888100a606741f4882b0c020d04254804b0406252c3ce829f05c209fa26ec23d01d2345c434888110fe0fa48ea83b5036a209c1a184a9234614f42a38633237a1af421644878b7e170c2a387d6849b03a468b823d07d201ac41384a881d308f40ce83e9108a122c8bf80e91d220ae49d040e9849a080c15c80e9031e2362074c0e900da379c8bd423d87d2213c243823d091719ac3f2448787d221344278549007e006c1588f0100da3bec05b92528563019c8be423d87d221344278549007e45fc15e8e9100da09340c7820322f506761f483871cc20d041a187e501be035403f82b900da06744268549109d067e04280830102344203fc3e900fd067643483e910fa0674b15881526e90676434887f07d20e1c1a180d501be39843f2834117b2306468b917f0d061514391894a81eb21a44408b60817f03942e1407fa4ea475203ec3e9070a4a0c9e6834309520374072879d1df6059404381b5053e475201fc3e9109a213c6438ccd0f5a06149c88223291900d63c18ebe805b0fe44264023a5aa00546a040218a6216ba00ac01529f234443aa901880331e5c8264015a5aa206403f819d1a2240644118015136e4b5200ac9d7183a067c68890190042011403e919f047e0904aac8d3113b224bc66392d50032005c00a819d017e56cc01689e7001a2ad401f8023006a400464280fb0a12233c8b080f5218e27749a3886d1f1d067e00b8019002a00b44f380bf2b664b54688901909be08a440c807f0ea633c44e6419d808a01f46888361203105be1078fad1329018e07d8392805b4b5400b8019002a003455a802d0c92277431f90c710da18f403184df23664d1a031cd112032011403e83611046278c45c89d7183a27644978c9b25aa003455a802d0c7e431c32586470b36008412a8019002e005401f8023006a0c5c8cf95592272231c4868063066a16cc0f882171532123407d89cd0bde4b12031d2d5001a2ad4016864b0032005c00a8023007e191c010804500fa344480c83611046276449789e311720c5c89c88c51202275c60e95590c92277431f90c710da18f4064957f19c100b600c8015002e018c4d7831f25aa003455a8833008a01f4688901906c200b42cd8021007e008c01a882313b2275c64d8cc71326265460e85af13ca189c311881908de3d34280852700fe07ec3828f832b664d1c1518797246d018e022807d1a2240641b0802d25aa003455a859b04aa006400b8015004600d41cd806310120c5c1918321113e208c05e89d913c2326c663899311e616bc0ce86270c4627040b7846b091a2a844538c2711f6238445e814b019a00dc0e1819f0231018e00c806309be011403e8d1120320d8401692d5001a2ad42cd8017002a227c41180bd13b2275c64d8cc71a6216bc0ce89c1091a27340d389dd07d24d348d08dd719f631ba0d3c59b105e1c520cec4df25aa003455a822922860d1c7168ac480c7) (ReplayFast.packedGroup 6 0x8c0a88bf513b2278c49788b904d20ec41dc83e7031a064421e8b2f0e8207344ae8af51716180c03d85c91b064642134c409037206bc21b843b079e07345978af50706037c76340638f7602343fd830b0ff2475c017872d17c61ddc29b8f8b00da2074031408d811a1e443dd8777110a2d840178be304d22ddc7c587fd25560bbc185826b00d2138c5978d4d13c622e4233927110a206148e1842d01120eaa271c06905ea53dc9c8818f04de0d0a1d5c06916c21e446a689d913c6326c45c846724e23c1c1d594ed178e4644828446796c22d248759534875701a49388f0710a253b431e867f175a39cc5c5426b811a1e443dd802f0eee09a47c587fd06162ddc5f1806d1e1a2b52134c02f103a2e745f1808d110a2d841b087910f761de45dd872d00c609a457a804d04d60c2c64b82b9169243ac69c831f197d09ae5ce87910eee2f8c03693130a7214dc5d68f4f09f216846fc426997c60d843c8877904d2214415d9313175a426c7004269839a1e443bb863d0a7601b41858c970ffa2d242b98db3223e1b4a031cb9d16c20d845dd806700c62bd407c826910a23a4461c8b8b1e9e4272134c06916c20ee41fd927121d60a2a031c06700d22e745b08361177609545698a8f148a01340ea8b2f1a9a27644eb89e3125e307469888b9200209a442883b924e22d244398dbd05a207e40314269973a2eec31e8e9118722e2c5d68f4f1291075603482f52b1d02360178bbb17c622540ea87810f1e3c0c3ca881d04d202344ec882304c70d9c9a8804115e902365ce830f034e2f9464d8cc71d7e2eb41318b8b2cee371441d8843017a29841dc938302b20ed4597808d15621bca131cb9d061e069c92b958715ea0d9c07c882313ae3074131849704d64e0c2e18b2f09c6390c11a916c84d702f407280db031a2cbc37b89d11b3a102475b8b4884c7171ca5380bd165e1bdc6ce840904c509a65e389e517c5075601781d5046a0c3c3dd87fd034e2f8c40e8777173a15742a780b915ea0d9c07c882313ae30746988351069e209c204831f175a098ea978b4883ab0c3c3dd87fd034e45b42af85930ef213a42708cb104f641441be808c834f1eec3c987fd008714dc3bb402f8f762f8c2338043005e1e4c2c787fc826f054c31c402f97c6119c4478b6106c2220c5f287bb103a04dc37586df0de21fc42c485910ef21ddc41189d9193600bcaa19205278218d49e18023051a01b2017cbad232241442df8b8b005e192497b413797c6119c4418043111e2d841b08be50f761ff43c08f030f2a208c4ec8cc71932482c5a4813702a207541d5882313b2331c5f28bad245227c4608883b07722cbc324819301ca2e2a09bc46711062f945f180430f761ff43c0888f16c20d8440e879510462764663920b169232644978137004609248b682991372483423f8f23099e2cbc0db8317079e3aca09bcb61011610b43ca8f030f1e1e0440e8b9d06c22f943dd882313b2275c6638d311932482ca068b49175a48a468985a113e2304441d877307722cbc324958f07622e2c6738181247e1a3426585708087223c5b0836111062f943fb87f306160c1402186ef0dea04dc03681d503be06240bf842d15ea20745ce80f91046275c60e8dbd07622d2209bc30506162d841b087bb15a62a3c522806926262eb440e8f0d0eee2e745e385390a1e16842df802310462e2c0ec89d90c92227c57a8c9b198e3f940d380c7014e4bdc19090ec80870c1418587bb138201b40218efd0045010e18587bb13824c4c5d6806d16c20d84044804322da12c440e8777173a14e428985a1099e27b46f4804d21e9010e18587bb13824c4c5d6806d048e09a4131826b0eee144c09b804293db12c45ce84cf0b4213fc30490f51bd104de11a8b6106c22f9440e8b9d104627644eb8c9b125e307409b8345017a037489e8b8a93830c2c1778b6106c22f943dd80691542022456281510eee270411a826904c6473c9038b2f175a48a48c88317079e27b420491c3224a4074612c649171527064e0916c958b0c2c1778b6116922984875831f077e3d146128951046a251481e8ac495430bbc5b0836117ca2a846f58b4895430c140118ebb24522eb4216806917ca2d843dd8f430eee483428c916d008609a41318155239e1c948e1877b165e48fc5c586492249119e3dd8be315420bbc187830b060a2d841b08c6b00da119c011842d0b121fe43c0879117ca30a45a48c6f104627646638ca10dfe1a7c2b5922922da30441348263239e2cba650c1df258e539c1d84c6f97ca32a464c446795420c2c3dd8c6b00da2f8c1878b6106c20bbc233916d138207543bb87810f221fd45f28c291692208c6748c6f13ea3262637c6ff18de0ee47834c998c7a4e4c914883a98df510491489f098d71e4c2c787f888cf2a84187830506161eec123826904c609ac23387911d1e1de43bb87f910a6027429b927088cf2f8c1778b6106c208d45f28c2516922fd44ec89d7198e24bc60e8d3108ce1e043c98f030fea07546358b2f026e45cc5ce863d20f21bfa635c1d507ce544478386fe826f2cbc3a08e43017a03c407c813715e9119e6638be5032a02243dd8ad3151e29143bb87f90a6e01b40b5881d239e1c949038b9d165e2f1c5d692290a3e168418b8d81218a430c233864d0eb530967a28ceb10e52a863dd8aa117c5))) (q (q (ReplayFast.packedGroup 6 0x16642d5888100fa2d2440a8049175a18fc60a85ab00923ddc40b8bd1173a1664026860d211a2f1c18f870526c6374c24190e28fe316ac218881500922eb440b8b9d165e4db45dd863f0fe23cd443e831706aa209c07885d51316264469a894113562f641a686cf08661fca413c60d009a4cac760801d183e022426b90968fe32eb45dd863f0b56209a350d1b30d4203d21b4c8170fca1a043f8886906d201f431e8f4f13a64e543f286810fe221a403e8873165d06d61da83af036a10b2424c84923b921ce3f286810fe221a45c587e50fe21a044348bad0fca18f43f8868110fa21a44e98bbb1e9e21cc4c589a9173a175436780f103823b0477448738fca1a043f88869173a1f941b487f10d0221a45b0839b0fca18f43f8868110fa21a44e98bbb19363734241966d189633644c98f4f108a2b4c5ef8bd90fe60f2c43986251136052c47e88ad1ed21c8c5e3489b834a38a4a9948738a4e11ac46189710a0e15dc2aa8e3f1c291fce5698a8f06aa326c2d8892f062e04c47f18e088fe31f94340807d0c7a1fc440b89d31e2a1fcc5c788731e6a20545b48bb11b9e228a3f9cf1506d21fc43f98817113618f43f2868100fa25244e989c1163a313c57149c18fca1a0403e8df50fca1a0431e8c53135e352c3088aed0f221ef442687f90b1a49c24a4cb4f162e314c56e489b9e2a1f9431e86810fe2205c79a881510262ddc5ce8bd11b9e25745e347f38fe61fc43f286810c7a205444d881713a63cd440b89491382204c5bb49c19382274424692f712fe326c69889a913ca361c5d19109179527966dd8b9693a32e445e08dfb17792706409895d847a2f624a4cbb1171e2da46e78baf1f2a2eca44dc8171135228e5d7823d1765226e40a87f30fe20da43f2868100fa18f44e9887311361f94340807d15de18f44518aed047a533244dc89b163a313c5a748a3964a2bac6298b929137338c6f28b1690e72c8462c8b8e904f2eb42cd93948fef109421180228fe720543f287f106d22d343f98b850c7a2e0440b8b6316f62df45bc89d3221238a46c347f396fa18f479a881715c22de44e98de48fe3204c3f28caa8deb1e445d243698fca1a044408ecf0a920f8c951841d19560da408787e50c7a1a0403e88811d9e15241f192a3083a2cbc40b89ae86d31f9434088811d9e15241f192a3083a2bd449287e50c7a1a0444088151d9e15241f192a3083a2f4479a88171e9e2e745bb8dcf06d11bc633680488ddf0ec4952818500d91b762fe84cd0b863ff432bc0db0101172618b889a8abf4814630808081df34d44c189d301de047c9fd454f85360ed229bc64321223afa288c88f2b3513ae3858fa6802b108420f801489c7131424b84f4899b48e495e44cb8e4a1c8c11584a700d9119e163822e8757041c5d042e38376478213ec41b075d09e63e787d1004509ae91582e304d3106c011426397be2f8c0d5c76516ed041e3ac8ba681072bd45ce8dd11715018e1be80850a8e14f42a1854929ae018c1f983411cc2086c04094090902012c26584cd14ba008c04188152929020e44381db1fee117a031c0850a8e1524a6b8bf306fa018c123821b040e020c3d78771102a16fc40c810704fa13ac3a14083861e09e2031c083010a151c5f9853d06fa0204a04806301c60cfc025881521fe2064083c10717c5020e1be83430682037410d81ab0103020404141ab902a02142a3837d1cc214f4a048549068603741a0821b090213340258a5d0996008c40c84b120722f8c57a8bad173a03e42d083671bd102161be8f3d25361b72041c0850106008a046d22913b2331c03dc83b17c9018e1be8343270646ec2a385c6805f2f8c0178bbb011a018c3c087910f263c0c5f2807b1692298413181ab13b2331c905825b10762d84597967706fa3cf2131c36726a20d8457a8b6103ba4a6c65e407b80c61e3c5e3808d005e2f8c03d82690ebe06ac1318b7684d31eec18788010ae61e4c939879117ca3c0c3c08bbb13b2275c4f08cc7183a26b475f8bad02b209a46ac87731f1602e498883b3103a102437b426997ca3afc5d695bb17ca3afc5d695bd0c7501ee031879117ca3c0c3c98781005e2eec3dd8be304aa2d841b081ab13b2331c75f8bad02b201ec134877f053209ac1e78b2f29e60eac21642698f222f943c08bbb0f1e1eec5e38be306c206ac4ec8cc71d7e2eb44eb8c1d1e0605ac3f18ad3148a1dcc9888b2f062e45cc82f8ed70cae228a03dc0631e061e445f28781005e2eec3dd8be316c20d840d589d9198e3afc5d6815913c622e44978793011a119c40082690ee63e2c03d931104924e6459781b707720c5c759426997ca2eec75f8bad02b22d843bf829904d60f3c59794f3085a09a4044855a88cf018c781879117ca1e040178bbb17c62d841b081ab13b2331c75f8bad02b21e4c04683050fea01ec13583cf165e53cc28883ab837a18ea135d5bb108501ee3dd87910356278c45c89d9198e2f9478187810ee601ec28d851d02b24c440118b2f079e45cc21b863d081218d47a18d150d6629920d5c82317c501ee5dd8be3175a32a475f4063811a1eec5f191d70ff21fec5b082ef06c2018c5f281ab008601ea0d5cb61169243ac18f81ab1e8901ee3dd808d0ff60c2c036806317ca2f8c8eb8b6106c20c1417787f9005e2eec3f18ad3151e1de43bb855d1f16) (ReplayFast.packedGroup 6 0x5ac1dc8939037a215450d9399004521560de83b90d1a003431e93990046333c41189d913ae278464d8d31135a2f7c5978bbb173a06943b283cf0e9a314c4b34843907a210cb3b885499ab00345c54cb78ece2bfa638d44525a631d22efc4791f1a05643cd85de91e31e5c3b845dfa4ae18e482a8773076e0ed44e581bd19aa177c0824771801a2f9223ccf8d02b211e42a781910c6911e67c68159196e1e6c3cb855f1aaa02048dd818f08f115ae7c681590f3623c43b9863b0f3623c43b88f8d02b21e648e69399001a3c1c0118ccf1aae286c2b58e8322f24e4490c838118e123c647895149aaf00348a687990d9a53ca6aac55f0a3618ec0c2816100da142c0404c9d8b3232726a7c499223935267ba8bd280ff063c748866b01ba0ae403f4d458a92117c22e818b058601b24bec68f124d183e74e8549109905b62e5816d0c064ca45c284d90862043c30789d913ae278464d8d31135a0ef45ef800d174e1a3c31f8e1522c23714367852d0aa215fc0b981cf120e25f24b3d0591b9a1b3c3658933039e154447f8967097d291e3aa8b0c8c1f05b468a8bdb0c1e208a320c2dd2571183e68a8bdb06ca0d6c5868041165105b668a8bdb16e205b43b58b0c82db345436185cb0c1e05b45ef43c782ea05f4367416d9a8a2dc468a86c30b9610c40878ac7147200345d385a10d1e35245ee8d390c8619044ec89d713c233a41e38cc7132634c44d68ebf107e189c52386cf056a05b447b8fd88c832f6c41182cb06b62ca40318cd6878f190c34785a113b2275c4f08ce9198e34c44d68e4f107e0ef432086cf078e3dca6a4ca1917a535165b88d1517b61d4c5e54d438dfa1c0c35580e69a833e345e94d3f81c219b42e14d3997ba20bc493cd39174d0b4e49382d29a7300345ef4ceb86ba33aa68cc087036934564098bde9a1b340c1f58c371d22212a681c84f0cfe3c02678c41d08bd33ae1e783171c311496417897f1306255c4fa86230c4e44fc292814b07a23fd2671cb85174e2f745da8643158e2a0c51c8c9b162a047a670cd0d0661337e3828d88835b038c0d6455b8716486c445830f0c0226cc045855a997f0e1430280e323be4d34a488344996323ec3a14cab88ca11740d7918099430634162833f07f9326653a8bd685cf49bc74887ad236d0946173825098df2f7c5f28b771caa2f1a2e8caf516c217446818d8c926b2eec5c58bad126a2bd217fc3cf1b020bfc4fa4c618fa61f540114935862e24d217ec2fd17150fd637483f498b32e742d08bac989f0aec6194c1f9afa19d4aa59082982f262c7004c158112021c3f04b638176020243ec42108c11ce65a48319165d1ad65a0883317490da639c8b8a833f067c3c894e4833f205c40a881310fa212c426863d033e2d8c03594870cf219bc33e854113a60da435a807d27162d240748bc717162f447bb831f2cd50da643e8813102a067c1b4830f11650da60c8938b06d20ff25b1c81310fa212c426819100da0bd4160880321aa21f4409961716c61a0c3008d4896c7205443e92f91841067e3d0887d033d2c5e1f49143076a02dc0c0807e95c7078c447846495c30c1c20f846295ab491c68244558ffa11543fc46ef8a9246ec37743f59d1e0fd481d4ac583c6182438149c18706532a109c84f0426213238cc0df0e3104064f2810107f62702550c87f0d6227b41fd8ccc94cb29941fc83fb199a2972532c86d13d92976747917493ff305c42849ed909a213c3d68e8e93d3036404049e58f5a4eda4e8c4e113d12526355894893830e1c95049b188be119416e8312932326443f292710a3e3bc42b48369296126463be912b13fa49c41b48ef0803331cc2a2801892931ab401149478ad606ec011494197a2242e0178bd8878317f44448d4a82832d240a08b131a9622dc5bb8329023622241e04141969216ac48587230e4a129c24f8209044e0874036808101b6170c31e867f17ca29a460081411281242e45b8b770f1e242c5ef494186b22bd2485c81523ed228e8c885690ef11efe3df87c10045226e903903890e721cc1f18ca50f5622047198c730a8a1ca48958bd890e722047dd4861935e2cba424d09110751fce3bc85690ef91fc63bc877f0a7a147a2f2c5d30bae1a3c52145db81c206442e1439d9716181490b8bdf102a22dcb054141971618144858a3b165e12946a5814111162f7c40a960a828318144858b2f1a9628ec2528b770cee062c0c7883716c2225c1e78d8113ea24c469a8e090412179402880c502810dd65b082f9039a1b0c5d68f4f1eee1b3c4d489b1132622e485589ff073a0dd21b5c04910c20bf631f8bac81d303a4597936d0fe22e2c40b86011a9621f444087f3102a0bf40268f33011221242ed85be85fb1fc45c58601102a03a45978d4b11022d8443e8bdf102e2e749b68bbb15ea0bf41b547f381d203121b5cbbb039a2e7407c8355062e2a3c5228bad1e9e16847008de51316264469a8645125e250445c89ab217240041b589468fe318c42d587e50b56205c55c80e9165e4db45dd8bad1e9e18fc3f88b6111023cd44d740e9870a01f440b8b49173a03a440a8f35105a2f4457a86010c0e2ae40248f571e9e3ddc5e38705071903a640b887f10fa1fcc5c588150c0222dc5e880e9108e33b417a47f390fe205c2d587f3104f3d3c40a8c208fe7205c5ce887f1776)) (q (ReplayFast.packedGroup 6 0x3ba1cecb89105e2dea172cbab17721a3c5cd40ef8b0248a47a7889717be2f9441d89f513f234d44d680ef177636eca86426b8b021c44218881324522f9441d8b9d17163d3c5dd89f9135a27d469a89830b02274c6e685d30baa09ac26789330a6239ec0cc8491039e241c4b2426ba45216044e98be510762e2c7a789f5099e260c6db82e48283205c25585ab0f363e343cb878f02821814070838f10264ad4416839d112d050605f879b1f1a139433b85fd04d6170c2438813031a153c0a044e590262eec3c78797002e22dc4098be51e9e1e042728ebf13ea34d45ce8c5919cd13965d38ba30e9e2d9a0bfc18902fe153a267c9f9135a1b3c5dd44ab8f1e204c5ef88b517a111e66c38b66875b0544a22426b8cee1b7205fc813017d09460c48187068d0366519883a817f03641288f570f32313402791cd002e1e6c7c687970f02205c13580bf0702102454083b105321f5c0a8802326ee1c84a2486070b0a13fa1c0d22917ca2f445c58b61175a2c4c57a8b9d01f208ec528864906a2418c41d40bf81ca19dc2fe80bf26ed09ae06c879904a231343cb91cd04d6205c5f2801724521e6c7c6878107020ec41d781850fae05543b98c1b26ee02042c089d30e4220ec5ce848113ea2eec2588d350bc90e0612880d90f3231348e6826b102e1e3c7ab804f1f1a1b344d2838105321dcc1d6842d037206bc3f6808108f2473c41491dd289111e63cb80171e9e3e3439084810962135445b86810b02064c5ce8b8b017a34ca1c0c0d90d9a1e641288c4d239a1e3c7ab804f002e1e6c1da8a950fae1dfc1a1920d1052425ca24426b8536088c75b9339036903be4e98f4f19ce2e7206cc2511eae1e6462691cd0f2e005c914879b1f1a1e3c3c088cd07023b2caa9916706861c8413680bd01b21f5c4468081076a0ec42c0877304d6205c2408f4f098203bc4fa807a88a34c245c042518f2e3e343c78f5704a246ec0c781370685094600b879b1f1a1e643cb878f0f0209448e4872113ba554c7ab88172452274ca1a929b293e09b44468f4f0b022f9441d89f51f0a2e72136c4650c82117a128cf570f2e1e3c09bc3812869005e7c68017026e09441368c210de2529c0728721228a170a136c81504a10726a0d920b03922d3212cd67717750946478800d17c604dc00687970f1e04f406d86190f022f7c5a48ab3148a457c5b08251107627d467488230ece0d4c9268b1284a3005c0068bbb026e3e343cb863d2cee529c072872118fa170a0abc6531b1904de0ab8137001a092e40a8be282af0034597800d0f2e2f94006813d16921e041ad8dc8826f1e5c3c78017027a1e6c7c68781026e055c1258bdd176a2d0c59480311709092e3a68b3f17022f3c5d880311649055e92b815716361394125874d1649092e12d89f519d2092c3a68e3115d5092e07092152825055e5ee8bcb16862ca412d89f519d238c457780e1242a50da09bc00d0f1e2f7c09b800d00922f8a09bc00d0f36495c5f1800d17a2415c006962e81774e4c44d401781761e6c9c98f8d28421a7400b86350a3a04360ab808081d7472c4f4834281b729a45308b46817703ac00680bb103d005e07580bb0f364e4c09e800d1f1a1e643cb878f0f02508434e940d240e1dcc31a80170fae060c0bf91ff1126043409b824b0446036a125c20726ca094495390f2826f08749ef410da3fe224ca4f85f30df6039c06d83891975036e5f28be31ea22d246e48b2e817703ac3cd8f8d0f3202ec06d81370a361dcc3b78259103a005c125801f003600349c98207021a088c10e8be317161d0c5ce8f510b3212c426785df1bd21a3431a87d702fe03e457a86090df613a409c4259826e1e6c903413781761e6c9c9813d026e0964228869f04d9114681c801684b302ec3e78e49002d04de14b89b881b702ec3cd93931f1a503406d813708f2005a06dc79b272650347c69567202202ec00f92070ee61dbc00b824b01b616fca5382590bba1d0a06dc721040d02ee3cd9393027a3e3405d956708a202040ab80db196a3e4c53e44518a3a127c25540bb81d61e6c9c9813d1f1a02ec04092050a3a51b4346869d0c7210ac3e88143030605fc3a1813d0f3614744dc922b001a1e5c3c787990962210c5f182d90f02387c4118083293e11442b58c911711210e09e879b0a3a26e4915800d0f2e2f8c71382d90506387c41189d9128a4f1205dc79b272650347c6815701d618e43b78797027a1e643c08157272618d43518023001a1a74346884301b202ec08581df293e51a40c983b917c6517c351869d0d1a003442a8a6113e1210e2ef874304923e8c5f18b8b173a3d442418599104642744ec80f11936409c05d45df89622e745c58be326a215ae2cc8c47104503ae3cd939301d6006c36e87e481d73e340758815009203945664479a4f626e2075cf8d102a0124ab38acd027a003407585fd02830504597413d8f363e340ac856b027a1f9492b85df2ace2b3436e80db2336153a09ec4790d1a15ac7c68159001a1e6c3c7813d0d3a4e4c351869f00460a6431c851d0ede344c4e5806517be2f8c5ce9351199e020405d80f1021642744218b8a999f4cdc10e89398ece2c4a42acb9b01e2042c84e8b89108717fc842413d801a2f8c2ef88f1001a1e5c3c7856b08f23e343c08cd510aa210c4fa8ce902792156006935102b2) (ReplayFast.packedGroup 6 0x2ddc5dd8bdf0afa03745f282591abe31bc7c389a9104e36ea126c24d1715037643980dd178e346c5d6424d86d62f4209bc19f17ca1f8c5c58b9d15a629145478bd100922eb48b18c7d131504ce8758cf681eb2eec68f8bde818b384c59740b79152181c062935f049a02da062c81517a22c4c444875117bd02fe3bc877d0ad2147a05bc607102620b405b80bf0d62031205fc607102a02dc09985850b1620b45688813017e01243308bd9286a03148e68c65238e008a05fc607102e205405b81330b0a162c4168ad110262f64a1a80c5239a47048e387df23b61ddc8c884fa816f152c3c081330b16181c4168ad1102602fc40a8391102e542405b88b7095601243da813707020af41648d8a816f1ebc3dc8067058e0af41648347286a0ebc54a81b5076a4ce45008087016e30f40b240bfa376013c09985850b16181c56888150722205c05f84fb09ae11fc07a9507095627b4a2c40f5803e46ec40982b108ce01b41a382bd23a619d43d78a01152a50d205fc8152376162c4098aa10b2e1a1405f80f5095a34a4b1f4aa1a376007c24c84970562119c8e983468b2f20545fe8d591542165a5fec5850b162ff445b84ab00923e643444bfd8f5e58fc9d8851f140104ce40a8ad11a2a04cc4098bd901de436a2a5c8130c0e20b477280c48267181c4168ad11ac61c0409984fd102a2ff42b2856d0a9634526b1c607105a35948e088131ac5152e3bb854a9acb181c7a38bfd8c0e205440b91dc95a32224303882d15a23b9440980c495a322243038bfd072104964098ad1024a22245fe8d63818a3f82568d47110262d845698a45151e067c5dd8d63165e205440b8f5717a222dc5ce8b131fa62e2c024835d189a48a47a7871d21d635c45684d6390262eec0cf8355079e2f648288d2b094a0824b3b8ce11abf1f949144d598cea21fcb1d90730d62151c17a424d849a2cba6abc08b269d35564b0849081a303448b54cf7877633da69dcb510c862d7a69bc7bb0ef134ce38888211d921d1c0178bd099b731949cc86350c72159c0114c6582be31922bcc3d50af243423bdd0350ef5155e3478556819f033c0039358942353cc50885150f2619a43204c1b983616f674883f90b79306e60d8ccd01ca0fec8d84c1b9a66306c66d4d338b8e306e25394f68b7b3a4411583471d2208ac33f8ccd0b7a1ca24ffc2e718363a443358845045627fc3944c1b9a2e306c6664d038c86525a13dc22704f527ce4f98ba48a97152c5e44cf98c9e231a66ac5a123dd333e3248916996b4c6c5cb4c91964a2e8c5c08a8515d531f632487d098db45845ca41ad870606b21e3d4e517a90666a0e8bd8815b1a3c32189d913ae27846638d31135a20fc15a89930b4217541e386cf25c226543138199015a230c1cf92e498c7223c1878c46989f48e48d74c478b22200a610c64f1de92c6e1838b1a96cb48e48444b1b8f961fea58ac023159b16243594a819c022e523f7c81917b11aa60ed888f0fde163c4e646a58d4a1aa4011406591f601943a14a7d8b42190ca5d85d28d6721e4a5946af8d661abc01147e18ff63bac3f04a69911e23ec8ad88fb00460c1c3fd45938a82164a530c6092351294664d811e948f0c340364a2b9292219a43ec1db10f9281e3d28d0a93bb1b2c367852f1b4d065e0cb814a9397220c67c49c7861e475c3fe888f1f15122e0f1888f091526e61e7913e896312c48b0422d84123382100c20104591b9e2d986e7022d262640b861092df190c3478de122c51166681845923652536347864912de00d203bc077168d241e11486d88e6f203439b834e91e3164473b4897916a225c35ac0610d6922d65a380db001a28ca44bcb49246a2d24436800d11e2241c7478679112e2cf464388b505760b143e9877d17da147a483cb4922ea23c63cb8b3d0e3a225c5a248b5801a28cc5a3889b116a23363cb8c56916b03d48278a5c91371ef450f867b1d1e313c07a48978eb21d1c3af8b43167e2ccc44187911a6d215633593252af101de509859b0c7e16c4417883f02f216bc41d8533153e0ad4461897111ee188c23580768aff1244769857e80ef166c41786270c462b640a580770a0d0116187859122ae200c3c887a10f5234146b9851103c215bc7dc846105d60112421cd070f42329439288531053089c74747ed98f20fc44e040c78cba031c44f47d199362c5489e473d9f1a132a378c87b15891b7649984908a4b17fc2e18ffd01ad025e04b8524892b51c463641c9906e0722001c0030929047e2d5811e8d0320dcad24641801a2d922f2c00d2b05177e1aa873c85bf318c06d413585be04d22eeca07286d05863e6877681bb488c030408181ba02020aac1550101053e0a7808082b7056c04040d381a6020206bc0d70101035606a808081db058404040b7816e0202050c0a10101007600e80ec82d300740b44165803a0592084c01d0211006e00d816489d3192457f44e5938e2d42267c74d148d0bfe31f93f283ef1e5c0778be10f1e2c6a0a0c0e10cee34ea077c0171f1a05ac3cb878f0f0202fc2558141102e03bc4098be5245207dc4a68b2f05fe08243938483175a2e2c5b086491456304217fd22904d72eb45c58b610c920bfa0fbc26b127e2cbc5c58bad173a2bd45b0831703ed09ae5c589d317a22eb45ce8649165e2ddc57a86f3096e2622077c26b1026)))) (q (q (q (ReplayFast.packedGroup 6 0x2f440288be300622cbc3428cd7045900c6006801d00a200c45f14051801a01f4125804880630144194800d018a00c45c5824b104e4d6a018c00d065201440628bbb08620c5c41b801d17a21ebc388863d148a2a3c30c8ab30b5600c4411859d169227644ef89d713c2326c3588d31135a1a140308e652ca2008c0ca841b237e1a3431586af0d961b3c041877d173a2ae498a852d021e0a0c25e8d870ad624cc26d8f73181611d410681fe818b1ebc31e800d2726198c447830d0f4a1fec4018eeb0dda208c4ec8cc7018a1aa4a9b802280a3003419487e3106e00743d7863d0c322acc0288b8b00922f8c2f18bbb001a00745e88a17045b1d545894051801a00745e89257140e092ca23401d801a1ebc31e8619156600745b0881517c6152c5dd84ab0fc61a445f28051165e178c18b83cf171619b416f822d18f1178e5978be516c22a3c41189d9125e378c3a0454b801a20545f187af0c7a4e4c3308b8b103a541c5ce84831939092e92b866d1429007600e8691102a01460068be300a21ebc5f282631c2e495c41189d919361a143dc872280a300349c9822b10e500761258051001a092c40a8b2f1ad2007457a87af0c7a152c5c580c917ca2f8c411889f13b2201c64d8cc723ca16d22a5c24b24ae19b463c82270bc5092e006801d15ea2cbc125854b0cd6495c13188b700fa0e2c0258f088a970034597801d15ea092c348800d0fca098a125c7af0c7a0034330824b001a2e2c064889f103a2ae2028c00d2726223c18687a525b61fea00ec00d0a9601f45f18b1320de152c2f193930cc2199c44781e32a0e0c343d28c792c3a200c53481b90b221b940288d6d003a04e22f1c00d1ad21ebc439800d00fa2f8c41189d9125e4d6c597831704120cc41dc85e300c1209e92b866d2a0e1e941ef8c79093e0bc415c80ed0769152e006854b0cd6495c3368661102a089c63c82628a9700343f290610a96267c9c9890b04c5152e3f2800d16ee0034485800d0a951ebe3d78685801a1a123d7c00d104e2cbc4518725044e495c3f287af17c5228e03e8b1306e22f8a413c353001a228c413822900fa2c4c1b28be2904f209c1a448a3831e228c115806d0a92379a451c353104e0d02439c6850e49209e8dd87248fbf0d9458947af801a0ca49a8469198721eb4178800d0cca1c9483089e5058a4d6c2f28bd886570cac72845e3aca23994011841b1e0e46fa2cbc5770d221b2a131cbe317be1d645e385e304c6165c3d7436b8bd244cc83585c51476013c040806d09860daa3d7cbc717ca178c5ef878117c61ebc4ec8c9b0e9a1c8c5e887b98906207498a47af90461d9c1a98b13249a4d4239cc41927c21454a9746b19936331c71788072cd913de27b8b768bc72f1c5ef8bbb0bc62f945f186b110461d9c5898bf326a11a1600b8bd88bc72f8c5ef85e30d0a09622f1c48317ca12ac5f18bdf1776178c4fa8ebf10762eb44038bd9002e1ce45c585af19361d9c4ec8b131046335c9a8473997be1a145f145e38906178c342c4a50355178e674898317161d942da882316ee02f43b38b1314aa4d42255cbe317be2eec5b084ab0a962ddc2f1923d178e1ce425282591a8e2e2c5f28ebf175a2f6400b86848e732f1c5f28be317761ce4358c9d9198e1ac239cc82306da0ddc95646b19d7e2eb45ec80170e45178e2a584ab17be2f943c18bc70f022ddc5f185e317160964342cb610ece2c4c66b8b2f28220f3c8928823100e3a4c4ec8209193641222f1cbe50f062f1c2cbc7811a1515f600b87248ad3039466642ff8d260bfa2a5cbe309ef1d945ef44ab97c62f7c25584ad8eb22f1a255cbd9113208f21c3c8ad118e23f4452846b21790dd69148abf107e2f92062c0c516910d5e00f80be85f30b140c6806c834b1f043bc828d262504ce5778b5b1b662e5a092c09901164642080cfdf0f2e27f439188a30ef902de7ef879722561c8c8c884a30932022c04c80be80fb2c4c05b8bbb115206940928bdf17b222dc5c583870e4a12ac11e88810266040403e94d515ea1c7417e881706e904ce589812517be22a40d28bd9095608f44408b6105f20e1c39282090e46126425180b7116e2cbc4c883570e3a1ce409944ab834a22a45ec83870e4a1c8c24c84a3116e12ac4fe87e5017d12ae45481a5024a0e1c39184a30e4a22dc11587e509562054626949f286912ae05b88a9034a22dc5c583870e4612642518725045601b411189e917ca357c12c848306d216bc4c189f5107e0ee49d684fa870f06945ec88150955049645481a5116e06942568b2f102a01241b48bad033e2f946af80b704b22e2c45484f716c22eec2a5860d070e205c0928b9d1e9e0c7c7c380968a9702dc45481a5095a2cbc27b8815009213ee40b838089ef20540cf8bbb28e2205c45b8af5173a2e2c0248fd301f22eb494d9155275a262c05e8a50895b067c45480b7095a2d842339471102e180426bcaf5173a2e2c12c882718a512b60cf8be5034a22a405b83cf095a09646af8d8113ea178c57a8317024912b6252905129c9119e4458d4a872325345d641a5902a22ca04bcb8b173a29144c589a9034a3f0470a919d0d9e03c407d809703822fe409d438195ea2e745b08bbb1e9e31642398a5900fa2f921b5c54109ed0af625b8fd68443088403642b197762ddc5ef88150499037655c8b8b173a) (ReplayFast.packedGroup 6 0x216a01dc3c10af200ec0068ba90c1621ec4a28cc710620f1441b8319073607d440d8b990b422f5440c8bcd132a1c145e1835915e20c74204841f2c2253244a487d30506242c3bf87810f32210431e9086863b0d4c43d832903c6118c22f9307058210140c8831d129228ac37f86fd0fa61824073431d8606410a0fac81b00760f0440c8bcd125e31fc00683c100762ea45cc85a110620c644ca81f50af22f6c51e8a870d22264c4a28cc7078a13ac18e884105661e142278f83074a1a2c313431d878200ec5cc83c5106200345d485a1063226543828bc3125e182c19980bd121a18ac5b985792cb100ee305887b0af200343488993128a24bc6638831078a0c641ad8c8b18fe0ccc05e88031292277c40c881b00762a0c5d38bcb172e13ac2d0899503ea1c145e0831d0fa6219c204890b299234843c082a70c8e3e0a18ecba70b422a0c10488310046076c18e88410f020acc394844f23221df414183a3074e4c0c7c186990a06188a18ec63d0c921bfc37e8b850bf642042e3403b925e0c646458831198e3bcc34883c5107e096c29a83c300be26741998c7f0c161b0c006803b14de197c5c68ba301862014385821108cd00ee1e2892f1062331c779883f0786251418c8c8b04b614d434888ad11c20ccc4658921227e033c18e810f118e31fc41189d7183a34c401d86d9132a07d4452901f0e161874a0349df8c1624bc1e283191062331c2bc835b066602f40068bd3149a20fc4f9862b2241200e49783c5063220c4663860b0af20d6c19980bd18fe322c0068691128a200c5e98ba514fe293412d883f1de614d41e189f3118e18ac36c8b6f132a1dac233480381160f144188cc70af20d6c00688370faa206441f88030c924c24459c74d174d200e2bc800d198e20c41e2831904b620fc3c0863d0eee464480e885b170a1e0c5bf4579998e096c3c088030af122a657089488af30f042bc8bd51152331c12d87810f7a22ca2bcc8a913be331c41883c5107e096c29a87e30d2224bc18c836d132a322c1e18579234a416a454ccc710620f1412d87810c1621dc4a28319142a2d643bc8283115256dc1d148a986320f14418860b198e096c3c083c116ba285441f800d16b21ddc41b84e50c7a1aac8c888a8942b1ef45ac49df801a277c5a885a110362d3a4efccc710620f1441f825b0a6a182c361800d07821a444a2892f0632277c486836d1b2a322c19983c3056616b44cd88c714ce1b624efc5ab1036182c361800d0782277c6638831078a20fc12d85350d222514497831906da365464583c30566266c46385a114d61b624efcba90b422e624c8ca87147a3022459c945081622ca401c8030332182c43b89450f7a242c58d8a2a9007182c43b83c1125e0f14194872504123974401835b17a925363e487f8904f11ec2b848038f7a1de48eb89fc8e37159c8c887288db3187c7d681f3249d182e1e28cc7106220fc12d892f0e3631fc104800d0c161b64525471b878a331c418883f001a0f041ad8f488c1700341e0892f198e20c41e288370c16200c5d48b9f04b620fc41388791a761c6c6ca4827801a182c3888cc70782200c5d48b9f04b606643de8831078a20fc712863d0f02251418c8777104e242e20488b39ff25322454d2d72039209e00688670ace46441ad901c90070034305871107821a444978cc710620f141cd825b107e431464981990a6a3d243278a7314521ef4ada88c7160a05bc5a98879100505be4978831078a0c641b6816f1b29200e3c091d682df46940b7460b998e0f141cd825b0f06209a1e0c8130781119e15992cd0d090f0640184670c16331c1e28837178e096c1ba878307822f7a401c467198e0f144098bad0e8344fc5c54467902a182c0068bc7043224bc66383c5063201243a085c3017a0ccc12d878306aa2f7c2338b608e83182c5e3892f198e1d049e98bde8e83181457a85fd177616ac6b088a900f9182e49788030c16003440a874117b122a61ac8c7f144608243768b608e830034024860515ea0f14077872504121d02439c4a72c2d182e1e288031026182a379c0ef0e49182e6638c9b106e2eb41ba85fd0be2182c5c586490de5209e5da8c93174d200e4978cc710620f1441b83191026352c12d883f0f0218f43928209066e441c05e8b610b86223412c47b980ea05323d7c359019d1d061ac8e5c8d231a4438bc6e515951bb690d838b061e1814300954c8dcb204c569469180b20154038807300ae01bc348946b125e331c12d835b0e3631fa354c75311e91a46663825b0f020d6c4978e4518fd1a1638b909e8c5712942fd85c488db11b47e845e3910e3d822aac307111e078c571846323764b622a5cb8b17ca19245698a45151e098c3f187d08a5b01ac033868888df11bc31190590a4e0aa42aa84b989223e7c25f42df803a2f1c91e8219801a08645ef801d049743745e342198fca2054336824b001a495c33080c5008f00340cf807d0c02486c5b08bbb06162f9440b8b9d092a2bd407c835f144607345a48c0f165e2b7c20490e9206a171424b80ed043251341408235008e36b4721424b801a007498f41ff997e012cab440c58c6201f2018c48116c50076006801d0d222f9200ec031001a00745e880c503fe01245ec9257002e3c820ffc00d09722f7a062c00d17be01f458980518ece2f8a018c00d003a)) (q (ReplayFast.packedGroup 6 0x27c06bcedb165d027e03e8075243613ea023c07d00ea486c5b08bbb0432170c05e809f169250e428a851d01ae2bd40e685df165e03940368815070a011c0ff40d7a436067c65f8d3f01ae0ffc781806d0616549204fc0750432170c04f8af51a7e3c0ca2e914f293a035c688829b02be4cec1db409f843201d42e180bd00fa486c5b0819f17ca2eec1af8817173a568c477892f1baa2cbc0728c0f142253f4432931280eb205404f86010c0a012c03e8075071603741878cb30ab60ba44d940dd829a027a03ac09f0c0a037403a8b2e81bb027c06e819f029b2f44300957a81bb027c5e8860116ee55c45f2807d013e1804302804b070a55a45dd85ab1ac22ddc57a8b61039a2f444b78bad043217ac0308a2316924a5c50886bd19c9027e5dd807d171603742fa860d01d22ae412c809f0ba22cbc40a80490701027e03e80dd01d2357c5f2860d15ea17d455c8b8b1776027c5e3814d165e055c4bf88151572337c5e8414d80fa0e2c07482591abe2bd455c8b9d17162eec40a8bd100921c145d68f4f1c020e344c58b49193626541ee8c66826f2e745c580490721027e03e80dd01d22f9404f80f59eae2cba06ec98916ee2eec08785f901620ac203acbd115ea2eec5228ad30b5617ac3008d6116ee033c4d3894f125a23b406e807516c207348838d9717ca2d240cf8bd901ea1a346918f4e81bb2bd41ac8bbb065201f412a8a8f15a6082406e8b61039a568c6d19009065e0a2c21e8411082601e4495874f05f5037603e86ed2ae101d606e85ab0c02358403a8b7681bb2bd41ac8049126901d62e58bd115ea0d6403e838b062e2eec5228ad309b21844067892d06620ee4ab8888b061e156c03a845c819f12dc07c8359183a34c47218da5096654c446095c0813f027c41b8b8b1abe096418b8817173a184408780cf16c20f3c6c0835513ea33844c188b0819f2ddc5dd80dd0163205409b409f906e18042fa860d09ad01d617589b2800f1ec43d29416800700a446589bd1186082c7d780c3132a000c1084005878200ec5f18005125e0f1418c88a30666027c5898fb32b6a00a40288691198e20c412d9093107d001601d83c117c60ca412a80cf000e0534a088004800f033c12a803b013e00a43488945198e20c41e2831907362eec649825b107e0acc29a88ad08ce23f44ca80b100ea001c0f98756829b00ec1e08be306524d4401d892f078a0c64199805117be027c1048831198e0f045f1814d16ee1d4c4a0414d817a0c3c63191570f022ac44208af50c7a03245c5862b0bf62f1c9e388fb04ed033e01d83c117c624bc6638831078a0ca441f9351078502c66638831078a20fc04f8945299234840f9861f00eb027c663825b056620c41e2883f0a6a1a4401488cb124222b447e89450632407c058814d00ea0684269400590620c64348809f0052331c1e2883f04b614d423389950566232c49086c3128a24bc19985ad1336033c30f8005203d033e04f8cc704b60acc41883c5107e14d4014869102de33e204fc92f078a39741ad83c103e9014601d83c10d2225144978cc710620f1418c825b107e3bcc29a809f0b5605c432780511cba0cdc01388ad1196238449080cf06e62f8a028c171128a331c1e283c1007620c4779883f04b614d4348864f0052232c49082d50c3e243c18c899500a21a120b8c09f0b56331c41883c5007620fc12d85351de61a444978329042e0c74014817104aa0dc408d83c30d86266a0b8c217063a331c12d878310620f1441f8ef3128a05c210bccc70782096c3c0878310620f1441f809f0b5614d47798691128a24bc18c8a3d17861c941048e5d066e05ec45688cb11c224843d7409f8782027c0fac03b17c5027e0fa803b013e2e2a0b8c21702e2493c16a81f32262247210bc029198e096c3c18831078a20fc29a8ef30d22251418c88ad1196119c47e890f1242265410b82d501620e9a04fc31d0052331c12d878310620f1441f85351de61a444a2892f063238bc20a88cb11ee246448782d5013e0ccc1b88217000e0e9e0f9940a813f331c4188e2f078a20fc12d8945063216b40618995029a068404f431d878a00ec497832926a2397204fd4c91a421ee404f41f5998e0f1401d874082df331c41883c5107e193c12d85350d22251418c86d9063900ee3488945125e331c41883c5106e0c6400685790076096c41f853503ea0e9c6458c7f06660f0c15988ad119623f4487892102de139422782d5014a103c0a6861f080a2652207c075081e134e80794c8889f2e9c89f8b8482df24bc18c8cc7001a182c2bc803b03ea0e9c6458831078a20fc1e1869104b614d463f82b300be26fc46386c30b56266c2278a8316b605bc3c6444f998e20c41e28579007620fc497800d03ea0e9c1e186910632322c12d853518fe0acc4658921128a113c16ac831078a0c641d2924f05aa403a227c831198e15e401d825b125e003430581f5074e31fc15983c5107e0f0c18c8c8b0a6a1a442d586c31336187c4ca83c5125e331c0068579007607d41d3883104b631fc159883f07860c6464585350d22232c48784058ece1a121d3c831078a20fc12d8781106e0db45ad84e50f062d5468584d283eb0f0401d8b5d081607d218ec467132907d66638579078200ec006825b17b61e0c5e18bd50f022514a6482830ef21df43e9919125ae) (ReplayFast.packedGroup 6 0x171c25382f5068d01662c88e771292455c631830f0f92008c0ed887d23761bfa02bc30f042d0156039807100de016402a80570236084447a8233154e2b4c5598a9f1066206c55785a1012a2a8c0808091152e1d1c3a68abb158e3b9c43c8a9b24422b3c125c005194d025618f8101081602544a9893d1cfe1ccc484423380de01c402b807300aa016435441b9809a0e240f189b723c206ec0dc8b6506120c92022cc63008a08663d38ca4842f0e24556421190322b4a105c3e310ea0696377884c823706944f0811a83ff055403641a580e601c4037805900aa015c65189ad15a62acc40d8819155e23d40d2820b04222b3c0ff8753154d084643684e684172adc3478f6283ff1684039807100de016402a805703fe342c55587230c9238ea0ffc74728d506963a38abb034a1d3456341f58bfe4ad407084cc834b1e3c561411b904604060808361154504060d2811b158e024454b836702022a4a08dc11b034b0d6c54d415390f20fcc67a8a268237046c1b38a928237024454b8041154e054c94d875f02362aec11489c082a7024454b8041154e01a408dc091152e1d7c55d87b119ad04060208765154d03160718e47044a4ad2048c6e5159601bc038805700e6015402c80910eaa23d2048c07300e201bc02c805500ae02444684093892e16fa048c11b018a054c04880930ece1d843b58ac715762a9c3c78fd3103a4edca4f8aaf15260dec7aa89e111e603e408c40c582022b3c551881515960ddc0628abb0ece2b1c3c7905109061dac553881d1a162abc5558c9d0c922aca0a9c1a502a603146958aba818b2054062415384aa01cc038806f00b2015402b89fd02a651ac11982c70eba34dc56341d38f1e34da0a9c25513fa074c0a99051158d074e3908d37034b2b1c0a9c76702372054565410182362aec11e81011546220444290151595040608d8abb0f2e1c8c241881515960ddc080814d1a2e18f42de8aab193a2074557414d9fbe05344f287970e4644ac05b853926d23a44a7b414d8e6a5352080c25502362aec59881008237046c3ae8ac68237067c062c761159502ee6528c88813f035c5e34075813e011c03a8b49165e00144ec8264813f054c0a681a128ba01d40238be3106e02ec0628229044a44ac5e38515253601b44f4810d0326078404f40c58342053405d914f02a60df4a2e8837008e0314131811b25aa4f8428a929b069250544f4806c818b011c5f1814d018a054a05dc153029a068441b804717c602ec062c02f19ae3cda05dc21b008e098c05d940d034902ee06283ef017506969e08a9125a9054e0238be31626020c837411ba7aa5342041c14d008e2f8c0d287bb0ef2020c4fe87251d91020e0d2814d0f761ddc28a87791d760684a2e8075008e2f8c0a980671f860a3401193d52a861a340dd86a30d5e2d8c08d80d50105054e0d2814d0f761de40d0945d008e2f8c989815313d23b24101872482a71eec98987770a2a4a6ca2e8ebb02a654a408681930c6a2d8c0f0881d07410696589804717c61d545e8415380da4a6c0a981d30325046e5a48047005e1eec08d8779034a3f0ca90929b013202041a341a1803a2f1c0238be31a660b7a0b8d1470d9d05be5e38047247901d603a814d802e04de5e380dd808e2f8c06bc7591a662f7a062c21b1cad01d603a950523a21ce420d851b25a901d641b804717c601d4062826280eb037406b939301da01d4a818cda81eb48ec5e340ef845a2f42074c293076903761ef85e481af1474a2e93a327250316062801d2ca2399403a92d50a2a106ca9740c59a662f1a058c0171a15027e6998262812f17ec677407d80da48e467640499b12275a023c07d008e012449f80e916c22f9404b83cf013e2e2c3f286bf1abe2eb45ec913f13de20541358d8917a2082438286f3178d027e024809f17be22dc125409780fa01240238607165e0e1440a882d1eae2f444448da0809301f406280f5018a011c0248bd9111a02c406b8d5f17ca1f9440a826b01de3912024c0c501ae2f94058807d0d7e2e2c5bb8047012e31dc2f88af5173a20547ab8bd100922cbc25b8bad01923694615913c81af011c43f895c818b2f1c35d8b76816320545e8957b013f011c2fe8889012f03144164075a3a21902023c81500ea011c5ef8bd1012e2f1c45b962e812f2f440238cd080eb205c40a8bd100fa025c5dd80750fca2eb45c5804717b22f7c5ce824d16ee01340748be51abe590c0778f870e46262c25191612aee3b1204bc81515ea205c03e87e51e9e2eec17e804717b22f7c1268b7701d22f9409b8bc701de335c430404780ea2eec03e819f2436011c5c587e504b20da404b85d109f62cba04bc04700ea01f43f28369175a067c12c86311716486c5b08be50fc62eec5228a8f15a6043c0588b2f102e3d3c04f8c7d122e025a058c04700ea01f40cf82591abe486c5b08be51b02205c04fc9f9135a27d44c1810f00ea01f402387e5175a2e2c0cf8be517762e7498a8e15090615cc75e80b116ed011e5ec807d00ea486c5b0819f17ca2eec023809f15ea11cc83f409f808e027c0cf9229175a01f403a921b16c22f945dd8815102e0e3c5ce8f4f0b86171424a854516ee1a1c15e85db14fa0d0c597409f833e2afc914807d00ea486c5b08be5017a027c07180d6813f067c55f922900fa01d490d8b6117ca))) (q (q (ReplayFast.packedGroup 6 0x1dc035805b00820dfc4108083045e207425182c7098612047e9853d042d020e111805b00820b7a03bc05b00820dfc40e8341293e08ac7bc402d87e626c41b4802c80b701041bf8083001a0b5402d83f306e2077202dc12f01060b54006804106fe043c194843109b209342c0882313b2326c66389930286059412d81d70812107c210802300b62ce459d8b370d1e01da02dc03900aa15343f1882313c226b44eb8d31183a274c26c831f1e9a0d3411a925b2496124c1de80fb04da233c4bc82fd00b605d40b842fd80aa00e446788dd104627844d68905019a1b3c44f837684db08e41208b0883af015401c8431021e003412d83b910f21f8c4f089ad13b2264c6638c9b0b02117c22e81c103ae0c1c01187c910ce1a3403b826d0d9e2df45cf8a290fa1059643c800d06fe0f74660841d062a3c7c0eb816500360b1e06a83428287208c4f089ad13b2264c6638c9b001a16042188ce305fa0b1c03b83dd198210740a183af06a2116c0e086cf16fa2e7c86690aa86a30b6441542c780aa208c4ec8cc7001a16044e9832908620b941638a2116f22e345c7889f227e20bc552817911924972163c82313b2331c64d800d0b020ca42188377113e02f4163883f107623241a842c7858e22d217ec05513b2331c64d858113a60e6c18f825b06e60b9406c8a3309a20f243c2837506ee336417e437796f61a3c5be437580aa0dd21b9c0550736096c18f89e1135a275c69889d9198e16044e9826d01b228cc26883c90f0a0dcc1baca2116f20bf602f896505f90dce64d85d51a0201543c2805f12ea259417e8b7c84b72764663858104b60dcc172826c86e728cc41f426d93c226b44eb8d3113b2264c64d858113a62eac5888b9b17120e045dc424d801a0b544e9804106fe13640f1860910f60dcc18a882304da09344ec89d707724a6c66389931a62162c12d91190de20c7c346863d132a20fc5d58b11173629045c487550c4e32740a4846e84db00344d8826d06d2117c29693a712921bf218ac3dd19e10b1e1ee83428543208418a862c81070b1c041859507de4c82041c2c7054204bc04142fd993616bc38a846d0a661242041c82100822ae4041882313b2326c5ec8d6907e60dfc17e8bf91aa10bf631e923d1de22f1a041c82104c62f940418bd8858f0a84097810f10420b1c16a82fd175a0dd42a58ca686eb2214923821280ef2ce459a807716750bf61dc83f3104627646638374858f0a8409782c707de4c8417e42c7854204bc16382fd86fe274c41189d919360ddc6a88bbb05fa2fe21c0c477077a1d544b343779042098a163c60301c60b1ca4f42a1825e010426c838506e20e3c29182a1111e0ddc194843110460e341cd838b12360e021c5cffb16210e0641189d9198e326c914883f10760dec1a8838a86f72c043b38b9686a3015466c837a85430dc41c7858b00d60e140f1812f00820dfc26c8ac50ce60a844d8882307ba0e32150c37f070a0dc41c7858b07220d441c08ac50a76152430481e326021c04035845509ea24544a386c102760a843dd8a79003e48da150c33f05423054262873f040e03521c8c37f07020dc41c7858b03c618243808ac50a920f7422f841b004615bc3fc4371910e0dc21c7c60925364c841c281e3025e13641c791a90a5a527a1c7c37f10460e344c380f4871b27645ce8055198e48a45228bad17ca2e2c5ef8b490c9244fc4648c9d09a21d6418f83c908da47621c2c38500c23dd45f2438ba02e2bfa1c2c07517b10e0630481e30b2215548d4437ba21a49721b8c3f300820dfc0f1837083bb21bc109884d03ba2b541b4412f86ca04ba1bbc0e326420fbc95a437390f6078c45494e886e335e4426836988ca0b0c4d843518c12078c44791a9260a155422f835112924dfc0de86c086bf21ec35386fc86a3164498285550d490c760068b12825f0104097831d16120d2640c8ec8863b1d1c583412f80820c741bf83410686088c11580d5293e3f4c586874d161235ec096812f1a9d0c7618e8337a53601041f88e9b1f1a2c2a18ec04125360c74585432f83c6298218ecb070eb23de458687bb0b1a1e4c22a42df903a3de216ac60301c64c8494d82c78942171215ecfb90e0100e601c8a7b10322a3a007c5ff10da33cc33a92010bde16fc2ed800f07f90ac6187884285170df464a822907e231e201cc03914d6206c547403d98660a6c2014039951e204c543874714ee1d34541828b14de2a3c3aa8a5305622a2c01c82bd0f1e29fa01cc82f0b4200e401e887710f229cc52f91610d1e190c53e898b1bd2295c6638353107e0ee464a42bd85622a2c3a38a770eaa294c3a98a630e9a2a0c547828b14de0af46858a66857b20bc2e587d90c92262c64d8cc71b9a120c395822914ae36046c7800514be293c52d91d7061e107402b87c9064a2aa2158c74714ee1d4c531874d15062a3c435922085170034547426b86423a7a132c5f32231096e59a8b47227e2ce2126c897046728cc4198baa82a310941d883af0422054460c8777109a21a43de82931032214460c806d0a8a085e3918be684230a6c149815b02a2144c036419f8f222214426819f17c6329444287910f7a046e6398776820325dc28340958f062eba048c0f9069e0d4440781a91bad009602a802520f600da02ac0550e2d01ce2f4891080e33294426406f8b7a) (ReplayFast.packedGroup 6 0x1f9673a92a708c20e623ecd2ef094a342c09694090aba2692303c4a50e4e088ca838d0b230a3e642e38f1128120202100d21f0c06013c25295070e4e342c1008fa313fa007c39d91851f32181a39dd2ef094a342c058873b0e8613243f8473b8f9e269439d84f8843b087472f47d18f761ff2394c5bf0b86128432b806c8b7701bc2dd87288f831e047c689f101ca23523dcc5c30b7e0384253953c8f5f2f846f68af2810b33a44119341010a3cea3d6c80b198e264c64f80d889bb330caf042139d220aec33f8bd50f7a45920ebc3e90426075c9c88185040613723c6c38319763b1c2fb80f122aa2e622fed281001a00fc1f48dbf04264a7c0eb93910706252a18ed4dd1345002618e8b028003002400085fc8ef720ec41f8e59056a1d7629984b284830904208834a8eb7278c45c89d7183a104c0cd8438884720dc9148a7510ee1ef4211475796f6197432d8cc7144a2654233883c8e831d7c5d0473f800a0d6c65345f39e061efc3fc435f8be6078c1af46db95e22d145c38ba916560d6454242198d661d0443b84610432003435988770e8211848dd87570f96577c4098bcd0e7e2f3c231835308c246ec3d8918307c20fc459f88011d461b6c5b685c30ed632442458b088eaf21dc4a487e714551d0643b83070fd628aa39fcbbd10ee204c5e68f790ebe01645b646b390ee107c21086b3004611243e4858910011ace20e8b3f063e107c21080230b121f240068ba310662524204887710262f3437f8701087e1cfc91c86770bfe179c85487b11e062bac5c98e6b06ce335221fc41f0842008c21f91bb0d651cfe20f842100461f242c4887712921bfc3768bcf083a2cfc4098bcd001a1cfc5848cbd061e548c592835b19211cfe006841f0842008c2c4887712921bfc3e486ed0e0210744098bcd0e8215241b28b3f179e1a2439f818f164a0d0c22188008e83107c21080230b1221dc4a6473f86523244304876b16d91ce618b90b88e6b16442fd93b51292313c380830d03b62c52395c4a50bf6164438c84ff044e013a38cc5fb2472401238bcbcf1762487475f46f3a4e23bc44148fde8de30e2478b46eda68a3a3a372c30f2a451b66447830f1fb6475a362c1cb1c1d1af63bd85c30d7a171235fc227200d1af62a28687030a31a2154d05918960aa423a45fd8bfa124235dc9f51c9e3bccac24475a0b2336423a8e14814b166c4fa89ef13f2260c4ab89ad0b62189c624919d014a0332354c0c909251a9664a8bf309464a6a170c97f125a3e5a0adc15b0761081617082048d3310441b845e58bca2ed21bbc0c301960dda192c4210649178e66585e28d234a1c66585e305951a2e7bb8b488bc728642f192870f2e3f7c39184a7093e329442a80bf1de20ae474840cf8cea063416480ce8c6f19f4748866b24e2491431b43578cfa3a44335829106ad16362c684fe8ce7094cab787c10ef106b602683830e3206b232fc4c90c9f161c27e46478ed62d9a320c63d1939108e9148c99084618c66e18a2a8c5b27f4725462b839a383a30ec2291fbe2e92306d107163d108e41b9229193228cc212842300461f4c41782c7103221645d48ba30e8e2e8430686118e9a34e2306c78f0eee15743fc41058116021c082460b97aa21bc6438c54827307647c481388c0f31142e346059326262a2fec05f12c917e65b3868f16d117d633e8e91108e589a2f8c0e31d22211c1c192ec8bdf02042e145eb9f122d8a2f2c97d172d0d16071838304520d122adc4a70ab501e603c892b05f509ee161827a8bbf019c11b82bf18f1176e11490068ba344ac394459599421ca22bccb1f23aa2ce22adc7a30e55155e8e693988aab507c5ea454b81da18e2289cbb717322f8c347800d175114267a8961b161d140e1118d2489f7072c0e389c90629082e437841d0415094666b82290f624e4412886fe8203017c080426b84d62e8223cc479174513d65608b8e89cf22f45c944e598b60bf226dc3cd1f99135e33e8e91194a1eb4426437786ee0c52269c371062909ae3a58b0282cf471c0da40cf82ce01b201cc03904d5015602a80ce800700e402a8002898701544c8446780aa119a259c05520b5125602a8f72870f00e402a8386892700e402a8c7c890300e402a89dc872700e402a8392888b015422241c580aa071223bc03900aa1d6a098c055007204c220ac055082911ce01c8db488df00e466944658072136a22dc03900aa3142019c0550065113e02a80392605103e01c80551f05101602a925c87b701541ed440380723eb21ffc03900aa280a1f7c03900aa2a621e1c0550072434a1e0c0550a110e9e02a899a872300e4482438f807201547f6438d807222aa1c5c039114d0e1601c88a0870300e445243778072309a1bac03900aa301a1b9c03900aa234a1b8c0550072233a03cc03900aa01e21b4c0551159017e02a805e86930154463433780aa231218ac05511850bf601c889c85bf015460542d596a6155c5a742c79026011a136c7b1099507260e4883a84b7086c11183491ef109168c7824483bb07745e6424da472209491f4233a4723e4a0eecb4516ba48c458741d787d243941094175863e2d120a1c77f0ace1fc203bc6c5167d016e03b929b0082016c16f8fd30285059611988b48287016c020807705be207419b8767025f1d545e5408390f22b8203bc37f0682)) (q (ReplayFast.packedGroup 6 0x1d046118ba48cf706f402889490859122e2458bac8cf32c7c03c8b388c8f2e9c1638ba90e9a40a2245c9490faa2e92028c05107eb0fd45d3446982222e9a05fd4ef017d117e3b38b0280a3014422f87e90c8e2eac245863d0cf21444234467980a22eb43e589488c8f1fa43f5888f0f4e3414652867b03c2118443286fe89170d3c1a8845f0f020b1c6018ba888bf117c5b38c63160601441638ba90eaa2e8c3e18bac88bf2e9402882c717521eec229c753174501461fa8ba708a62e943c78050888716443fc405180a20fd45d3844308a61b64581888f058e2ea43fc85910c8d114e2298ba088ab223c43394f51455114e1fa8ba7058e2ea43af876116ce455c581444388be2c7c2218bab07ea2e9c229858f24e62ce400289d90b222d9c02882c717521dac581848b1c622b92229c3b908a61e041fa8ba708862eac1a78351058e27c45d4445387ea2e9c44787f8888701441fa8ba708a6223c22a84431fba1b843fa8460888711541fa8ba7111e110a22ac3f5174e32942c787a708a9114e44786ed194a19e42c787a70dfe114c3ff46ed911e1bb47ee8d050fea3ae2376c88f0dda214c2888d0487eb0fd45d64211876207fe14c82930422008c287920903fd1d6e0888ba30eca0eac0428b668087150c02142e186a20b8239fc55d0e4f4644391441f9b862e921fac7e30de901461638ba908be2c7c1ad8051175909a620c826880a30144210841f004621ec1fa88010deb0b1c5d48ba708931d3433643f5858e2ea42c4858506cb0d945d3405187ea28dc1638ba900a211245d382dd08be2c7c5d5876516ce1614011841b0e7e2ce2224c2c717520c3c2c8864716050fd602882c717520fd4187859104890fd616383ab175101461638ba907ea0eac0288a37175501461fa8ba708be2c7c1638ba9175a107459c8051194d0fd61fa82dd12922eb2221c6ed0dea214a1fac30f16061124221844b08be2c7c38086ff07ea2eac3938bac8e771e043fc47278812107459c8317000a24ec62d866c8dcf1b9c5c6445f858e2ea422f8b030d4a099a373cae514e23bba352c8191759117e5d6845f0cdb20645d1445f88be2e9c4478bad00b22d9c32bc2c70ea62ea2303c747174518061638ba90ed61d543b08b67174602145d0445d861e0df422e449b8f120cda234cf031749117e3f182c717520eac1638ba90ece1d945818b6708670df4352442385162c0a200c49b0bdd0d963b28b6686a30b1c5d4835106ca2c0a1a8c2c706a22ea42118ba106c20d9c2008b5115ca2d9c11482c717521d943f68ba688470d441638ba90ebe2d9c200c2c717520d841b38b5100822b921c9c041035b180c0d6954886a30b1c5d4835b163d0bee1878ae285a3206c5d6425790d61e846df91b50a8a49c20f8c0fb078105ce209837482230b1c3a68ba8806705e4019407988160b1c5d4835113b224bc6ca8209000a2eac03c839b02221ad41008fdf174104461dd82c717520db41a889e3117210e418c89d9125e0ccc0b991391b2a25141d18e2126b901e65d383bb06320e6c1638ba906da07c4205835113b2275c4f180790eb624bc60e88b91b2a0ccc73f8dbd227210dc16882570146044417d4351858e35345d441f1858e2ea41b68823225e278a03ccb3913b2278c45c89d7183a24bc1dd82c717520db418c87e303e22eb440c835117462e7c205875b04821d5434a913900f210da1a8cb3913b200141a88baa83e32ce44ec8005175607c45cf8bad06a3220c44d8ba483e32ce40f882c717520db42e58823058e2ea459c83bb06da0c643f189d913ae278c4978c1d117236541998fbf081639fc6de9139086e410412b82d101460bee07f82fb125223aa0f8c2c717520eec194840b063e0d8421887e3144a2e346a6840113b2275c4f1892f183a34c445c8d95066639fc89c84370412403411a81f104ae0b441778b0305f60e4c0db89230e5a11cc23c434f884628ca17cc70d07010b86163882317510a763a38ba084cf1d545d1425d8cb60db464e88230a664c744ec4243886605c2100c2c70eb22ea20d4c2c70ece2ea206ccbd1001a2e8a058cba1001a2f1a046c08509b22e2c40e8ab915ea2e7407c8b2f0192011c5f1831723f61cb41708c1d1a621bdc1a7873919ce15642eb81a906e6244c4b484bf001611a4121825d0dcd021668584a50f024b9c90f86010c0602145f992650fde1e5c0588f8d04ce195c3b480d908122064914808c81b3099c68580850fde3e3406c878f0f321e5c2528bf3243e180c30092ef25ce1c9c3c0881911220802133cd0b0fde1e3c25294090ede099a100c0b12452080493286570ed2062c046829d238643aa133c085094a1c9c26287d904ce1d0a14ec45f04de1182100c18503021da2046c63d0cda02343d7883b13ea24f437b40d9831a46ec3b44085a43e180c97784a50e4e342c10088710f621e3c04282230406206499380d90b8e46ec87240d9a06a0be41da40859a1608043c787b110e21e8490f86030c021e042528fa301ca529c2e3863d2376061440c8efb17c602144fa80d917c9080640c921f1a16080466684a52a0e3a442e387ab0c064bbc39380e513fa0be481a83b526b5080690f8603009e1f6430092ef25ce1294a8387271a160804111860710321cf43cc889101ca171c8dd818b030a0d0c5b187e50e760d441cc829d0215) (ReplayFast.packedGroup 6 0x2ce45d68ba51166070e3de886b0f2236fc93883ed18e62a220abc7370bad02de1638ba9175a0e9c336801b16a202dc5b382e113b2331c6088781058e2ea43a381c2816f20dc1638ba90006006c5a885812249006e00d86a51745006e00d8bab016e11a41f18c89174902de1638ba9016e0a7208ec86f0f2e321c6528c730946174205bc01b1756195c5b380b71749044643784d700ab21bc647401b823a2c7c00d8b39000a2764170401b975a0b1c00183511752047458f8431173e289440d8b8d104627644eb89e1198e307447989ad062e08044038ef70222015400d810f0c7a20ec41f86cf0d960f540cd852f092904462d285a30d2a1a5c2e682df1c85006e10082c717520d4440d882313c223cc4eb811d163e015400d8ba480ab2e342d285a31a6230740018b9f144a2b943738e391182015411d823f05be11cc9609030803704445d387bd0dc6055c5bd801b058e2ea4108875316cd080608882c717520d445d3881b1046275c6988b8d083a055c5bd872d040218f45d2801b09e61ef434684790baa1b8c53882118c06024a100c2c717520d440888ba710462764663841d02ae2dec100883b107e1e041dc8ba500361ef43bb8211075d0806163800317520d440888ba71036208c4eb8d31171a10740ab8b7b106e1cb464c801b09e61a340828dd708f2094c572805703e1055e0888ba7058e000c1a888371752047458f8431173e2894411865313b2275c4f08c9b198e24bc3588d31135a0804133825b100e48a464c81570b62206c20e84f307fe2e343468331077a1b3c1ea849484b7099c1638ba900062e7c08e8b1f06a2208c4ec8c9b0ca6331c10085ab144a20fc1ea825b05a2274a133c2c717520d440018b9f104627844d689d9198e326c3298111174e20dc133883b0a660b4497b4267900e48a464c85af083a13cc346853084b7326c4ca85b10e1a1c2c1bb420190120cac41f41c39a162e8208ec6a50239050e1ee834706860df4117411d97460b1c5d488b3058e2ea45d187470eaa108c5d0411587e6322207bc0bd01c6568c57240438cfe18da01dc2c717521d6c5d3401b975a00ec50c8b510036010c59c8079163e216422c404390b2343201dcbad00361a945d182c717520d44411803b13ae30744ec892f17560d441638ba9081220240b2841d16a21d541a58b03046a5554104821b0c1900ee5d589d9198e2eb400d8037174200ec59c829b266a10743e98b5118ea31ec3bc853d00da1e04133883d18220ee49098b1e8077275c60e89d906a20b1c5d48bad003610243528ba300760c7c58f8755069a088c581881b1c8e29c201bc2c717521a94303401b8d4a2e8c1638ba9053a00dc3528ba3003603dc59c8115008504663cb8118822b0b1c5d4807916a213cc45940f780361a945d182c717523d0c3de88b280371a9400f80f716723d0c75b94450306006c7c680bf27b6129c82840f78d4a03dc5d581f7022a04661ab822329ee129c809411581ee2eac58f80790bc62d4207bc2c717520d44653800500872c7c3528ba3058e2ea430087470bba2c0c9328ba0806f00dc001885f05a21ae201bc6a51746007c0018f430286080c01b82d10d72215c08a80f70eee159c28f80430ff104561638ba901fb22cc5d1403796722eb442b8a1908b200dc5a840f78f022ce41638ba9175605941a889f11b920ee41df8b1f06822d443e0837d04d503061498e8e8123070c07b811480072eb41638ba90892000a01bc079163d000e5d38003163e2eb401b8b6700a30b1c1668ba8806f2eb46bc8bab069e21dc1638ba900a22d441b08201104627646638c9b0b5603f42c882d1171a047440c8ba3006e18f42968c9d1b8a20fc41d8483017a0ee43c08343068e096c0488d53073209bc62340918b221ba40c5827300da3f4c117403789b20b1c5d4805116a20d84100882313c223cc4eb8d31183a03f43618a250df21bfc30481c115ca290c8b58ddd018237a42ac811909761cdc88b832100720e144d088bf0d3600dc11d8090800701445a88ba700f22ce400191b91755000e5d3834f00a22d441e78317058e2ea41b082010b56208c89289f113b2197432d892f1baa38242d682b300061d5a100c2c7175208045b383a7975a0b3640c845284032dec1008ba302222e9c5d680fd058e2ea443b8c4f140e0a72049c0930e51099e3eb818d01ca153c33c4201858e2ea45bd80851742041c5bd80fd0b222eb443b87c30ff2313c161880083e3180458141bd84022e9a0bdc0930bdd03f65d6805116a20b1c5d4836110460b1c5d481bd163e01445a8836107ea1b0c51289d913ae331c4978d3103e22eac1a780fd220e37548928c1102f614d415983a683e319ec5c681f116ce1a340288819174611e4a9886e115c907c61638ba912920fd443b8266837b0b1c5d4805116a20d841fa8949037a122c6bc8bab069e07c4093c127104507c64a481bd0916107c59c40fd858e01441fa834f17522d441b08949059a19ec5c6868d144a2fd42b5909d01fa20645d18445064207c2093c9e31172275c60e89d9128a102c09340cfa40249e42fd80cf210519ee3538bac8c8f1fec36f87fc824f0c7c1df8e7f1e8a0e8c11a8126837b06f433d808b0db2218c32386c08dc3003c4e946d98cf60b1c5d48bad10ba1b645b382678b2239dc40c826716051b661638ba90cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x343b8804705be01d4a0842df801a011c06d83dd05a30d845b04273801a036c1398775076e219431a82cd801a0682156c01d013d09ce31d82c7001a036c15688070ade31c42a5863d2726495c43283b707620a643578be307422d8c05e827300ea2e2c7978b61113e03541bc8af4855b0a4c1da82c90ef90a960af81590a3a04f4ac593e100da142c011429d858e2922139c2c717122f845cd80bd1b8a326c4ec8807113e09cc06a87ae84e70b1ca618be084df208c023426b87d227fa12dc31f131a36f212bc3f3047716f442742359956214a101c4b70b42374a100c00d000507e67b78b5483e3080c45741d7862e11ba0decb4f1c022b720bec63f1765041e5a6863f16a503f62df8a3f0a9214ec3bb40f782162d8a05bd1cd0951024e22d8355087a0bcc1e584d281231c745a24047808e2f8a03cce9101250146104901280770db4882401b975a000e00d8b5100062c7c03c8b3900a22eac5d281c30de900de6f982571d69000e1638ba901222c0c8158bad007601445d58037000621ac913928103ae1ad2048c091175a01445d5832900362d44204840b0822104c2bc8b3907d22e9459c8051175600dc0a88299106a2ad42a6837481230b1c5d4801b16a2000c5cf8bf513c622e44eb8c1d06c22eb405b8051175600dc404834d01e202441dc83e908721ad40e081cd244e2b9443583831d8e0d92048cbad00a22eac07b8091174200dc35a922710d606f207bc2c7175200ec5bd801b16a2000c5cf8bf513c622e44ec8c9b06c202dc0288bab065200dc4038a250736450c9a6822915ca2e840e68f69087210ec15683db02f205f444f40b7975a03dc01b801b00a22eac05e80b70c7a0b1c5d4803b16f6201c5a88bf513b2326c2d9848301fa2e840f8884f10d6041a0f8c3e905ea1e7435a40f780762dec01b80bd058e2ea40018b9f100e006c5a88bf513b2326c2d98051175602dc31e848301fa2e842468b6713c622e44eb8c1d06c2345c4288b3907720cec6508e7f081603dc11a8439086e0734177914915c903f607e8d1710a21ad4650901281fb33343cb87ab03021ad4a84885919b903de1638ba9017a02dc31e805117562c0c07b884f10d640aa07bc2c71752006c5a88bf513c622e40288bab006e0ee41f48b390d6a282c913886b174d02de1638ba900762dec01b880700362d441b0889e80770b1c5d4801b16a202dc0718ae506f2208c4f088f3040200ec40d8a70807702dc0288bab00763a4401b868b17b201fc1498b16816f01445d5803b1d2216f45d08037058e2ea405b868b228608947af40b7858e2ea40288bab007616f411d403b80a22eac01b80b71a2e1a2c946803a816f00ec0288bab251a3b7a037c5c700de129c39094f680a302dc5d18051163e00dc53a82c7175203f43aa874701ee2c0a07ec2c7175202dc07e41a9866e47d207bcd2d174102de01b8837103248a2028c037106e48a440c8003106e01442c0863d006e006c5a883cf06a220241638ba9104627644978333017a2e8c1638ba90ea61d1c5b387691741014607b80b716ce00dc41b8051245103de01b82c7175220dc9148a750f9a1ef407e40b780362d441e7803706a20b1c5d48003173e3a4c41189d9198e45cc1598781101224bc19989e31172275c60e8c9b106e48a45198a25016e03dc204842525ba136c21b8f31156a071c76b919f007e15340fc838f06e23dfa07bc037106e48a407b881b171903de01b8a751466006c5a882c71752000c5cf83511046276466391730f02483c19487790eee07fc1e78e93056620244f089ad13ae34c460e8209106e48a44038a252a6620648748ba302d6090407b869506e20c5412e878916f6401c5d040f78d96174c2a88480816f00dc53a91031465029e3c78d0b01471ddc7c587f8807f029c7f7403781ee028c01f8bab06a200dc5d080b7163e0b1c5d48003173e006c5a8811f15ca0d140f8411f93b6359a07bc0a3016e2c7c5d6801b16a2000c5cf881b171a0b844f088f301ee02dc58f8037174200fc5d580a316720b844ec8cc7023e0ee48e6883f094e36e208fc347045207c2051c03f17560d441638ba9016e2c7c01b8ba1175a000c00d8b51144a2dec2c0882313b2275c64d8cc7183a34c472c883f10760ee41e8811f017a0d0c1a382290732043c12d85af0a660c541a488df019a029c051881b078615645c6411f858e2ea41a88003173e208c4ec8c9b1036047a01fc0b7163e00dc5d0803f1672024417a852307720b1c5d48003173e006c5a88a2506c22fd418f840b13b2275c4f18945183a22e46de83a3074a10e421b82a5015613ea048cbad1be62e9c0d4861d160500fe5d680b7163e00dc5d0803f10d62e9c16383e917520244572883908bd02461638ba90006006c01b8ba1016e2c7c1f489ff16f62d445cf8bf513c622e45f58bad007e21ac5d3839b106e289408781cd04d60244156843b08120ec4b3991431c3a0d0a135c01b16a2000c5cf81cd021e0b1c5d48bf513c622e45f584391f3a102458183b1045252a2048c0910caa19441ed409197ea278c45c81cd05e627844d688f313b2326c36987dd0aee15ec1ed81790b6a3944048846d1aaa0dd2133c86b0bf9096e40d89d284a7038c9a6423ba51a0eaa100c01b16a2000c5cf80bd01c6456457240b7975a19b405b8bab00362d441638ba900f2) (q (ReplayFast.packedGroup 6 0x49a053c877113500c616380310812005443b881b001a000c00b80a710321fdc4318bcd14622f3c5c98b570b120d8405f80fd13b2278489180f7198e23cc18b8323107a20ec59283d10c7a1144324864d28460da437f8aeb11c2070406840fd858e2d5c5fa8bcc81ef0b1c5e68361179e005c4ec89d7198e3074608883b18be2c9431e94c708a102fe3de8877014e1fdc2c4873a814f00c400a881916ae0b1c00680030062206c00a935710322e4c2d08b3f063e2f3401e8bbd179e28c400b8409077e0d840538023032a2fd44f889d913ae05dc3c58789183a34c44ca87070e1211da053c2c7006220645e68361167e2f3c1df82c700622f345e7801712b64cc2018c2c7002a21dc40d803d001a000c39680310fee226c00b80610b2202fc0ba8b9916ba2d145e185a10e0a26540ee893b1b66029c57840bf8f7a00f443b801500621fdc44d80610b221d1c3fc8801178a2cf45aa878105de0d8461440a7809a18248ee4083858e4a441308b5c80b30b1c02c8b6b1785016616387050e8e05d45cc91ef15e100c616380150f7a21dc40d803d01121aac2c495ab00621be437f80590106079430a91eb00d2171c91f825f104d020e3de88770d560054ad581df024604ac5468f03151201d428c8b6280b30224304810b03ca539c8f5817f16c61464260857080631ef400a88770d5656ac37191b90b12022440d803d247200c40c7818b030a06442a780590ae201846a984c101ed0186aad806080b316243558877002a56ac8dc87bd0dc648e4018818503220ed43b987f880631ef400686890a762a2200ac877103200c4359842110c6005404180bf00b24a1439a40598062218c40c86b3010653ac02c841d081200f47ba801710362ae47bc80a6817f162428885f2814f0b1c0ba8b99161e2f0c57883631ab5020e02c8819007a3572030c2c7014e2dca02cc2c70062206435980150b1221dc431881b00b20c3c5668f030f2a07842888701087e48e4372861480630b1c01e88770f7a206440d84f301b628ac76c86ab0d5a0c1c041846100c23d2c3bf8777151210ac14b91bb07e2460c0c18231006202fc1cb8059261902fe19792b5095d00c61638031072e0cbc6ae40a78e922f0a018c8770712016408584d50061018643b87bd145613cc76c8083060e118435580db007a3dd440c800d2322029c78187930ee646ec10c83f12306147ca5b85c7003e093c1c480592ab60182053c30710ee1fea030c2c70db62f8201ec03d10ee1ef43c78777001a1fe42c4919100c2308c01184252b95018601e87bd0f1e01843bb800d01b6049201ec1a100c20a643de878f0eee00f421280230aba21643fc403da0a2068407e80a70386005c03087bd0f1e483c3bb81ff02ca206c006800328f214e405f94ab0762034c40c83b916c62fa441180f113b2275c6638d31007a20fc09e8bb8807b06840e18165103600340018581157a00f47a9868f0bf21d4c5d840fd80c21ef43c7920f0eee07fc006841d10f2475c66084f329121c6a053c1a10386005c0b2881b0f7a1e3c3bb85010e22003400187e32522029c55c8581268227644f08c9b198e264c479862314120b947ad82d50ef616ba053c2c700c21ef43c781a1241e1ddc0ff81c31036003468580a70c2e216407e83b10d7a14e48e641258f1e04920d0c7bd0f1e1ddc030800d024b1c94092905082cb0b1c51e87bd0f1e1ddc2808711001a1f8c0d0803d0bc22e1c40d81bb02ca0a2400b8be1013e21e44cb899916ba260c4fc877b25ed06ee3de878f0eee003439f41a18f7a1e3c3bb8f8b02ca206c1638b730a0200340018b990a26168440c8bcd1b0e181404f41658f1e1ef443587f8813f0b1c006800317321684289801717c23d2431140618f1e4e7a01ec78f1a15005e00b80611931005e1638017003620bc914803d0f9a2f3c5f087bd0c2101d63bc81ff0eed00f61638017003620bc9148075178a00f45f04075802e48a440d82c7002e006c41781a116be2f84914816506c201d43bc809f0eee07fc1498b9b0376120c8c8847d0a72022405f827310320ec48e18bcf031a2d8c078810b0ea62dd4108839d193a186c84e4273802e01d43bb81bb23221574163801b105e2f84914881910b22f3c3fc861083ef034c5b141bb80ea1c8a0d0c1a1058e005c00d882f2452059420e8be1103213cc3088bce8343005c03a87770ace1c9a03ac0172452006c4178074827b45545cd40db90ee18c206bc879083a0f84187845527de0ec204fc017003620bc0b29229241e01d603a881903ed01d600b801b105e2f141638017003620bc5f09229007b20649e7401d90ee1bfa00bc00d01b6005c0af803d01da0a6c00e877f1a26483c61e851b04d210b200ec00d01b6005c0af87bf1a72186401e80ed003a02c43ac8046803b057c0ac801d027a54648a7806d00463ec4548403d801a036c00b8619054a03740584017801a005c023851d055a18e200bc00d01b6005c0d08cda802f0b1c139800d01b61dc403a801707ca47341f38515007a152c8dd93930a8222543fc8262802f003406d8273008e035c9078017013d035e00680db04e61dc403a86d705be0b3450d855f001a2cbc5b080470772186440482e100da06345b180f10376008c14c83b70812367c49d892f0662082406b857d01610b8614982c90ef101d6006807485bf) (ReplayFast.packedGroup 6 0x2fc4052428988f62742139c499216d098e319801a84c318ec00d425f81fa00c4127c74f01ad07de3fe87f9060e03da081c10303ed08c616384dc84270b1c1094219858e155210bc2c7141908461638508841f0b1c36341ff858e144a0f2c2c70c15077616393e4839b0b1c25541c3858e098a0ddc2c7098506de163821683530b1c46c41a3858e06da017c2c7005d068616382ca832b0b1cb084181858e52020bbc2c7272d05d61638e0482cb0b1c1cc4143858e224a09ec2c7161d04ae1638bb6824f0b1c5ae4123858e2262085c2c70c250406163839481fb0b1c5ed40f7858e225206dc2c717c1035e1638b72817f0b1c30b40af858e2e62052c2c7165501861638af0807b0b1c40f4031858e2f32009c2c7178500361638be680070b1c3f1800d000600f401880db002e018440c881b0026160455c80af014a28f45db8be117862f345cc8513170e03dc6e781650286120c06b8dcc814b2ae40068581002e000c3f180bf014a4f4205fca2d0e8e28c2052c2ed131e02fc8928cfb092626a44ec86cf0d96208c21a883f13ea27bc052898312ae237497b862312e214c42358cfe81ef0b1c55c800d0b02005c00187e3147a2edc5f08bc3179a2e642898b87028605946e78b7301ae4bdc24480f7135626a469a8cc7132632147f28101013d03de1638a3d0d9631242b98af1092601344c584b109f1035e4bf8c9b130634c44d489f5190a1b2c7f281a8815f0b1c7b240a78c4618a40d180ae8027206440d80a701b600c4030803d0f7a003400180d70eee140400980f727a2190c08540f7802e003400180fd0e8e2ec45c9868f01ed03f600680031ef62e4407bc5a10256188a009c2c70eee1464280801f002e00345f0809f02463d244cc80750fee27e400940d7858e206406d803100c2005c01e800d02ea035c7bc8be117862c3c5958f4919d5035e0ba800d000600f401880db00c2206440d813d01ae03dc2e78127030103de1638431002e2edc5f0851329022bc47a4862a81af0b1c12a8175001a000c01e803101b6018440c8431002e1f8c06b8bb717c22f0ca408f49107e27ec45c80fc81af05d40068003007a00c406d80611032206c09e87e302ee275c69880d7157a16840ca812717720b9407b4127801a049a0cacb2d0c862c820bbc8230e8e0db459140d782ea0034001803d0062036c0308819103604f405387bd01ae0134301877702ee14e42c641778a3e483432740d7802e035c8928b1d1642458c58c4175801a000c01e803101b6018440c881b027a05d40bb81950726556a0cac00d000600c406d803d00c2206c40c813d02ea05dc0c081270b9d060660682d70d1e33ec0bfc74715d105de1638017176e2f845cc8f4902ee349c5784177858e2edc1c9825316e60ee476e916282eb0b1c0068003027a3de47088bc282cb0f4c36241438f124aec29b89a9096904f6163801717622f345e78b930c861a3c8928cfb164a2bac7bc82c7179a0e4ca5e412ba316265a093c747149504965d88bcf0c86547a07ec2c70862520441f89f512622cac5e68705147a283418b8e091212083c10a80fd0806072c1694123858e00345f08b451e92027c26f89168237168470140a7814e00c43c080db00c200f4006800310324f4400b8bf513b2331c41d8ebf0217301452540d786de2dd2053c2c7007a2f0c08580a70e0a035a085c00d0006168473640fd858e169c2d4859b101e28f4218948116562834675910708de083c10a81cd08060b4a053c81b058e036c5f0803d0f0200c400b800d1e92380c0018bb71d7e2e644fc89ad13ea34d45e18f031c020c5c5788b2b01be029c06bc8191799029e1638b99176e380457885131b0e2dcc3a58b0f21c21e32030c2c7007a036c00b80310f7a0034001806116ba2f845e1881b10322e645e685a10e0a029c3c08f0301fa035c70840fd858e3d240ba8e02814f03f4163803d01b601845e18b5d10322f34382800d0006206c5cc85a10062144c3de8be11e92005c0538b2b0eee0c5c28089591332188a07ec2c7007a036c0308bc310322f34382800d0006206c5cc85a10f7a005c018817512b2266481b809e81b71ef443587911b7e036c08d8ca481b721ac50f80db03861ef40c883fd0576459206dc79110d61ef4426811b05e901de3a38b5680c301dc03040d18ebe2d2a03bc0db00ee00f401887e31036206420e80a709e61a34068918716450346006800301a203de656801701ee2f3c5de8b9306b60c5c41189d913ae33a4663899521864aec60e8d311c9e340c3838789077a11da07bccad002e1d1c5e28b9114964e9441189d913ae27846748cc713264aec69889ad1c9e340c31185291b0e32140d486ca81b700f40188baf10323012053c7bd0dc610747a1803d1982050c03a81811e0501de01e80311032263c0308819007a01dc40c881b007a003400180a701a3168422b40a7903200c440d803d001a000c9e880a7017f3dec347926c814f20643de8879007a005c00680030c86029c4d48f790d960c3c96740a79326189c66387ad19260e7c4ca4061807a4c8c40c8b568063034416387bd007a21dc40d8015014e00c406d8819017e28ac00b800d00062e645e185a10e0a018447881dc81a31ef401e8015014e00c406d8819017e21dc5158f79060a3a84aad40bf858e21dc5158017179a2f3c5ab8b3f06c2))) (q (q (ReplayFast.packedGroup 6 0x30740e241c196de1d945e941b9a0da06ce40e800c832b039466b8bf3094e127c0368081048e09ea0c7c39d0ef902e61ee80b922d209a40d940ed82b2047454680ec82c3271c3bb403584e600d208ec3a10eed046e442844126fe10bc429859325b100d60f48047103604741a98217042212ac18181e9008e00d404f812b0402036c1668649002e03f40528d2f021e10c405781ff01ce44f4196883f1c1e331c0e0898b03f9039e4bf8c9b130634c44d486ba813f080402681e30c1221ec65d809f027e47840c7842d0d5a162c88c409f8c12078c65d819506bd00d60f48047060612ac10882170c06487c01a887b103606e201ac1e9008e080408e80db025603f4052831701ce0b4c3c1803513de255c04f881d0729027e10080db0256190c00b811b013e0f1c382850102c200c20cac18f0329047610b811d194a07a40f282ca832b17dc0268cfd0329047610b811d10de0b2a08ec11d10320b2a08ec06903d2085c18180fd006208641c082cb023a1d141694381842e0f8c780435b85264e8c13483f128e50d6629f872286470a646174303859620640f4825e85df100c84a838085070a0ca18826285d3078c157826905d20f7caf242e983c6122c15b839d24e6034c03642b7a7c2008c1ea8262855f0e9c21e84c081731f3c05c40b583c6182405a42858eee1b8c1ce806c850737f473c848c80af015c8eb40e781ce09ce17482ca8237046c0574265861e341444284ca843b000c1e341fd8b4218fc7e085b101e20aba073c1fd01ce0b2c07e82d310321d1401841fd81ce4a3a069c1590a9e064c06983a10035039e07381e986b606ee2298b2e816b013465d8f2b043a02d4262827283670adc01140e781ce0b2a0cac5f71e55039e10b80e70f420fda073c21703660654108835301ce0c3c3d1887903d1039e3c080fd06a6085c10881b3014a0d64030819501ce04ac40d80db04023afc4fc89ad13ea34d44c18643002e02941ac8061062e1c4405791090b42035c70191f9071e0b32073c1e310f6118c1918303004625242ba86ff0a86039a0d9c7810422085c2a684c305960804229835b062e0d6403083f7002e036c0d986ab03c621ec22880d705de2d94166859b0c92131c4338409083a02441e2884113ea27bc4c18943074a0e8c0a481470506134c13280af1b8a16bc7118909090a07f41a882850375134e2c1855d0efe1ed2263c6ab0fa6158ca2c86fe85df0c2416495228367114c1ad80db002e03f4100812b1d7e27e44d681b30c86035c8848e6c8367114c1ad835900c20c5c10b82010e2208448fc82cd103218fc2cd804d1d7e27e44d689f7138a27d469a8983011600c40d98e0305de0e3c39780af0ae6131c2fb84fc87ef33341fb81e4899b1d3c01844cb87ee1bc2261c78f0431130624584bf874e12d61e9826284671334070823285d3000c10c42e3873a098a09fc13f05c61bf205cc3a70eed015e02b830f05d206cc3e280b88963056400d44af8ea21d3409e44aba3f602941ac8060895312a40428bc8895313bc1e3449584d20ec20aec15d17bd1236076841e85bb0b74175864689170ef41e1806c890313f42b691dc88ff057c1ea841e88fb16241e986fe856f057c1d841b5856e0c040da447ba8ce008a23cc88f061e076c68389cc88ef11fc829447592ae24b2101c1ff01ae080c05744739a160c3c439872288df0d0c1a3822902c911a666282131be50a263e38249060a1d0c3fe82890e4508de1858236889702144388dfd24e61c94234841b083223ec90c8cb1256e3a5c22587f888d31c947768dfd0c5a0ec40aa84ca88cf18f42d7443587ea119a1a0c343068259cc1da436b8bd2129483595dd147616f41b5806b0869119e1ed806c876b0ed49cc81f088cb072c0e384d288bf21dc515445b8e3e408c5864457897e0334471896a838b1a3c0e2445588920a5a0a0c45502821ec468544558e561c643d2900688a702942248b290e9a206459244518b0a182488c444980062c9a0d2ce2707c60692222c59b21ce44fa1aec36106ba04f221fc1df07861bea1c7c68f071d029e40780a680eb483c03a4393818a0e4a19dc86f067510f6033958a8877186436044358c321a1a216c6190d1110ae30c868282d318640b444238c32147a210c6190d71006e31c801a883f18d400d40ed81da006a086c10d00350ffe28b801a87fb19a400d43f58ce2006a1f8c62f003505660ac801a82bf057c00d43ed8cd6006a1edc66f00350f56351801a87a71a7c00d43d18d3a006a1e1c66700350efe332801a877b198c00d43ab8cc2006a1d3c51b00350e8628e801a873b145400d4399906e005c41f4397906e005c6c043958fc600321c7c63f08e90e1e0138386815b20bc0564131826242fa053c809014d0dee40684e48373180c0dc4379905e21221bbc64915b10dbe4178d0280f7005c03d436d9106307a1b2c2c92c950d8eae880ae80fb17ec03e406f8b7a01ba1aac52b0afd0d46013837684fb09f468c434f89da0242015c02b08c900a6014846686770fcc3074323a37635120a0c60302810116443804486432fec07e42f38cfa42d2172c37b015d0ace159868485c31e6c9db402f800600ba0f3c1e71e250a5614a812a85bf30fc09542d7ac0a0f1a169d3a500250b367568f1285974d4402342c7a04a04aa156cec9008d0a966568d2e852f) (ReplayFast.packedGroup 6 0x10c0ba83c68087003c067801f08d2206412f401f808e003e0678043001e02a4042801f17ed02a6021800f1696033c054876516b502a643587a10305003e02180cf001e1294042801f0266033c021800f0952007e6628df30f423a441629006801f003c0c49412801f05240078043000602dc00f84530402085c2d58a3916860c641dd882313b2275c4f1892f183a22e4199833110322f2c0ee80a8801f0624a098043001e033c5e98cc51be61e842fa41899032010a0a4c0cf0086003c5b481490eca2ed4435818390e229b20a4c00f16d2033c3d08765176902de02180cf016e052493581748293033c021926b095202de0678043016e010c93581c0816f0b9c05b85611d2102de3cb80b710a1010e0218b6081e32cfc3a98b328087033c07887a11a16010c090cb770ea62f42021c01f042e033c0788af70412048402187311691010e06787a11bfa2bdc4388085003e49c44288e9100863c8415f82b9103a18b413e8e970d9a0192090c01f165d03c600781cc819f033c0c18031003e01f42298127029202440078013046204f4006801f006a004c382845301220c64093820110d635f410989551a0a398c0c4881b106602bc0ea82030b420484078825a828b103484540cf80fa060c0f680ce815302a489c803f06f502a61dd8319106624bc4a284eb132a3654199935d074616a431081450c3e07cc67d838b11c202a20f6c0030019075e1c6870e8397159421140cf803e003c0a4807d177e114c10085ab042e208c71380cf17662d642d385a913b224bc64689e311722d04b0783bb09b63cc40eb40cf904627644978c8d13c622e44a286b5176626543838b4116b2583c1dd84db1e62033a0dcc6cf0d96165c2bd8464836f085c41189d91cd63d720c1c81900f9052603e926b18ad03b60e586451a79033e9ae814903ad01e61ce801b00b303b40af87be801f01e440d80591396003c1e38079103601648dc801f0cea331401a882313ae30747da87471032139a02cc079019e01e4436867522ea4804100801f006a060c09380af0b420f1c40c8c190f2e30dc3ce8031031202446a18833081617fc02c41838cea01e48ba88cd030506364198896830701e4007801f00f219d443680351046275c60e81a124de389c5a0942f2c0d04660188751027901e603c8caf00f901e603c89cb17b101e603c85ff0cea1ee40d040798cea04642fd80791106164486787030312429a03cc047023219d40dc811917b201e40bac085094a04ce3cb81b680f3007c9a089d7183a2f6408c85fb0cea01e409987591f6901e62e1903502ea06341f58c4500f105d6ab2854f00ce01e208cc0e3237205d408c804682eb179c1b64119a1d6007c01a882313ae307437b40e389ee011a05bd0b124e101be0c6818302d2171a00fc01f05ea19f408c806f02ea084400f82f50cfa046403ec13717b101be00f82f50cfa04641f483b9016e07f40718201251a01f403782f3037a07e4278934113ae34c40f641bd96a6208c6ef81bc83f30864621934113c622e421c875903f108665da90fd15dd01be00f82f501c64a3403741ed881601fa0eed3eb168501f6071928d003e0bd433e811900fa06820dfc8230247275c60e810996c2042457a40e3803e0fa487582f5077202dc0fe80e302460bcc41189d7183a13d45b090fd15e9048e05b801f05ea19f408c89e681c7007c03e8d7901c504265a48db31739038e00f82f500df19f408c81a0803f007c071806f04a60424946820e8213007c12981bf01c601bc1a3894b08b202dc0848675108a048c69b8f78803f04242de8e91003e077203fcadb1c022cda00fc1bf0212116442283570cea16f433e801f0b72020403f928d2aee138c00641eb82a2318464b407f837e01fc084c109185a06fa084c1bf2aca0394428879108b2007c0848122837f2f64135928d18ad05a600d8f6b083d042633a85fb0b85007e00f85bd0422007c2de89e7016d01fe03f85bd03d602da03fce910f3e0d5c040867507da1084748867f08b2048c10c81ed0b7a01fc084842902d206fa10cc7bf1512459428c828d004507761a3821f068e08940ee41ef8d1e2e7200fc01f1de221443c881a0803f007c946826b034101a61ff84b4803f007c4288d7900d20682099c133168501a62b4806e803f07bc0348851109e048c68280e504e61ea400f41ef843202dc0f7881d296907be0f780e524ed086605b806903d7207479b4069847601a4091417581c6086208cc2f507d21eac25385950b8d01f61fc83fb00f902de1e38459016e21b402340b782ea0f1c22c8119016e07ac2f8820e83d755240d040b782ea0f1c22c8123040204ac0938061016e18f46938e6c816f05d41e384590246080409380b70122206c0eac061015e16840ff8326816f0fa468b81512aca1e7c3ce80b703d603940b2819326ee086c0aa84870b8e206c24b80be82eb4a34023407f8f220d5c22c88471d22542c0ba807f03b9007e07191df0b8e465c00f81d5045e510a08cc5bd078e3bc43cb806f02320fa417a8ca10b761002135c5bd14ca01bc13580e5199a53dc42884a70b2901a63d085bd29ee01bc428806900d60cfc6bb4273817e170a10cc4a10b8107f60fe808303d20e4c60d804704234a340d041fd810607a41c98c1b01a30d840688b5483d30d74a2f812682e710440b941c59a62)) (q (ReplayFast.packedGroup 6 0x30c008893b12a2262c4d482ff0b2e02dc02e82f7012610dc208817311f225cc0a5881b00ba080431f85970d86166c69780af03fe385482c881900621b2425d820d0a0e382423a862480230304100800f00423c4c2cd81270022004c2298c9b125e16bc03a8e088087029c0098035004203f4021893b1352008409380c10026114c1e580b78042049c0608201001e3c4c31f80110026114c2cd8317003e1c4440d863f0b2e0bfc3618d2f015e07fc8848e1503ba06e434c857b04820d2c19b823913761db2021c0c1004200dc100800f1e26166c053863f193616bc2418042814f0084008801301820804095886d053e27b474580b7006f0f1c010c021002203046f98cc503221e840098453042e080400780a70d8610ac4118e8b13b224bc18b8036814f00840538011018233143d0800310d61d4c3aa8bb316de2c2c74785910339029e0608021000606145e440218026030410b80211046276464d8201014e166c31f85af09060614008813328f500860c28bf7030a0b7c01080a6816f1e5c0fe917514ba1f4c15d817480430304100859b002221b44f683b9053e004c7138453042e208c88889d9193624bc0c18331041200843cb901322ea120c233402180260304229821710462764008886d13da0ee4100829f031a389c5a0960f0041029e0c2800f1e490286349819b0d9d0126473837501fe1ce2021cdff002100864a283a5028e0e8c497882313c622e421c843703a20b3c47f89190311004600880c1043a070200fc0cb079a42fa008c013003e0304007801100060084006403b89d60be44ca402180060804010859b03cd008610b800308a6080407480490da2208c4ec8c9b04024334229872d13c226b44eb8d31000600ec5e0802103662e42010c63f0b2e16bc3479161221224cc01084b88077208c4f089ad219a0bfc4ec8c9b0c7e16740898809030624bc4eb81f900861d7c098803b062a0cdc472897b0142172c07f8c1d069a1d6412140a19046276464d80430eb218fc4f089ad0bca2e5c10880cf0d95012610b81f90366208c4f089ad13ae34c44ec89931936012405380a116a6041c16a8b4f18ba0aa431140a793c226b44eb8d3113b2326c5d7838f17210286406882313b224bc64d80430076430c38383510e260cd2008c1850026007c06084530402003c40d821715722e0c0db94af219a18fc51a8b59177e2e543af889f193a1674411868f0196123c24483ef13c215ac74989ad079638541a480cf002101260248822803f030400f800318ad007e1e38185018207b4060881b030a39ac00980c108a621b40078ab9001a46e471386b5132a007c7bc8287009a18242c88e7709024a2422f8089084d01d624180508027030440d8012807f05941a040138142004c01f814d014d00fe01f812b018208040078f130c7e166c057812703fe379403083e900ea20e407e88190231004e01f80130182061401880a700061d1407e40a7807e0f1a050c03f01820f1c43686a080eb03040078266807f030440d80e3007e05340608201016e166c071803f0f2e2064532832907360fa468b832303d605445f58fdf0c7a31840118823044608a444f877700ea146428789d913ae278405080bd0a0233740368993183a26b4237840902d6043c06688dd11ee42f405390cd01da1b3c0cb862481db1a3c5c98c5b160102de00780c1007e20640018f24807f00fc40d80c0807f2d6407681d5030a030410081670b3605f4071871106522fd44ec89d713c2326c60e8d31135a16bc241803f0fc61e844da81e927fe1a3c8b08e151cf624cc0678354807f27844d689d91936320c4eb8d31183a1ad41b0803f172a2d0463681c5016d03b60c280e301820fa46f9947a807f166c64d85b10b5e320c076840b063e39fc01f80fb132903b659b8b430d1e165c884893301d9075606080e314ca2eca0bec0c101c62994100817d02cd03ee23681fb03ad03b6700916122aa03b407d845681c703040718003038300340c2c819018103a600181e681c70304ad8886b01c61ad4100800f16b22e0c5a08bf50b360c7c4ec93af1329038e94083e9038234149c881850769030602380e9006a2f6403e80e301820752074c04703aa2f6403e8d2d03d2038c060c0c1001e2e2c5dd859b104618fc4ec8c9b0d6e16ba071c04716c22f6403e80e923ce038a074c1d517b21e4410c8bd903aa1e4402c80e904064cc46724203a4e20ecc149821310a103a63c8805924e203a4101421987b601e2101c203083e084e1fa806c80ef01dc5aa4039901e450401c40218ca20082108c9e1135a276464d863f18ba5402101c3db05c507f63cb884b190e06443bc8777057631cc03641f9854a283a0f9ccd9144107768ce83150ca2411a0eac0c1039907061f4884c83130c641dd90a51b29060e2cd864b2cc905d63be8423058a2fb2060c0c111062f643c88d7900fa46e4643884b1d163a3c1df82bb058a1fcc3be8bed084505be0978b0c82cf003c5c140c182de03040a4c035010651a40f440c1808e05bc5ec80c116c2208c4ec892f01c72d240a68fdf123e2cba060cbd902de1e5c06080e30e463f7c25192710de627f40b340cf8aa2154c2b5405380a609fc1408225013903061f48d170182059a05bc3611cfd02a61ea80228087166c7b3401f92761d8c3a384e6801f033c007801f08d2) (ReplayFast.packedGroup 6 0x37f4253867324e60f640aa81030762012c223827e83ab026c973803c80ab015412580f080ab1294828805481471e3c239403b8f76028a008c0110075039e00880e683a30044177409f80223472007c00f013d073e0088c208393004422241c5801e07da092c00f0249070e00787168383004423641b9801e070a0dbc011070d06ce00881c88363003c12c41af802233820d2c01109d501ee007807a833f003cb3b419d802223220cdc0112249065e00889d48323004476d418d80223e1a0c5c00f2aa106260088dc6830b00447054183801e506a0bec011149905d600793fc82db004485e4167802239620b1c01113e1056e008871482a7004446d41518022393a0a1c00f0285053600886228297004431440f7801e03da06dc00f01b5051e0078b88828b003c5ee4135801e2f3a099c00f177104c60078b748237003c2034119801e1eda08bc01110750456008883c8223003c58841078f16126a06ec0250087010c006407987fa1e4c03c4067801e019a065c88f0f7e1fe43fd85890195033e2fd8591019e037491c82c90586200447d81db0579009640c84ad004a2f7a07dc78103321eec079c7790fb61fec16c831081db1eec3bc859108861ff409a8f7081d300bc5ec40e382b6008a06ec88f019e16448059238819f17ec19793c7009e23ec32f8ea301970c1c01140c18022166c01d40bb801e0a7205bc21d008d02d67708b7e80ab015465340a9801e2f9204dc043043a010c023409380220f5c32e80cb13a9010e021807180060662033c00317ad01660ac8f0300b1010e0218bc680af00444024043808609da02ac0051681014641181f9008b124c4ec40439032011c012cbc717b200bc7574019911e1eec2c88ea318d61f6c183806d09160784288847d0151005e0078bd68027057c23f90df0915004600b800f802200640098047001e0fcc6f9806680270044009800f00860f1c008c01300320044007802507e637cc0224025801e0064008811517b1006600c800f004a0144437823d078d014600c8046804b0064009800f004a010e0cf820e804b0f1c00cc043004a003c3d0801900aa37cc6f38ca48033010c00c802580260094022c8191ef1009600982ac80332f6400788850026321c50f80191949005605785a102563e447894013801e004c4f5800f00a2004c3d091ab110a0c3c0498d0900e1004e028800f0026011400a8bd91032399a00ac00f008a067c00a802f0241004e028801300ae00945ce80031729015e00781530135009605d80c129b2014405a80b7001e030410586b508a6332c05d80350b42095426c8057019e20647358024819f2ebc5bf8d0f15d100963a380251701015e007888504ca015a060c051016a02dc5ec40bb80a202d41e380b7801e22140098ccb022a000c017879117162cbc5e38bbb17a218fc0f789af1b9e015c5bb40b5840202c45ec820101b9026e007830f110a0fcc1be8cbd08ba113478e81af1a0a046c007830f110a342402b8ca504690146007801100a2011c02a83f703ca32941f1853b0a8a17441e340678022003c1f981e480a30034008802d9032011a009c00f00262214187881b005a1e8411e91ab00a2024c02b881d00cd024e00788850f42585c2a090ae80a3003c44282b0805b004c40d802d00a22f62033c00f061e22146848ca523ae1f844298c1505d6058a012c747176200945754051801e0c3c4428d09017500b6016881d1ccd00b640e8013001e0a1c0cf402581920c5c4ac88110752328c47989370ca219542d985c9042a0fbc01280f3022d004e40d80470023003c04d801113d60a82008c09b001e004c021833b07e63a744378201002210ac033818b136200b41a9809300a22ecc576882313ae34c454040118136003c009804310de0044107409b801e004c021833b19020df404d836500d9026e007801300863a741be917880a3004c04d80508087004c028804301362f4a021c01300a2003c02a89eb016e04440498ab9006a010c31e871108a6080441189d913ae278464d8c1d1a6226b461d809b016a1a3c5ca40b7801e21bc713841d034902d6365857b0eca165c2188b830226060c2d78c4b0d9e02841c881cf217223fc48088e512c21b7407f409b801e21bc11e40939036004a028c00d00872064009c013006f41bc589401381ea003c01b8bd917be24e404d80f50f2e2cbc18b803500262eec00780931716208c4ec892f016e010c4cf80510169010e021809324a902de41189d91936166c31f8c34813703d45978af51c62276464d892f0136024c5c54051801e0ee4652833109460142021c797001e010c21a83db014d02d621a8ef080eb17b403a409b81922a742e483b90135029e1ad83a70879026e77882090c7a06c480940938f2e003c6858690811f11dc258407582da2e5a02ec263083e026c0474043801e0f8c428956509620e9c3b98269222900b6007837f005900de1f991e280430e2405a4013801e27ac0078f750025007e2cd8f04802756a46a4800e8023095c007c0c10042087401080fd018208040078f130b36049c697801308a600d418b80a70c7e00dc00f80910776102c85f80111f8e24ec4a889a91b7a3efc0a284370b2e0dcc1b882f711d207743479068803f00dc060801308a6080400780211e26166c18b8127006a029c31f801f01fa34bc1cd8043217e)))) (q (q (q (ReplayFast.packedGroup 6 0x80406d8643006202bc72080d7014302bc10080db23f2342c03087812576305a046c81b00910146003800c80930084023403da5de093a012c319078a065a010c049000e00dc010803d004a001c0468bde804300f401280510042001c27b408d811a06aa032cebf022e19245be405181c2012640c803d800e00f4033400f87124bbc007403d806a001c14b805100ea019402480dd17a20284028941325de2e0401e8aeb0712003a050c0d900cb1d34028403d8b3600f202ac47f097e008a028c0071796133c01a80071652208c4ec8005168601444928007165228e441189d900ca249a028c051000e208c4eb8d3101ba01245ef820110362e5c2d092ef196901460038b29104627640028b4301ba28e40248051124a01945e9838903c60ba43cd8f8d09160f840694051800e037402485ff00a90126047800705be03841008453009247ec06e800700a2208c57581c313b21e0464d81131702342cadf40518e9a03841008453009247ec06e8007179628e4577882313b2275c0328d311c022e5c3a980e8809301240288075895e4b0a028c00702dd01260038067000e0b7c024839b01c2114c100803501ba001c321805103f2208c4ec89e1198e26b40e78ebf06de0e642cb878500be0da44bb88fd00ea032c4924075904627644c98c9b0b364a6419585af02da07042834055a43e56fa028c0e10402012401a80dd021e001c5e5882300a2275c4928d3100ea487c5b8916310362e5a024c0e108a608040878007014630fc2e58e2708a6080401a80070c8607e4411805513b2275c4f08cc71326001460e89ad039e0dbc9ec8b3f0142165c3c281a500be0cdc4bb83750092141c85c85a90156052a074cb7125ce2e12070c0070371032e8fc95be8147001c051806780ce04d2051c007001a032c0518c3e8197001cadf40a38c861c4400391f915723c941a780051c2655d44c589a913ea260c1c785b6811f04d400380678e9a0512003c03500ce0874003406780ce20640034067800e000c00b808f000e112400182010fc6019c00f80a31705029e3218b7c81371ec4787806c80cf019c04d8141000e000cac040a38c92260402840678146019c00340a38fc6026c38880070402000c224808f176628d45ca86430d1e168441189d919d2331c4c992bb02a20dbc0a685290965023e40d800680ab208c6e489d925762cea01ec6491301001e04d8007023a03a4003c047024200f4003805501362cbc0a080a916c207545c5408996da1dac584406f826a2e040ea8b56807b075c02a809b17a200f423c822c80d33aac5c0406599361aa489e403d81962f62003c047013600f402a80a3000e01941ea815f00d211fc13083ab03d101a60af83d50112026c009859108fe0ef41e1848b0f620984034804f01da04b429040698616089c3e8942c80cb001c47d806900ca0eac1e1848b0f6207940c3802280cb01a402588fb0026023c01180650202029c08180e102360564037939881c3107c13181590a09029e12492fa811f16241e981a3083e21c40ac85df00d901a647d859103ba164447d8069009e04b47e981030bbe01b40ac84b101c2107a034c08511f601a4011828920961e3c3d887a3011d01a692d83d300d2091c24640078026001c05383d502be06d423f826103d30f0caa241b583b2057c1ea80890b2218246a7843f0df61ec41de848b036a1f442908260814f001c47d80a703ca008c03283c309161ec40c3c3010ff61bac3fe406591f6008c0c38013103a068c08d8159096241f43a18065040a0eda08dc7b10c8e0b7418082d902360eba0f2c58907a6068c0eec5df091506d616081b48347107c13181592a89061e47d881d030e008c124828919621ec483e83c30961061e2c483d3030e08dc24541878506107c0ac87b0814f23ec00380130b2218246a780a71fa6177c081848b00da10fc25880e187a61482053c6090b22235c02684c909fe008c1248289060a1c840d14013814e106c00940a7911e23ec05381e101c1029e44788fb014e03863d887f90ff6163c52340a7911e0f0c1f0847d08f5028e0c380a8800f21c41d585ff000e170c392852501c2088201ec04703ae00f402a809b171602a45228b2f01462d841e780a7173a0974411819b02c6278c31e865d11722f643c087110fc60abc15b949d09660e741d08023054644dc1ea806d08120eb424640a780aa329c1e880a9165e2d8466383970c7a107c02c8bd881472f643c782af04d2028c3df847f077a029c24541d78152011c0c3cb2f04962d2201ec055007a026a02ec7550ea62bf201ec03d075605042f38f9307a201740eb818705e208ca02ec3ab0bce0f4402e41878f62061c8f641d78756179c1e8852500b9032e3c780ca83ab19240cd40e3a0422c4a02ac09b00aa038c08ecbd90207074c4fe8d2a81c703a402a407397021d5457f4055808e015404d8711171602a45dd8a45033e2cbc4b6882303362d244ec89e116c2326c66386b1135a01ec1cc82b507722f643f184b30a5e14cc36585af0d1a166c03940a380b251143bc8777050a047414c83a707c2038a039c05904c20e9c24a4055808e03bc01e809b00aa03dc09084a50bd241b403987b10d7e401c036858d04e2521a02acb2f00aa04d404d80a3094a1d4c09840a3a0a2005a02ac03d03aa026c02a8bd9061e1e3c82880a31cf2) (ReplayFast.packedGroup 6 0x9466b87230066120c0ba4025904627646638001004a1a02024c001010a06640078001010a009601788231692276466380f700022d8407d920a801f0014000800f104627640088b49004a10cc0198b95177606345c540338f76074c695878f20a2081404c874309c20712012c82313b22eec5e38b8b033e2ae42ec4011903a0002007c001010a01f2000c03300ce00f41008033001e0044044800117de19246548005120e045a000c03d0002003c100806f00ea00cc0974015993600b42498b848023001404494690066002a000c0332b7e00140448711001e00cc01e820109b20044024881b1572208c4ec8c9b198e264c016802509a23c94324889f033a44fc00a81170b5e02f41dc805f06921e04000834712ca44ac049850101820e7c94e4049a87a0046002803301122f2c3aa8ee71619003e01995bf01124bbc0198067000a003c04480490022208c4ec8cc703661e0466b800f011901260198c3e802300cc02b95be801f00ccadf8089009200cc01e8201011e208c4ec89e11936331c4c988f300ca28240078bb1176a2cec5738b7d09a210543c2859b018e44f44b8834906ee0c7c008400f998e326c26c8711086208043218c93056a003c32c80910f0a0d244b1874d0127326c5c0831f0b3616bc0e084908123326c5c2859b0eba16ba047c03305be015e044882313b2001401e82010c8601240198cc713263afc6498781056a176c1b5882313ae278460e8d3111e626b402b8a090cb2023c3c28597066e02442d0868f22c2027c056814d280e11c4386840e8123113c1b1408f8bca2e5c45d8aee811300cc00640498066023c02484cf0111023e019805d2b7d01fe2cd8c34801f284c5a18b35033a003a030c09517690126002803328d20032019c03d0006005c01e800300c200cc024807f26c232e4273407f903600f2037cad715fe2be457d864925661b52024c03d00c200cc037881b009205040018201104627644eb8cc7183a2d645a08ccf2c5101be030803d040201bc07882950c86208c4ec8cc7024a245c4e7406f807a000c030803300fe01240378a2f011101fe01e8201037a208c4ec89d7198e2ecc6988643122e015a037c20125ce208c4ec8c9b198e01fc0d9878100dd023601e82010112208c3aa89d9160a2be457d8cc71cb500ce0028049011a00a41148032811b001401e804900c2023408780030fc60804a348141145e28c45ab8b81008a2fd2046c061009200f40018201104627646638125000a51a45174089807a0804654812480ff2b9c321818a80df001410089b5090601bc9088b4d023e2df2037c18320e22cd2019cc7919ae27043c0803280d749340024061807a000c0308755179101860028049051600f40018b0a80bb016c002405780fe2cea028c9d9198e0192024c071007b05740028f3717a21d545898d2d17b100d666b800480670ee40b1402d83e62872015c26d000900a602e8088804b001459f87550e9a2be41458b42804300142fd817a802b19741e48398801f001c89f80332279001e1948005800a00b400740058376003c0028819015100160028217000e0094015801500421d9c0148819001d00a61e78b8b173a208c12e8057062e058c4ec8093125e00a488340218042249a015c00f103200ac06e800f010a06aa015c00f000e20645ef4025800a003c40c8b60802b2074007c007000a00541008455042e003c06d8d2f024e060407e8031062e009478989b90c92072404989f513f606440d7870b0e1a24f469a88b9018603240e883851206239c3a8873305fa0d2c7218da3082605cc07f84bd2afd00960078031000e03f400a800d0e9e035c97792e7014204aa007c08f0056001400a8455040201bc00780250057023c00a8455001e0f3c002821701ba001c18b95bf094a536c0cd4025800e005410084550e9a00860ea8b84802b011c003815c801f00140038bf6801701d40b74005806a012440c8021078e00840058049000a1074100803100a2206c05785a110f6029406d8007004a005478986490056078c007803d12920c4c23083e124e63e341ac403d8faa370a015cf13062e02bc0308d8f01f225fc60e8d3102ae054a00ac021001600c400a8050804b0f7c77f40158042001c01e80fc800b00841e38021012200c4028800b000a3c4c01080a50632036c1e28049103602bc1008649130a018400380fd095e003e010800701fa003c12740058042012400580db014a00144c5893b078a0c64100803100a2206c05785a11a5e001c00a9239004a018407c80b318be1ce47218417047e0f046d240258f3621ec01881e3004a04f462d840912bd009643d8309064a548c630904e802b08042d0887b0f66035c25b8da500c2078c2ff81f500d6350a005c0510e22008401880490402001c07e80a51a5e036c218812b0c86028c78980250736023405781ff1c82002c62980e6801707fc0578f130b36036c09586431a5e454c00a966d1896002c95d8379131626a429382a908d6061418d802a80171e143c3805f12ca124400589330c0a06da012c049040200840518f130b36036c0958643000e00c407e80a5012205dc60080252aea27bc0618943095e008469780310e1a1c2c1c6890f070a036c0528005138604ac00380fd04aa0acc17e82ab054e1cbca648577089d028e02880210092001c095808d01fa)) (q (ReplayFast.packedGroup 6 0x4ddc0024007800e101203ed1cd000901ee741800480f32fcc002407781ca001203ac0df000901c6609800480df0d1c00240658686001202ec0070199016e1f2800480b30f9c002405787ba0012026c22b000901161118004808308a4002403b8706001201cc81b002100de03880108033001400781ad050d00460548011006600640714033a8d2001200cc0050022003c0009469003218242c880ef000a51a40338d4f1fa6473403680df2426055401987bb291900ce0028fd3239a019ca4680050f1e52741708a04804f1d545c04019800a0044a34800f0002517c8fc87e3021e00645228b8b008a208a00cc00501ee51a4013878f0032016475880f301aa17ac3df4027800a3f4c70b91cd00da056406f92132919006e654811680230ab4054801b006e004400280c50fc6003c08780b501a2166c3248823113e27640138492802300dc00d80050b22182402684ff09060044062800f05da19248388c9b13b200ca01bc9e7000a006c00787e3021e06b45228b8b05a20114137401b815200dc01c800126fa0014a8580590916006c02a839d0aad00e601b8011178e1d1c06c4037801e00e4020819901ee034401b8287104600ec4ec8781198e045a00cc00500b20062020c0050706000473091cd00f2066201cc0050002003c3f1810f09b206b45228bc703622e2c5b08bbb05a209bc4ec89d713c2326c6638c1d135a01ec0b38fe5073206643c4810706920ee402c88e712f600e41d8817102b610240e385990b3e3f22019cbf500ed006614d854f239a1e4c0c7400f8032001400083dd001e20e402b4019800a003c1bf8001130e0f741a1850301aa12743d18722801f003c10780050066003e00c800500020f74020837f05f6003c1438bd9000a0c3ca8581a7293d006602e8244801f001418783dd1982107443c93ee8003000400c808300320004a2f800528d2000400c806100e2003a00cc00100323cec002801900b6003c40c802880c733241cc401980a2000400c9373001e1d64038955680330144002804103420014020800f10320062019c0410341003e000803328be00140008353249a0004019800f00c30c843ac850c80af016c22d40498f9e0e9c50040338066000479d800f0066017422d4033801e0004019955700a21d649b94033800a003c02080510341008e062800480230014aaf80231e060192007c00105a2003c3ef8000801f0004aa3800f00662f64002830f0022069c781929b2b1d00ce002800100b6551a007c0050002003ca2f80331a5a0b5a019c00106c201da00cc28b050d003e0028001001e3cec02d8028801f0014000828b001e0d9c0bf8aea801f0014145805b050d000600088190152000440c882313b2331c02b8033000a003c00c80610032003c000804917b101863c08cd708b5015e00c800f0002014440c80e280a71e0403f40519dce0012024c0670f76074c6959051013a026440e8d570e85006600c8198806f48cc3af94b8804319240534019801e06840078057048900463dd8160801f000440c8bd9000200640428021001e004400f882313b2331c61281170f021c8c241806e801f001400c82e1001e00848758037104627644eb8cc7183a01243c095e31692482c3b38afa8093001400c87230e4a128c24c822300da27a40868b631fe22d2201bc0050042000400c881d28d206fa00cc037001e008400c882313b2331c743817c8033003c41180190092083a00cc00f0042208c4ec8cc70032482c3684049801e1e0400880510042050c00089d913ae331c60e81890c7a012408480050c1201341c18053027e1de40ec827880a30014007801100a20e4c10740518042048c9a0404983ce194c0304021804200de40c800080432f64002800f026e10cc01b40198252003e00088190032000403a80630f020084007882313b2331c024400f800a003c2c880510002018c304807d0f0206643d88d4f03be037c1e181630772064c909810c80fb1e3c15640638032000403180759046275c60e881d0211018e000800f0032014407680630332019e70b800480c7001400786090002207400c805101da00842c881991fa61c8c3928d4f00da120c1118063003e019c31e806f9046276464d8cc70b5e50a49c68b3480cf00140ef80d50df6019c18887fd11f63e240a7813b0672064a033c08b010e10ea031c48b021a05a2028c01900c61e0402b805080cb00142c8860928d20e0c026956909fe151c08c4063800a335c02b8198804700142c886090706013446b92f10cbe131401180d50271015e017800080430004010808505590086000800f00422f62011c8fb2552008a010c0050b2217ec27180570042020491c96311d861f4202bc005010a091c10d8097040e0a4412640519d0e058a019d32f169100660008819000a0004007805b103a223c01985911046276464d8cc7003210cc027812d00ae1e0408b863d184a001470b8fd300da078440e888f0066014423e88fb00460c1c7504057800a385c7e9806d253603ac0f0888f006629a439187250906088c19e814f032618f4245801f0b5e2e2a00cc001001e208c4ec8cc700320662028c88f03b60f540d44019911e00cc3dd801908861e04024cc25022d00ce00280cf00c6318a007c0011032003a012c0511045003e0028001001e0124008882313b2326c66381b30f02) (ReplayFast.packedGroup 5 0x22c20e881b10f2024c00e967300de024404081f11d2a0c1caef8ea302090076007800102823aa4012401b807a0804021800f000201ec020801d00363c942cd8649007627d489f80830772008200dd5bf0086000403d801b0951007601e8201003a19242cd8043000201ec0078036807f00f4100859b0086000403d800f010601040198021a3d201ba00ec001007a000c0218017001e01ec0208b4d00d200cc5fa806f13b259cc6639399076210943fb91eb0f92161c00e81170f0239e43fe830b29190076100863d0042252400e403b801e310201cc00f000202343c78fd31d6201f40368165011d00de0419341113e276405e8cc718620262019c00100b6016404d402b800e045a013c0770055006e00d8042804b015c2309467061a07c403780771aed008e000807b00ae0214007887100ce01b440e8077089601bc39085c50b8e19dc05f40138026000200dc001001e022402c80770131006602881d30f1e1eec1029051013e1ddc3a18f0d17fe072a00bc041006a156c3d8807700fd001e29980068023004404f80550dde122c0248268802b01c432f82688023106414c8092801f0044007814501761d9c0198110801f003c008810f002e009c0118019003600cc13a89d9198e005408b876709d1006e00c8023004e003c00881e700c2192400d40198046009c00b8019001e004408780010f02009401981490e461c9413a845b05ca120c2518499009a01144ec807d010e01b400a81df02aa1d9c0c9864115fd009601280111032526a011c0190022008c01f820e804f006400780110002009c107845b04ea276466380390f02045c08a863d077200dc7c695f70022009c10780010032116c01c800f04ea27646638781022e18f408a83b9006e350201cc7230e4a128c026807d091601b401bc15900ea077c0c94027807601ac01387590161009e0088926804b0044012800c802f207400b8011004b00cc0054017903a005a00cc0110032003c40c81cc8033003c008810f0072006404b8021003e00dca2f8275004a276464d8cc71326005401683990f0a1e1c81f8027021e227c0bc805f069225dc46f837700b9025e00780110402073200cc0110032005c01fd1f908b5006604b80188073004440d81b8806f00cc00bc00d0023004400180170022000c00780370066517c10087e3021e00e441189d9193600fc0168493170500fe0088819006e47e4008800300662b22002c03f0009027e05c8004813b0654002409988de001204bc3450009025612880048127444c0024091a4260012047c0eb0009023617080048117330400240898e7a0012043c0d500090206a32800480ff))) (q (q (ReplayFast.packedGroup 4 0x44f2004c00300022074009801100310016002800b20de002200cc00b2bee00145e94015800a006c78c4013800a002c172800f1e76037441189d900360b1c5ef818d196d00160018819000a002c07140058006001440c8012800b006406e8fd3000201f400d800b001e0012009c0dd0006019c7e9806d02d610c4009881d0036007c007800b1e7600041cd882313b2326c663802d171619242d7802b227d004e06e800300ce3f4c036801b001e002c0278001103a004c0ac810b0029006606e800b0006000400c8038803703740058003001e0004042845b10e2009c03e806500460592005c00b002f2064001400b8006003c000800b00f6010401a80792682120c2a389d900fe326c05e801b00020104001803500f2151c03f800f010a012c04e4007822e41c40bc8006801703d400188190002002c03d8003006a003c9a089d9193601043d1807f017a01e424180170037207416d400b833200bc001c00f0002010c01e8201000604d43a687550ea605140888131002e01040a3803300de00fcb39863f273204cc4a488770b220252001c001007a0804007801b0016000c00e802100e6001432493410772018a010c01b003a003c01e800b1e7600a41008043004e050404c828f10460ee43218062803b00f4005800300520004021800f00ae) (ReplayFast.packedGroup 2 0x362528078800f001c006400b800e000407e4009a0e2260c4fa8116800f000405b40058002011a001c0db0003005c054800f0016037400a8001063a208c4ec8c9b198e000c10080048007192402981168003000c40c800f00163cec218801500020e6c41189d913c2326c66388f314120024324913f000e)) (q (ReplayFast.packedGroup 1 0x206400240018002002c01884af00060004003800d1e2600d403c878109060014100864900110036000800b006212bc003800d0002035c00084cd0015) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h63 h64 h91 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2910 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2263⟩,⟨⟨(R u71 Z308 71),Z3303,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1003 u116 116),(R Z3970 u53 53),(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,⟨Z1193,Z4038,Z1193,Z1193⟩,Z1852,Z2486⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4117,Z1414,Z1414⟩,Z2038,Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3919,Z878,Z878⟩,Z1570,Z2289⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R Z1054 u69 69),Z3988,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,Z2411⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4055,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u7 Z700 7),Z3753,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1449,Z4133,Z1449,Z1449⟩,(R u57 Z2076 57),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),Z3935,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1616,Z2331⟩,⟨⟨Z425,Z3353,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2434⟩,⟨⟨Z579,Z3579,Z579,Z579⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4085 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),(R u123 Z2640 123)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨Z1486,Z4149,Z1486,Z1486⟩,(R Z2165 u105 105),Z2836⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3255 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3954,Z972,Z972⟩,Z1637,Z2356⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4021,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2470⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R u27 Z1382 27),(R Z4101 u63 63),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1993 71),(R u52 Z2662 52)⟩,⟨⟨Z781,Z3863,Z781,Z781⟩,⟨Z1510,Z4165,Z1510,Z1510⟩,(R u123 Z2206 123),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2925 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3903,Z845,Z845⟩,Z1534,Z2267⟩,⟨⟨(R u71 Z312 71),Z3307,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3974,Z1031,Z1031⟩,Z1701,Z2380⟩,⟨⟨(R Z524 u91 91),Z3483,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1200,Z4042,Z1200,Z1200⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4121,Z1418,Z1418⟩,Z2045,Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3088 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3923,Z886,Z886⟩,(R Z1582 u91 91),Z2301⟩,⟨⟨(R u1 Z377 1),Z3324,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,Z2415⟩,⟨⟨Z565,Z3548,Z565,Z565⟩,⟨Z1269,Z4059,Z1269,Z1269⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3759,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1456,Z4137,Z1456,Z1456⟩,(R u57 Z2083 57),Z2794⟩⟩,⟨⟨⟨Z161,Z3204,Z161,Z161⟩,⟨Z931,Z3940,Z931,Z931⟩,Z1621,Z2335⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2444⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4089 u63 63),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),(R u52 Z2650 52)⟩,⟨⟨Z751,Z3833,Z751,Z751⟩,⟨Z1491,(R Z4153 u53 53),Z1491,Z1491⟩,(R Z2169 u122 122),Z2840⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3958,Z982,Z982⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,Z2474⟩,⟨⟨(R Z631 u69 69),Z3645,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1386,Z4105,Z1386,Z1386⟩,(R u71 Z2000 71),(R u52 Z2666 52)⟩,⟨⟨Z789,Z3867,Z789,Z789⟩,Z1514,Z2251,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3908,Z856,Z856⟩,(R u27 Z1539 27),Z2271⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3311,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,(R Z3978 u63 63),Z1037,Z1037⟩,Z1716,Z2384⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨Z1210,Z4046,Z1210,Z1210⟩,Z1883,Z2541⟩,⟨⟨(R u70 Z679 70),Z3724,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u91 91),Z4125,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2054,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3927,Z896,Z896⟩,Z1587,Z2317⟩,⟨⟨(R u1 Z386 1),Z3331,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2420⟩,⟨⟨Z569,Z3566,Z569,Z569⟩,⟨(R Z1291 u58 58),Z4077,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R u52 Z2597 52)⟩,⟨⟨(R u71 Z721 71),Z3764,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4141,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2140 u44 44) u58 58),Z2801⟩⟩,⟨⟨⟨Z189,(R (R Z3209 u122 122) u125 125),Z189,Z189⟩,⟨(R Z949 u91 91),Z3944,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1626,Z2340⟩,⟨⟨Z446,Z3384,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,⟨(R (R u27 Z1347 27) u59 59),Z4093,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1965 7),(R u52 Z2654 52)⟩,⟨⟨Z761,Z3840,Z761,Z761⟩,⟨Z1496,(R Z4157 u63 63),Z1496,Z1496⟩,Z2188,Z2845⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3295,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3962,Z989,Z989⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨Z1168,Z4029,Z1168,Z1168⟩,Z1840,Z2478⟩,⟨⟨(R u6 Z642 6),Z3661,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,Z4109,Z1390,Z1390⟩,Z2005,Z2730⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,Z2255,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3915,Z872,Z872⟩,Z1562,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3315,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3982,Z1045,Z1045⟩,Z1722,Z2393⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,(R u52 Z2553 52)⟩,⟨⟨(R u7 Z691 7),Z3739,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u91 91),Z4129,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2067 57),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3167,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3931,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1610 u64 64),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2429⟩,⟨⟨Z575,Z3572,Z575,Z575⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,Z2156,Z2805⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3244 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z955 52),Z3948,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1633,Z2345⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4016,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2464⟩,⟨⟨Z616,Z3623,Z616,Z616⟩,⟨(R u27 Z1378 27),(R Z4097 u53 53),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),(R u52 Z2658 52)⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,⟨Z1502,(R (R Z4161 u53 53) u63 63),Z1502,Z1502⟩,(R (R Z2195 u44 44) u59 59),Z2854⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3299,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z999 u116 116),Z3966,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1661,Z2369⟩,⟨⟨(R u27 Z484 27),Z3443,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1181,Z4034,Z1181,Z1181⟩,(R Z1848 u116 116),Z2482⟩,⟨⟨(R u6 Z650 6),Z3689,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4113,Z1394,Z1394⟩,Z2022,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3878,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,Z2259,(R Z2906 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2911 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3900,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2264⟩,⟨⟨(R u71 Z309 71),Z3304,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,Z1693,Z2377⟩,⟨⟨Z504,Z3471,Z504,Z504⟩,⟨Z1194,Z4039,Z1194,Z1194⟩,Z1854,Z2487⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,(R Z4118 u53 53),Z1415,Z1415⟩,Z2039,Z2764⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z35,Z35⟩,⟨Z880,Z3920,Z880,Z880⟩,Z1575,Z2297⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,Z1731,Z2412⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4056,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1905,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1450,Z4134,Z1450,Z1450⟩,(R u57 Z2078 57),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1618,Z2332⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u70 Z1099 70),(R Z4005 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2435⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4086,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,⟨Z1487,Z4150,Z1487,Z1487⟩,(R (R Z2166 u105 105) u122 122),Z2837⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3256 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3955,Z978,Z978⟩,Z1638,Z2357⟩,⟨⟨Z463,Z3420,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,Z2471⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1383 27),Z4102,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1994 71),(R u52 Z2663 52)⟩,⟨⟨Z784,Z3864,Z784,Z784⟩,⟨Z1511,(R Z4166 u63 63),Z1511,Z1511⟩,(R u123 Z2216 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3904,Z847,Z847⟩,(R u27 Z1535 27),Z2268⟩,⟨⟨(R u71 Z313 71),Z3308,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3975,Z1032,Z1032⟩,Z1704,Z2381⟩,⟨⟨(R Z525 u91 91),Z3488,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1202,(R Z4043 u53 53),Z1202,Z1202⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,(R Z4122 u63 63),Z1419,Z1419⟩,Z2048,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3924,Z889,Z889⟩,(R Z1583 u91 91),Z2304⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,Z2416⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨Z1275,Z4060,Z1275,Z1275⟩,(R u6 Z1918 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3760,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4138,Z1462,Z1462⟩,Z2117,Z2796⟩⟩,⟨⟨⟨Z164,(R (R Z3205 u122 122) u125 125),Z164,Z164⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1622,Z2336⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,Z1784,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4090,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1952,(R u52 Z2651 52)⟩,⟨⟨Z755,Z3835,Z755,Z755⟩,⟨Z1492,Z4154,Z1492,Z1492⟩,Z2170,Z2841⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3959,Z983,Z983⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z471,Z3427,Z471,Z471⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2475⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,⟨Z1387,Z4106,Z1387,Z1387⟩,(R u71 Z2002 71),(R u52 Z2667 52)⟩,⟨⟨Z790,Z3868,Z790,Z790⟩,Z1516,Z2252,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3911,Z860,Z860⟩,(R u27 Z1540 27),Z2272⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3312,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3979,Z1039,Z1039⟩,Z1718,Z2386⟩,⟨⟨Z548,Z3501,Z548,Z548⟩,⟨Z1212,(R Z4047 u63 63),Z1212,Z1212⟩,Z1884,(R u52 Z2545 52)⟩,⟨⟨Z682,Z3733,Z682,Z682⟩,⟨(R Z1423 u91 91),Z4126,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2059,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3928,Z897,Z897⟩,Z1590,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z391,Z3333,Z391,Z391⟩,⟨(R u6 Z1076 6),Z3997,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2421⟩,⟨⟨Z570,Z3568,Z570,Z570⟩,⟨(R Z1292 u58 58),Z4078,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),(R u52 Z2598 52)⟩,⟨⟨(R u71 Z723 71),Z3773,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),(R Z4142 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2141 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨Z190,(R Z3210 u122 122),Z190,Z190⟩,⟨(R Z950 u91 91),Z3945,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1627,Z2341⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨(R u7 Z1118 7),(R Z4013 u63 63),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨Z1375,Z4094,Z1375,Z1375⟩,(R u7 Z1967 7),(R u52 Z2655 52)⟩,⟨⟨Z768,Z3841,Z768,Z768⟩,⟨Z1497,(R Z4158 u53 53),Z1497,Z1497⟩,(R (R Z2191 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3296,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z991,Z3963,Z991,Z991⟩,(R u1 Z1655 1),Z2366⟩,⟨⟨(R u27 Z477 27),Z3437,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1172,Z4030,Z1172,Z1172⟩,Z1843,Z2479⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4110,Z1391,Z1391⟩,Z2011,Z2736⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1520,Z2256,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3916,Z873,Z873⟩,Z1563,Z2279⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3316,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3983,Z1048,Z1048⟩,Z1724,(R Z2406 u63 63)⟩,⟨⟨(R Z553 u44 44),Z3519,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,(R u52 Z2554 52)⟩,⟨⟨(R u7 Z694 7),Z3746,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4130,Z1428,Z1428⟩,(R u57 Z2070 57),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z3932,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1612 u64 64),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3341,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2430⟩,⟨⟨Z576,Z3574,Z576,Z576⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R u70 Z1940 70),(R u123 Z2637 123)⟩,⟨⟨(R u71 Z730 71),Z3794,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1482,(R Z4146 u63 63),Z1482,Z1482⟩,Z2158,Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z3951,Z957,Z957⟩,Z1634,Z2346⟩,⟨⟨Z454,Z3408,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2466⟩,⟨⟨Z618,Z3627,Z618,Z618⟩,⟨(R u27 Z1379 27),Z4098,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1978 7),(R u52 Z2659 52)⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,⟨Z1506,Z4162,Z1506,Z1506⟩,(R Z2196 u59 59),Z2855⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3300,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1000 u116 116),Z3967,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨(R u27 Z490 27),Z3445,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1186,Z4035,Z1186,Z1186⟩,(R Z1849 u116 116),Z2483⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4114,Z1395,Z1395⟩,Z2025,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3879,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1526,Z2260,(R Z2907 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2923 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2265⟩,⟨⟨(R u71 Z310 71),Z3305,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1006,Z3972,Z1006,Z1006⟩,Z1695,Z2378⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨Z1196,Z4040,Z1196,Z1196⟩,Z1857,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,Z4119,Z1416,Z1416⟩,Z2042,Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3084 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3921,Z882,Z882⟩,Z1576,Z2298⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2413⟩,⟨⟨Z561,Z3546,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4057,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1451,(R Z4135 u53 53),Z1451,Z1451⟩,(R u57 Z2080 57),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,(R Z3937 u63 63),Z925,Z925⟩,Z1619,Z2333⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u70 Z1100 70),(R Z4006 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2437⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4087,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),(R u52 Z2648 52)⟩,⟨⟨Z746,Z3829,Z746,Z746⟩,⟨Z1488,Z4151,Z1488,Z1488⟩,(R (R Z2167 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3956,Z979,Z979⟩,Z1639,Z2358⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,Z2472⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1384 27),Z4103,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1997 71),(R u52 Z2664 52)⟩,⟨⟨Z786,Z3865,Z786,Z786⟩,⟨Z1512,(R Z4167 u63 63),Z1512,Z1512⟩,(R Z2218 u105 105),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3906,Z850,Z850⟩,Z1536,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3309,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3976,Z1034,Z1034⟩,Z1707,Z2382⟩,⟨⟨(R Z526 u91 91),Z3491,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1204,Z4044,Z1204,Z1204⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1420,Z4123,Z1420,Z1420⟩,Z2049,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3104 u116 116) u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3925,Z892,Z892⟩,(R Z1585 u91 91),Z2306⟩,⟨⟨(R u1 Z382 1),Z3327,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2418⟩,⟨⟨Z567,Z3563,Z567,Z567⟩,⟨Z1281,Z4061,Z1281,Z1281⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u71 Z717 71),Z3762,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,(R Z4139 u63 63),Z1468,Z1468⟩,Z2124,Z2797⟩⟩,⟨⟨⟨Z187,(R (R Z3206 u122 122) u125 125),Z187,Z187⟩,⟨(R Z945 u91 91),Z3942,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1623,Z2337⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1786,(R Z2457 u44 44)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4091,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1958,(R u52 Z2652 52)⟩,⟨⟨Z758,Z3837,Z758,Z758⟩,⟨Z1493,Z4155,Z1493,Z1493⟩,Z2183,Z2843⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z3960,Z985,Z985⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z472,Z3432,Z472,Z472⟩,⟨Z1158,(R Z4027 u53 53),Z1158,Z1158⟩,Z1836,Z2476⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4107,Z1388,Z1388⟩,(R u71 Z2003 71),(R u52 Z2671 52)⟩,⟨⟨Z791,Z3871,Z791,Z791⟩,Z1517,Z2253,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3912,Z863,Z863⟩,(R u27 Z1545 27),Z2273⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3313,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1720,Z2387⟩,⟨⟨(R Z550 u44 44),Z3505,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1213,Z4049,Z1213,Z1213⟩,Z1886,Z2547⟩,⟨⟨Z686,Z3735,Z686,Z686⟩,⟨(R Z1424 u91 91),(R Z4127 u53 53),(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2060,Z2783⟩⟩,⟨⟨⟨Z88,(R (R Z3129 u53 53) u63 63),Z88,Z88⟩,⟨Z898,(R Z3929 u53 53),Z898,Z898⟩,Z1599,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3335,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2422⟩,⟨⟨Z572,Z3569,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),(R u52 Z2604 52)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4143,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3242 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3946,Z951,Z951⟩,Z1628,Z2342⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨(R u7 Z1124 7),(R Z4014 u63 63),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1797,Z2462⟩,⟨⟨Z612,Z3619,Z612,Z612⟩,⟨(R u27 Z1376 27),Z4095,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1971 7),(R u52 Z2656 52)⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,⟨Z1499,(R Z4159 u53 53),Z1499,Z1499⟩,(R (R Z2193 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3297,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z3964,Z994,Z994⟩,(R u1 Z1656 1),Z2367⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨Z1174,(R Z4031 u63 63),Z1174,Z1174⟩,(R Z1846 u116 116),Z2480⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4111,Z1392,Z1392⟩,Z2016,Z2742⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1522,Z2257,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3917,Z875,Z875⟩,Z1564,Z2280⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3984,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2409⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,(R u52 Z2557 52)⟩,⟨⟨(R u7 Z695 7),Z3749,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,(R Z4131 u63 63),Z1431,Z1431⟩,(R u57 Z2072 57),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z909 27),Z3933,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1613 u64 64),Z2329⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,Z2431⟩,⟨⟨Z577,Z3575,Z577,Z577⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,(R u70 Z1941 70),(R u123 Z2638 123)⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1483,Z4147,Z1483,Z1483⟩,Z2161,Z2834⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3247,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z961 52),Z3952,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1635,Z2348⟩,⟨⟨Z457,Z3412,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4019,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2468⟩,⟨⟨Z619,Z3629,Z619,Z619⟩,⟨(R u27 Z1380 27),Z4099,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1988 71),(R u52 Z2660 52)⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,⟨Z1508,Z4163,Z1508,Z1508⟩,Z2201,Z2856⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3301,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1001 u116 116),Z3968,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨(R u27 Z493 27),Z3446,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1190,Z4036,Z1190,Z1190⟩,(R Z1850 u116 116),Z2484⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,Z4115,Z1412,Z1412⟩,Z2028,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3881,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,Z2261,(R Z2908 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2924 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3902,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,Z2266⟩,⟨⟨(R u71 Z311 71),Z3306,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3973,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1698,Z2379⟩,⟨⟨(R Z521 u91 91),Z3475,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1198,Z4041,Z1198,Z1198⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4120,Z1417,Z1417⟩,Z2043,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3922,Z884,Z884⟩,(R Z1581 u91 91),Z2299⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3991,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2414⟩,⟨⟨Z564,Z3547,Z564,Z564⟩,⟨(R u57 Z1235 57),(R Z4058 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3758,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1453,Z4136,Z1453,Z1453⟩,(R u57 Z2081 57),Z2793⟩⟩,⟨⟨⟨Z141,Z3200,Z141,Z141⟩,⟨Z928,(R Z3938 u63 63),Z928,Z928⟩,Z1620,Z2334⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2439⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4088,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),(R u52 Z2649 52)⟩,⟨⟨Z749,Z3830,Z749,Z749⟩,⟨Z1490,(R Z4152 u63 63),Z1490,Z1490⟩,(R (R Z2168 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3957,Z980,Z980⟩,Z1640,Z2359⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,Z2473⟩,⟨⟨(R Z630 u69 69),Z3642,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1385 27),Z4104,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1999 71),(R u52 Z2665 52)⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,Z1513,Z2250,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3907,Z854,Z854⟩,Z1537,Z2270⟩,⟨⟨Z315,Z3310,Z315,Z315⟩,⟨Z1035,(R Z3977 u63 63),Z1035,Z1035⟩,Z1710,Z2383⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨Z1207,Z4045,Z1207,Z1207⟩,Z1881,(R Z2511 u53 53)⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4124,Z1421,Z1421⟩,Z2051,Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3926,Z894,Z894⟩,(R Z1586 u91 91),Z2311⟩,⟨⟨(R u1 Z385 1),Z3328,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2419⟩,⟨⟨Z568,Z3564,Z568,Z568⟩,⟨Z1286,(R Z4062 u63 63),Z1286,Z1286⟩,(R u6 Z1921 6),(R u52 Z2595 52)⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4140,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2138 u44 44) u58 58),Z2800⟩⟩,⟨⟨⟨Z188,(R (R Z3207 u122 122) u125 125),Z188,Z188⟩,⟨(R Z948 u91 91),Z3943,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1624,Z2339⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1794,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,⟨(R (R u27 Z1346 27) u59 59),Z4092,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1962 7),(R u52 Z2653 52)⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,⟨Z1494,Z4156,Z1494,Z1494⟩,Z2185,Z2844⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3294,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3961,Z988,Z988⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z473,Z3433,Z473,Z473⟩,⟨Z1163,Z4028,Z1163,Z1163⟩,Z1838,Z2477⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,(R Z4108 u53 53),Z1389,Z1389⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1518,Z2254,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3914,Z868,Z868⟩,(R u27 Z1546 27),Z2274⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3314,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3981,Z1043,Z1043⟩,Z1721,Z2389⟩,⟨⟨(R Z551 u44 44),Z3512,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4050,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1889,Z2548⟩,⟨⟨(R u7 Z688 7),Z3737,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1425 u91 91),Z4128,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2061,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),(R Z3930 u53 53),(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1609 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3337,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2424⟩,⟨⟨Z574,Z3570,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2610⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4144,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2154,Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 Z3243 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3947,Z952,Z952⟩,Z1629,Z2343⟩,⟨⟨Z451,Z3388,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2463⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,⟨(R u27 Z1377 27),Z4096,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1973 7),(R u52 Z2657 52)⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,⟨Z1500,(R Z4160 u53 53),Z1500,Z1500⟩,(R (R Z2194 u44 44) u59 59),Z2853⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3298,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3965,Z998,Z998⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨(R u27 Z480 27),Z3441,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1178,Z4032,Z1178,Z1178⟩,Z1847,Z2481⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,(R Z4112 u63 63),Z1393,Z1393⟩,Z2019,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,Z2258,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R Z3050 u91 91) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3918,Z876,Z876⟩,Z1569,Z2283⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3987,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2410⟩,⟨⟨Z557,Z3522,Z557,Z557⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4054,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3752,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z4132,Z1434,Z1434⟩,(R u57 Z2074 57),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),Z3934,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1615,Z2330⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2433⟩,⟨⟨Z578,Z3578,Z578,Z578⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,⟨Z1485,(R Z4148 u53 53),Z1485,Z1485⟩,(R (R Z2164 u105 105) u122 122),Z2835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3254 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u52 Z964 52),Z3953,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1636,Z2351⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4020,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),Z2469⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨(R u27 Z1381 27),Z4100,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1991 71),(R u52 Z2661 52)⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,⟨Z1509,(R Z4164 u63 63),Z1509,Z1509⟩,(R u123 Z2202 123),Z2857⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1002 u116 116),(R Z3969 u53 53),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z496,Z3469,Z496,Z496⟩,⟨Z1191,Z4037,Z1191,Z1191⟩,(R Z1851 u116 116),Z2485⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,Z2034,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,Z1529,Z2262,Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)

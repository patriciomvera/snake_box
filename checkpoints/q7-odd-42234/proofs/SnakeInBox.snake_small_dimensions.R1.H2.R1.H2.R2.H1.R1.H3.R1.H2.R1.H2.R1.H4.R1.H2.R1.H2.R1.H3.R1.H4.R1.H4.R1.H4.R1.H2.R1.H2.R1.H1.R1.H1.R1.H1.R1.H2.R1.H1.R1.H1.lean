import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 128108608659657) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 3227973) (lf 127005875298467) (lf 127005875298467)) (lf 96111964126363120197550110) (lf 46734814781461)) (node (node (lf 1677910035) (lf 139104396091565) (lf 1677910035) (lf 1677910035)) (node (lf 7315234859) (lf 1572928) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 122610379350227)) (node (node (lf 102815008776339) (lf 1728691) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564863656) (lf 138553095848026) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 3837319124235667931144) (lf 69825498701903)) (node (node (lf 10625756950164884652056) (lf 3219847) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 32439015923739) (lf 15906611405) (lf 1876069))) (node (node (node (lf 368669) (lf 61030211084363) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 3195229) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551833759) (lf 8117540287063797563540)) (node (node (lf 100066162565266) (lf 69826572574799) (lf 100066162565266) (lf 100066162565266)) (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 53332555817045)) (node (node (lf 4093878293) (lf 141304224719085) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930775) (lf 139653412798566) (lf 34638441930775) (lf 34638441930775)) (lf 128106595131529) (lf 140202699612319)) (node (node (lf 1335331) (lf 3211535) (lf 1335331) (lf 1335331)) (lf 102816351084699) (lf 13893198023) (lf 130307497435301))) (node (node (node (lf 1204243) (lf 62129722712165) (lf 1204243) (lf 1204243)) (node (lf 128105521160329) (lf 3187075) (lf 128105521160329) (lf 128105521160329)) (lf 292768064398032928) (lf 729173)) (node (node (lf 119307817394327) (lf 62129856913457) (lf 119307817394327) (lf 119307817394327)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 1026937276696404162) (lf 105180088500219139439820828)) (node (node (lf 2214846491) (lf 8523726942) (lf 2214846491) (lf 2214846491)) (lf 135801968320663) (lf 113813212455107) (lf 123710025212113)) (node (node (lf 55528357437477) (lf 3178785) (lf 55528357437477) (lf 55528357437477)) (lf 11658900736126696767516) (lf 123709085573325) (lf 495452590436827174))) (node (node (node (lf 12013756563) (lf 110016382146554406048989228) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 1376296) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 123709622493385)) (node (node (lf 7969822190145161560200) (lf 132506789224625) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124835161333678124) (lf 126457259802696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127007486189767) (lf 139103053717709)) (node (node (lf 12819095707) (lf 141304359002305) (lf 12819095707) (lf 12819095707)) (lf 3825541145) (lf 7315497035) (lf 141302345375905)) (node (node (lf 56628540153895) (lf 3260715) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 6107603027) (lf 62129454243913)))) (node (node (node (node (lf 1597587) (lf 128108608430249) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 3162439) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 140200686117051) (lf 414379549934518292)) (node (node (lf 30238650327059) (lf 9298240007368016167084) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009381) (lf 1835104) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 121510733439131)) (node (node (lf 837756402579759250) (lf 16443547861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405331) (lf 128657893703776) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 6376087583)) (node (node (lf 106113677910169) (lf 3326211) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205571098) (lf 5436465223) (lf 59930162274341))) (node (node (node (lf 1417373) (lf 495455339820105802) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3318163) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 9003002018649834291348)) (node (node (lf 31337759301641) (lf 61030076833839) (lf 31337759301641) (lf 31337759301641)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (lf 11953940565911115702338) (lf 51133398294605)) (node (node (lf 10805813403) (lf 141304224653501) (lf 10805813403) (lf 10805813403)) (node (lf 279253966913945638) (lf 138554572243056) (lf 279253966913945638) (lf 279253966913945638)) (lf 7969930299079227113608) (lf 1144037465621381278)) (node (node (lf 2886000675) (lf 3326223) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 1712209) (lf 1099005867796758692))) (node (node (node (lf 1812127763) (lf 68726792478821) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 100065759117336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 6510288921)) (node (node (lf 88520954912905) (lf 508967238281003056) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (lf 4899528771) (lf 139103322218715)) (node (node (lf 2080595991) (lf 69826371108926) (lf 2080595991) (lf 2080595991)) (lf 9076626847213796245654) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 125905424130211) (lf 3178789) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 132506252353743) (lf 135255501365446))) (node (node (node (lf 46730922074131) (lf 139104396091627) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 123159866671304)) (node (node (lf 50031738724379) (lf 1153054011597390000) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849709) (lf 139651399532616) (lf 132503030849709) (lf 132503030849709)) (lf 126457663258823) (lf 9298167940976811344028)) (node (node (lf 14966841503) (lf 141304224686305) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 6241755205) (lf 9445746397716005126304)) (node (node (lf 56628540203047) (lf 3211569) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 680003) (lf 57731273269289)))) (node (node (node (node (lf 40134926082057) (lf 132506789159081) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3162443) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117039) (lf 121510599237781)) (node (node (lf 10256632915856673923090) (lf 9298240007367613317292) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879686315) (lf 1966192) (lf 11879686315) (lf 11879686315)) (lf 945866985711370435) (lf 122610245001371)) (node (node (lf 1286173) (lf 16577781943) (lf 1286173) (lf 1286173)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (lf 114912455614601) (lf 8523603999)) (node (node (lf 123705863938201) (lf 3227913) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 6375989323) (lf 486444291670442020))) (node (node (node (lf 385055) (lf 495454789460115498) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 3309933) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260913) (lf 6375923735)) (node (node (lf 3246879176145877778440) (lf 69826438291503) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 68725718605853)) (node (node (lf 10805813397) (lf 139104664395965) (lf 10805813397) (lf 10805813397)) (lf 279253416822489110) (lf 8560262142083443753096) (lf 53332690051105)) (node (node (lf 11476967587) (lf 3277077) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 53331750395977) (lf 61029808365639))) (node (node (node (lf 3025491222364862709779) (lf 68726792478765) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 53332287332425)) (node (node (lf 119309428007061) (lf 141303419347177) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695688745) (lf 128655746220096) (lf 62125695688745) (lf 62125695688745)) (lf 6912811079) (lf 121510733455517)) (node (node (lf 6375596055) (lf 140204310257855) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 129207314800843) (lf 141302345490593)) (node (node (lf 125355601207458) (lf 3326245) (lf 125355601207458) (lf 125355601207458)) (lf 139101174472877) (lf 132506252353737) (lf 1108013067185733798))) (node (node (node (lf 86321931657363) (lf 130307900350669) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 1794139)) (node (node (lf 10404224882845128286226) (lf 811059) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964805) (lf 1826911)) (node (node (lf 35736342749209) (lf 1157564759124345056) (lf 35736342749209) (lf 35736342749209)) (lf 105565532782744) (lf 13758980293) (lf 7181475939)) (node (node (lf 96218610196643) (lf 3195197) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 14698586323) (lf 7047258185)))) (node (node (node (node (lf 110512261243017) (lf 1080992019110232232) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 3342667) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866551) (lf 134705007206597)) (node (node (lf 100615985488019) (lf 62129856929839) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 999920078253801626)) (node (node (lf 6241361947) (lf 8389492828) (lf 6241361947) (lf 6241361947)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (lf 119311039013061) (lf 123710025195679)) (node (node (lf 1008894837821505688) (lf 3260685) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 7449862223) (lf 130307766132901))) (node (node (node (lf 1433759) (lf 129758144315562) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 3285391) (lf 128105521160357) (lf 128105521160357)) (lf 35738356162593) (lf 51682952658966)) (node (node (lf 101715094462613) (lf 110621361574202983892762670) (lf 101715094462613) (lf 101715094462613)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 68725987057741)) (node (node (lf 14832345237) (lf 1153060608667254972) (lf 14832345237) (lf 14832345237)) (lf 135802102669479) (lf 58829979607107) (lf 436900847076180000)) (node (node (lf 12013887651) (lf 3162395) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 12396644407632502292552) (lf 495453140528414790))) (node (node (node (lf 14161191059) (lf 68727060930637) (lf 14161191059) (lf 14161191059)) (node (lf 10994736874783114616866) (lf 128653061865496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 6510288969)) (node (node (lf 7969714099905612644488) (lf 141303419347121) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 6912860231) (lf 139103322218709)) (node (node (lf 10805829783) (lf 140754602934462) (lf 10805829783) (lf 10805829783)) (lf 3825655833) (lf 1053962173398221003) (lf 123709890896033)) (node (node (lf 30239321546787) (lf 3309863) (lf 30239321546787) (lf 30239321546787)) (lf 1135012671898730652) (lf 1080987069898670280) (lf 7047274597))) (node (node (node (lf 85772108734610) (lf 139104396091621) (lf 85772108734610) (lf 85772108734610)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 423388948615282714)) (node (node (lf 120407194837147) (lf 2007251) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544936) (lf 139652204838996) (lf 864788446912544936) (lf 864788446912544936)) (lf 44535120437257) (lf 53332690034719)) (node (node (lf 53328528777241) (lf 1157563658807279808) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487979) (lf 14832771277) (lf 6913024067)) (node (node (lf 127005338443943) (lf 3309887) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 14698569875) (lf 7584161833))))) (node (node (node (node (node (lf 548899) (lf 128108608659625) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 3260741) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405495) (lf 414379549934633028)) (node (node (lf 30238650343447) (lf 139104127590605) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703013) (lf 1638472) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 122610379350219)) (node (node (lf 120407194820755) (lf 135256306499762) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (lf 3837319128084159971336) (lf 69825498701855)) (node (node (lf 10625756967207516225564) (lf 3227907) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 2287666513556575436826) (lf 8707854109071898132676) (lf 57731139264581))) (node (node (node (lf 630813) (lf 61030211084331) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3277149) (lf 97318121824421) (lf 97318121824421)) (lf 7084410014100092207262) (lf 9003002018649834406036)) (node (node (lf 1253401) (lf 69826572574767) (lf 1253401) (lf 1253401)) (node (lf 15906349229) (lf 125356540198966) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 53332555817037)) (node (node (lf 6241361941) (lf 141304224719069) (lf 6241361941) (lf 6241361941)) (node (lf 34638307680279) (lf 131957099724906) (lf 34638307680279) (lf 34638307680279)) (lf 128107668971721) (lf 1144037465621479630)) (node (node (lf 2617548835) (lf 3244303) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 14966972619) (lf 1099008067021611204))) (node (node (node (lf 1543675923) (lf 68727060930667) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3219847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 5973385241)) (node (node (lf 101715094462601) (lf 62129856716849) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839618) (lf 105181121531399715726917660)) (node (node (lf 2214846487) (lf 8523726910) (lf 2214846487) (lf 2214846487)) (lf 7010591510958326464662) (lf 120410416455883) (lf 141302345490653)) (node (node (lf 1315075283132653602) (lf 3211553) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 11658900734477227884572) (lf 132505178595533) (lf 135805324288199))) (node (node (node (lf 14161240211) (lf 110016824881924623630434348) (lf 14161240211) (lf 14161240211)) (node (lf 129204227498147) (lf 100066832859176) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695649) (lf 123709622493337)) (node (node (lf 1269787) (lf 1153054011597586640) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333661736) (lf 128656283091016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 127007486173379) (lf 139103053717661)) (node (node (lf 14966579355) (lf 141304358904033) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 5436448837) (lf 9445746397716005191888)) (node (node (lf 30239724199971) (lf 3309867) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244527) (lf 5704933443) (lf 62129454243881)))) (node (node (node (node (lf 1597603) (lf 132506789388489) (lf 1597603) (lf 1597603)) (node (lf 1035927981531660455) (lf 3211591) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691372719) (lf 121510330785989)) (node (node (lf 2080563219) (lf 8855504637150434525356) (lf 2080563219) (lf 2080563219)) (node (lf 7315234853) (lf 1867876) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 121510733373595)) (node (node (lf 981871590655615122) (lf 138554908639444) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840803) (lf 131956428636256) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 69825364451407)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 270248416591036442) (lf 6376005711) (lf 486445941139456068))) (node (node (node (lf 1679517) (lf 495455339820105770) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3342687) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588483047582) (lf 6376022087)) (node (node (lf 18143619751945) (lf 69826438324303) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288719399) (lf 138550679928886) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 68725718605909)) (node (node (lf 10537361557) (lf 141304224522429) (lf 10537361557) (lf 10537361557)) (node (lf 279253966913945622) (lf 139654083887216) (lf 279253966913945622) (lf 279253966913945622)) (lf 8560226109437932765320) (lf 1144036915530023070)) (node (node (lf 3422871587) (lf 3178773) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 53331750412361) (lf 1099008066820014244))) (node (node (node (lf 3422740499) (lf 59930565189709) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 729161)) (node (node (lf 101715631349909) (lf 508967238280806448) (lf 101715631349909) (lf 101715631349909)) (node (lf 855780697969082534) (lf 123158187999296) (lf 855780697969082534) (lf 855780697969082534)) (lf 56629748359235) (lf 123709890977949)) (node (node (lf 4228112411) (lf 141304358953183) (lf 4228112411) (lf 4228112411)) (lf 9076653869361651826838) (lf 129207314784459) (lf 123710025179297)) (node (node (lf 125905692565667) (lf 3195173) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 123709085556937) (lf 135255501365414))) (node (node (node (lf 46731190509587) (lf 132507057873101) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 123159866671256)) (node (node (lf 32437673615379) (lf 1153054011328954544) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751783081) (lf 119860995244116) (lf 106114751783081) (lf 106114751783081)) (lf 126457663250626) (lf 9298167940976811278492)) (node (node (lf 8191210140627843104918) (lf 141304224686273) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532897448) (lf 7315497029) (lf 9445746397715736690848)) (node (node (lf 10846928735012546469922) (lf 3309873) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356211743) (lf 679955) (lf 7584161893)))) (node (node (node (node (lf 145138219417609) (lf 1080992019110461640) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3195211) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117023) (lf 134704738771141)) (node (node (lf 87421443301523) (lf 62129856929895) (lf 87421443301523) (lf 87421443301523)) (node (lf 11611234469) (lf 2064508) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 120410684874907)) (node (node (lf 2214830107) (lf 139654554501302) (lf 2214830107) (lf 2214830107)) (node (lf 12282388643) (lf 128658162139236) (lf 12282388643) (lf 12282388643)) (lf 128107668906183) (lf 105785658228184424664121374)) (node (node (lf 123708011454621) (lf 3178765) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 7449731147) (lf 486445941139210276))) (node (node (node (lf 647199) (lf 130307900137643) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 3342701) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260897) (lf 51682952757318)) (node (node (lf 3246879176145877762056) (lf 110620845065368920025317422) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 53332555767885)) (node (node (lf 12684894365) (lf 1153060609204256988) (lf 12684894365) (lf 12684894365)) (lf 101717107957927) (lf 1663051) (lf 53332689952801)) (node (node (lf 12013838499) (lf 3326229) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 62127843418185) (lf 61029808365607))) (node (node (node (lf 10134659219) (lf 68727060930661) (lf 10134659219) (lf 10134659219)) (node (lf 58827831894059) (lf 123155503644696) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744817) (lf 6510288981)) (node (node (lf 101715631349897) (lf 132507057856721) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (lf 5302181955) (lf 139103053766861)) (node (node (lf 6375858207) (lf 140754603131102) (lf 6375858207) (lf 6375858207)) (lf 35737953558553) (lf 129207314768067) (lf 123709890961617)) (node (node (lf 125355869642914) (lf 3162407) (lf 125355869642914) (lf 125355869642914)) (lf 139101174472861) (lf 1008921229322191048) (lf 135255433986214))) (node (node (node (lf 117108257235091) (lf 130307900350637) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 52233044189259)) (node (node (lf 10404368998033204142098) (lf 679987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132503030833321) (lf 128657088397396) (lf 132503030833321) (lf 132503030833321)) (lf 48933703852103) (lf 6510338139)) (node (node (lf 53328528793625) (lf 1157564759124345024) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 14832738507) (lf 6778806339)) (node (node (lf 100616656707747) (lf 3277117) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 14295916739) (lf 7047258153)))) (node (node (node (node (lf 11275534473) (lf 1080992018976014504) (lf 11275534473) (lf 11275534473)) (node (lf 3837174995301750325284) (lf 3178833) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866543) (lf 121510330671253)) (node (node (lf 86871620378770) (lf 69826572574823) (lf 86871620378770) (lf 86871620378770)) (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 990912328639266970)) (node (node (lf 2214830101) (lf 8389492796) (lf 2214830101) (lf 2214830101)) (node (lf 837769598262853778) (lf 128658296356966) (lf 837769598262853778) (lf 837769598262853778)) (lf 128107132035269) (lf 140202833862863)) (node (node (lf 1008911880453079196) (lf 3293453) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911276715) (lf 14027448523) (lf 134705812644037))) (node (node (node (lf 1695903) (lf 129758144315562) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3309935) (lf 128104447385737) (lf 128104447385737)) (lf 35738221944865) (lf 1777753)) (node (node (lf 119307280507029) (lf 1974385) (lf 119307280507029) (lf 119307280507029)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 68725987057693)) (node (node (lf 14832607389) (lf 1139544861982818492) (lf 14832607389) (lf 14832607389)) (lf 105015642841255) (lf 12175256455500821782594) (lf 436900847076114464)) (node (node (lf 801734203301724323) (lf 3195163) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723839311901) (lf 12396716465226540220488) (lf 495453140528414758))) (node (node (node (lf 10403111059) (lf 68727060930605) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664867) (lf 131951596797976) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 53332287234073)) (node (node (lf 7969822190145161576596) (lf 132507057660081) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62126769446953) (lf 119860189937736) (lf 62126769446953) (lf 62126769446953)) (lf 12027736546106405347394) (lf 123709890928797)) (node (node (lf 12819112095) (lf 140204243140798) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 1679437) (lf 141302345441489)) (node (node (lf 56627600613411) (lf 3326247) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429847708) (lf 1080987069898653896) (lf 57731273498697))) (node (node (node (lf 116558702747794) (lf 132507057823949) (lf 116558702747794) (lf 116558702747794)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 423388948615217178)) (node (node (lf 102814874558611) (lf 2007219) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080961229026328744) (lf 123159932829786) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 48933703852041) (lf 6510338127)) (node (node (lf 53330676293661) (lf 3162371) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 15906513101) (lf 6913024035)) (node (node (lf 127005875314855) (lf 3350935) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 981901281160872082) (lf 62129453998121))))) (node (node (node (node (node (lf 141841429446674) (lf 132506789404873) (lf 141841429446674) (lf 141841429446674)) (node (lf 819750800968704162) (lf 3293509) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405487) (lf 414379549934632980)) (node (node (lf 2080579607) (lf 139104127590573) (lf 2080579607) (lf 2080579607)) (node (lf 4094042157) (lf 1736788) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 120409073901723) (lf 16980549861) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159954952) (lf 6376087631)) (node (node (lf 106113677910173) (lf 3260675) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636650) (lf 1695823) (lf 59930162520133))) (node (node (node (lf 630829) (lf 59930565173323) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3342685) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 9002984002601856041108)) (node (node (lf 18143619768341) (lf 69826438324327) (lf 18143619768341) (lf 18143619768341)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918762827842) (lf 68725987057755)) (node (node (lf 6241624093) (lf 141304224719037) (lf 6241624093) (lf 6241624093)) (node (lf 30239992635415) (lf 138554169589866) (lf 30239992635415) (lf 30239992635415)) (lf 128107132035209) (lf 1008928926708908190)) (node (node (lf 2885984291) (lf 3260687) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 14966972615) (lf 1099008067021611172))) (node (node (node (lf 1812111379) (lf 62129722712141) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 92369177608216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 6510288969)) (node (node (lf 119307280507017) (lf 62129722499121) (lf 119307280507017) (lf 119307280507017)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (lf 1026937276964864197) (lf 123709890978005)) (node (node (lf 4228128799) (lf 8523595838) (lf 4228128799) (lf 4228128799)) (lf 9076653869361651925158) (lf 129206509478091) (lf 123710025212065)) (node (node (lf 1315106069726666786) (lf 3244321) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 11658900736126696652828) (lf 123709085573321) (lf 135805324288167))) (node (node (node (lf 7748434236364146507923) (lf 110016824868412175078228012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (lf 141300197630113) (lf 119311307448473)) (node (node (lf 17044376608787) (lf 1153054011597586608) (lf 17044376608787) (lf 17044376608787)) (node (lf 97318524526761) (lf 131954818023496) (lf 97318524526761) (lf 97318524526761)) (lf 113263121064130) (lf 9298167940976811344076)) (node (node (lf 12819095703) (lf 141304358904001) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 6241787981) (lf 8302034753247350751392)) (node (node (lf 56628003266595) (lf 3326251) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244511) (lf 5704933395) (lf 7047274569)))) (node (node (node (node (lf 13020446866) (lf 132506789388457) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981531652258) (lf 3227975) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691372703) (lf 117112149942421)) (node (node (lf 3691175955) (lf 9298240007368015970476) (lf 3691175955) (lf 3691175955)) (node (lf 7315365933) (lf 1884262) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 122610245066955)) (node (node (lf 981886983818403986) (lf 17114783975) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3959840787) (lf 138553498501216) (lf 3959840787) (lf 3959840787)) (lf 110514274869385) (lf 69825364451359)) (node (node (lf 123708011454623) (lf 3178761) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 7449747535) (lf 486445941139456036))) (node (node (node (lf 1679533) (lf 495455339819909162) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 3178861) (lf 97318121824393) (lf 97318121824393)) (lf 9371806279240076607646) (lf 6376022039)) (node (node (lf 3246879176145877778452) (lf 69826438324271) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 51133398294557)) (node (node (lf 12684861595) (lf 139104664527069) (lf 12684861595) (lf 12684861595)) (node (lf 252231819058266134) (lf 139654889193596) (lf 252231819058266134) (lf 252231819058266134)) (lf 8560262138234951729288) (lf 1843297)) (node (node (lf 6644097059) (lf 3195157) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 62127843434569) (lf 1892455))) (node (node (node (lf 5570224147) (lf 59930565189677) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 105563317338136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 5973286937)) (node (node (lf 119307817394325) (lf 508967238012370992) (lf 119307817394325) (lf 119307817394325)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 5302198343) (lf 121510733455565)) (node (node (lf 6375596059) (lf 141304358953151) (lf 6375596059) (lf 6375596059)) (lf 9076653868811560468630) (lf 120410416439491) (lf 141302345490641)) (node (node (lf 125905692598437) (lf 3227941) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 132505178579145) (lf 127558852591782))) (node (node (node (lf 46731190542357) (lf 132507057873069) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 119858042454056) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 119311240331416)) (node (node (lf 50031738740763) (lf 9445818463007429755056) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030849705) (lf 123159530176596) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 9298154428528259072156)) (node (node (lf 1318945) (lf 141304224555201) (lf 1318945) (lf 1318945)) (lf 105565532897432) (lf 7315628109) (lf 9445746396616225063072)) (node (node (lf 10847144907794660253730) (lf 3195187) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823350956087) (lf 6107586627) (lf 62129454227529)))) (node (node (node (node (lf 145140366901257) (lf 1080992019110461608) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786663433) (lf 3244363) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309487) (lf 119311307415701)) (node (node (lf 100615582834835) (lf 69826572574827) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992683) (lf 2080894) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 999920078253867210)) (node (node (lf 1946378261) (lf 2072701) (lf 1946378261) (lf 1946378261)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (lf 119310502125705) (lf 123710025195727)) (node (node (lf 123708011454617) (lf 3195149) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648939) (lf 6375989319) (lf 134706081112293))) (node (node (node (lf 647215) (lf 15839617226) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 3162479) (lf 128104447402121) (lf 128104447402121)) (lf 35738356228145) (lf 51682952757270)) (node (node (lf 88520954929301) (lf 110621361578709332567638062) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 117111747322053) (lf 68725987057749)) (node (node (lf 14832378013) (lf 1153060609204256956) (lf 14832378013) (lf 14832378013)) (lf 105015777091751) (lf 58829979623499) (lf 53332555735073)) (node (node (lf 11476983971) (lf 3227927) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 62128917192781) (lf 56631493189671))) (node (node (node (lf 10403094675) (lf 62129722662989) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744801) (lf 5973385289)) (node (node (lf 119309428072601) (lf 132507057856689) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 56630151012419) (lf 139103053766813)) (node (node (lf 3468267126628559306774) (lf 140754603131070) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4362543159) (lf 981897982156300482) (lf 141302345474265)) (node (node (lf 125355869667493) (lf 3211559) (lf 125355869667493) (lf 125355869667493)) (lf 864795044787617948) (lf 1080978823360118984) (lf 1908841))) (node (node (node (lf 117108525670547) (lf 139104127639757) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 52233044189211)) (node (node (lf 87421711769747) (lf 6577340466) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453641) (lf 53332690034767)) (node (node (lf 53330676293663) (lf 1157564759124213952) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399027) (lf 15906480331) (lf 6778806307)) (node (node (lf 127004935774371) (lf 3309885) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 14295916691) (lf 57731139051561)))) (node (node (node (node (lf 13423018121) (lf 1925227) (lf 13423018121) (lf 13423018121)) (node (lf 3837174991453258285064) (lf 3211601) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866527) (lf 134704470204565)) (node (node (lf 100065759912082) (lf 62129856897103) (lf 100065759912082) (lf 100065759912082)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 999919527894007962)) (node (node (lf 4093911069) (lf 8389361724) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 114912455598217) (lf 140202833862815)) (node (node (lf 1008911880453079192) (lf 3326221) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105015911276699) (lf 14027448519) (lf 134705812644005))) (node (node (node (lf 1695919) (lf 15772237994) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3342703) (lf 128105521225897) (lf 128105521225897)) (lf 292768064666533936) (lf 6510288981)) (node (node (lf 88520954929289) (lf 62129856946257) (lf 88520954929289) (lf 88520954929289)) (node (lf 4058562945784431853606) (lf 128655343566906) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 954875284611965122) (lf 68725718556749)) (node (node (lf 8117414157133615939732) (lf 2089087) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642742935) (lf 12175328513094859710530) (lf 436900846807679008)) (node (node (lf 1351717) (lf 3244315) (lf 1351717) (lf 1351717)) (lf 11658630518499585654812) (lf 12396716473473078771788) (lf 468430992672604198))) (node (node (node (lf 12013723795) (lf 68726792429645) (lf 12013723795) (lf 12013723795)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 6510288921)) (node (node (lf 7969822186296669536392) (lf 141303419314385) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11215908654132681343016) (lf 123158724870216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 113812943986883) (lf 139103322218701)) (node (node (lf 14966595743) (lf 141304359002353) (lf 14966595743) (lf 14966595743)) (lf 4362543145) (lf 5167996997) (lf 123709622460577)) (node (node (lf 30239724216359) (lf 3162411) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671898615964) (lf 1728595) (lf 57731273498665))) (node (node (node (lf 116558702772373) (lf 132507057823917) (lf 116558702772373) (lf 116558702772373)) (node (lf 3020251173) (lf 1490998) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 414381199000682522)) (node (node (lf 120407060603027) (lf 2023635) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880044) (lf 126458467762266) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 3837319128084159971396) (lf 8523620447)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (lf 34638576115755) (lf 14832738501) (lf 7181459523)) (node (node (lf 100617059360931) (lf 3178821) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 1744981) (lf 7047028777))))) (node (node (node (node (node (lf 1335443) (lf 132506789404841) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 3342661) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691405471) (lf 396363501956268052)) (node (node (lf 3691192343) (lf 9298240007368016167116) (lf 3691192343) (lf 3691192343)) (node (lf 7315267629) (lf 1785946) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 121510733439179)) (node (node (lf 120409073868947) (lf 16980549845) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 8523604059)) (node (node (lf 123705863954589) (lf 3293443) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205636634) (lf 5436465227) (lf 55531981545509))) (node (node (node (lf 147339658756124) (lf 59930565173291) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 3162463) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 9003002017000365523092)) (node (node (lf 18143619768329) (lf 61030076833871) (lf 18143619768329) (lf 18143619768329)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (lf 11953940561512800755778) (lf 53332555816989)) (node (node (lf 3394471143134332141588) (lf 141304224653533) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 34638307581975) (lf 139653681234026) (lf 34638307581975) (lf 34638307581975)) (lf 8560262142083443769540) (lf 1144037465621479582)) (node (node (lf 3422855203) (lf 3293455) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 999913480378728646) (lf 1062977070777794724))) (node (node (node (lf 3422724115) (lf 62129722712109) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 1245208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 794713)) (node (node (lf 119309428007063) (lf 508967238281003088) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 123709890977997)) (node (node (lf 6375612447) (lf 69826371108926) (lf 6375612447) (lf 6375612447)) (lf 9076653869361651925142) (lf 120410282221763) (lf 123710025179345)) (node (node (lf 95119098552483) (lf 3277089) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 132505178595529) (lf 128108608413863))) (node (node (node (lf 1220629) (lf 132507057873125) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 105564391079976) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 123709622395033)) (node (node (lf 32437539397651) (lf 1085497268139327664) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 126457260597442) (lf 8265136760400524181660)) (node (node (lf 14966579351) (lf 141304358772929) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 7315529805) (lf 9445746397716005191840)) (node (node (lf 56628540137507) (lf 3178801) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 745555) (lf 7047274537)))) (node (node (node (node (lf 1122313) (lf 128108474212521) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3342663) (lf 1384489) (lf 1384489)) (lf 140200686117047) (lf 121510599237829)) (node (node (lf 3691241495) (lf 9298226494919463764140) (lf 3691241495) (lf 3691241495)) (node (lf 3984766962290204688420) (lf 1917034) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 14161633475) (lf 122610245066907)) (node (node (lf 981886983952621714) (lf 17114783927) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11289668611578869858322) (lf 139653010145376) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 119311039013063) (lf 8523604047)) (node (node (lf 106113677893785) (lf 3211529) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 5302214727) (lf 468429893160960036))) (node (node (node (lf 13691617436) (lf 486447590205374506) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289447) (lf 3195245) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 5570617367)) (node (node (lf 3246879172297385738248) (lf 69826438291535) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 68725718605901)) (node (node (lf 14832345243) (lf 139104664527037) (lf 14832345243) (lf 14832345243)) (lf 279253966913847318) (lf 8560262142083443769480) (lf 53332690051153)) (node (node (lf 11208532131) (lf 3227925) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 62128917192783) (lf 57731273252903))) (node (node (node (lf 3422773267) (lf 68726792478797) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 729113)) (node (node (lf 119307280490633) (lf 508966138500743216) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 139103053766869)) (node (node (lf 4228112407) (lf 141304358756543) (lf 4228112407) (lf 4228112407)) (lf 1515577) (lf 129206509461699) (lf 123710025113761)) (node (node (lf 94569275629730) (lf 3309861) (lf 94569275629730) (lf 94569275629730)) (lf 139100906021021) (lf 132506252353741) (lf 1108013067185733798))) (node (node (node (lf 1243008891927830546) (lf 139104127639781) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 123159866572952)) (node (node (lf 50031738707987) (lf 811091) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 9298167940976408625308)) (node (node (lf 35736342749213) (lf 141303419248833) (lf 35736342749213) (lf 35736342749213)) (lf 101717040758936) (lf 14027432139) (lf 6913040483)) (node (node (lf 10847144912193109418018) (lf 3178813) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823350956079) (lf 6107586579) (lf 62129454227497)))) (node (node (node (node (lf 145140367032329) (lf 1049465172316979368) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174537) (lf 3293515) (lf 31338833174537) (lf 31338833174537)) (lf 105015911309471) (lf 134704738771093)) (node (node (lf 100615985504407) (lf 62129856929871) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218155) (lf 102266795671606) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 999920078253867162)) (node (node (lf 4093878299) (lf 68726792364093) (lf 4093878299) (lf 4093878299)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (lf 128106595147913) (lf 140202833862875)) (node (node (lf 864779649745649816) (lf 3244301) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399648923) (lf 7449731143) (lf 130307766132933))) (node (node (node (lf 148439304618014) (lf 15839617194) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222821) (lf 3211631) (lf 101716705222821) (lf 101716705222821)) (lf 35738356228129) (lf 48384015122454)) (node (node (lf 84122774184073) (lf 110621361578709332299202606) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 53332555767837)) (node (node (lf 12684861589) (lf 1153060609204125884) (lf 12684861589) (lf 12684861589)) (lf 105015777091735) (lf 58829979639883) (lf 436900847076180048)) (node (node (lf 12013854883) (lf 3277079) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 62128917192777) (lf 61029808136231))) (node (node (node (lf 12013707411) (lf 62129722662957) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171377) (lf 5973385241)) (node (node (lf 6789122479188201341064) (lf 141303419347153) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 6912794691) (lf 123709890928845)) (node (node (lf 10805829787) (lf 1153061708849987774) (lf 10805829787) (lf 10805829787)) (lf 3825655849) (lf 1053955576194228418) (lf 141302345474257)) (node (node (lf 1368103) (lf 3227943) (lf 1368103) (lf 1368103)) (lf 1135012671898730668) (lf 1080987069898670284) (lf 62129454243941))) (node (node (node (lf 117108525703317) (lf 139104127639725) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944579064422562) (lf 131952670539816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 423388948615282762)) (node (node (lf 102815008792731) (lf 2023669) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (lf 48933703852101) (lf 69825498701915)) (node (node (lf 35736342732825) (lf 1157564758318907584) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399019) (lf 14027432133) (lf 7181492323)) (node (node (lf 100617059377319) (lf 3277119) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 14698569923) (lf 7584161865)))) (node (node (node (node (lf 13423149193) (lf 61030211084387) (lf 13423149193) (lf 13423149193)) (node (lf 3837174995301750325256) (lf 3342673) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551833775) (lf 9003002018649834406084)) (node (node (lf 100066162573463) (lf 62129856897071) (lf 100066162573463) (lf 100066162573463)) (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 1810525)) (node (node (lf 6241394717) (lf 68726725247036) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930791) (lf 138553901154406) (lf 34638441930791) (lf 34638441930791)) (lf 128107668906181) (lf 140202699612367)) (node (node (lf 1008911880453062808) (lf 3162383) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105015911211163) (lf 14966989007) (lf 128108474179749))) (node (node (node (lf 13825851550) (lf 1941613) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289417) (lf 3252619) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666533920) (lf 5973385289)) (node (node (lf 101715631349911) (lf 62129856946225) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 1026932878649893058) (lf 68725718556701)) (node (node (lf 1302559) (lf 69826438225983) (lf 1302559) (lf 1302559)) (lf 135802505322663) (lf 12175328519692063703115) (lf 436899747296051232)) (node (node (lf 55528088969251) (lf 3277083) (lf 55528088969251) (lf 55528088969251)) (lf 11658900736126696767532) (lf 114912858317001) (lf 495453140528185382))) (node (node (node (lf 14161207443) (lf 68726792429613) (lf 14161207443) (lf 14161207443)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 5973286937)) (node (node (lf 7969822190145161576584) (lf 141303419314353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124826914795126824) (lf 125357748158536) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127007083520195) (lf 139103322218653)) (node (node (lf 10671579287) (lf 141304359002337) (lf 10671579287) (lf 10671579287)) (lf 4362543129) (lf 6241755211) (lf 141302345441441)) (node (node (lf 56628003282983) (lf 3195179) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 696403) (lf 7584161895))) (node (node (node (lf 1237015) (lf 139104396091597) (lf 1237015) (lf 1237015)) (node (lf 4094009387) (lf 1523770) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 423388398255423514)) (node (node (lf 120409073885339) (lf 2023603) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880040) (lf 131956025983066) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 3837283095438648967176) (lf 6510338079)) (node (node (lf 10625612834976808796184) (lf 3195139) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638576115739) (lf 15906480325) (lf 7181459491)) (node (node (lf 127005338427555) (lf 3195205) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 51132995625029) (lf 132506789404901))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eea6a3c6510b6e1cda6a2c0d1018e01926a1c5df19a135060be87389a7f0b6c10f4d3d8c8234ee2ef863499c71dc46714d3981be34de03f86349a6b021c31a4d3385b62322698c4a10c0534be2ef86029a5b22544a04d2b8d9e1a52694c77110821e32693c7f117c5264e013853b1422264a692c30519b5348e10087d29a4308043e74d1f8aae1a7268ec95d1269346e2ef86049a3325744994d178aae1a6a68ac8a50f71344e182832a9a2316dc4634d0f8b6e233a686c8a50f75342e24f878a9a13125c26485009a0f17a44bd4d058de21a52681c08719f5340634f893a99ff212448d4cfd83c21ef267dc3e1065533e63b8884b09461e2a5c7c77110821fac3c5497f948625fa4c0c98109362e3a67bc17b1343268401b49e5898e18da4c5c9e50a76262c50c4cf585120a0c2214cf3810e0cb2678c8311056158429d4cef914a31ea676c17d0e7933ae26887bc99d3075c3dd4ce7837a20fc5f04ce58dfa2502671c84119a53386350860299bf20243e44cdd9326009a66dc5df11e93366005855699af0eb448e4cd58d6a2462669c7f1199125f61ef83a292f725f44bd4cd189a218ca667c8491231333641f89189997210c48c4cc989421e2a663c0371166269c5148a3a998b14e429a8b729423290450843d9890e15c426143d787b200a41eb4cc38be21a5a605c90712d63304600887f181533064838937126a1b8c6264c4f8b9e313a65fc363197b07ec1254c0187a6300265dc57b0aee1e8a65cc1ff0f9532de1b18344996732cc65ac6dd110624ca659cc0f126624d436f8c009963160401786df111d32be2be84bc995b15f42614ca1994232b453487ef15bd32b63fd87ed14e132866508b14995332944418885195132ae652888110fe32a65c4802f194f0f4c49b4ca5926624d41e88b88994700440594ca195ca1fd453b4c9f993e2b843fa8a72993f1f6c3ee8a6897131b545c44c9d8b3623aa64dc5c711d532662078956992f199c3b54c9589c21f22649c2ef0859324640287ca986b04d42c08c34991f0bdc2344c8d85da23aa645c1f10491322641f87a2990f075c3e94c85898e1f4a641c3e11903075c1944c7f87ee30a263ec29f005d31ee1f6894298f3075c3e54c77907e232a63ac6fd18e70fb44a24c7182da037a4fbc0370802269451c89f693e3290c4f84c6f8e0e31b61f3894498d71ddc3ef8b68986f162c61b4c6982fa02ca513ca41144d319e1758466935300dc4c589a898cb16dc39e4c63820e1a72630c5b70a09317e08383aa98bb0f2c49b4c5b90f600ba62cc8af1281315e380894698ab20fc48d4c5389721e8a628c87f11d9313e43d88ec989b21fc61a4c4b913631263b787b8988f1dbc3de4c4588063062621c1fb0f9531061888419074930fe4588942987b0b2401f4c3b898e1ee261cc7010e7a30de2c68940986b22040174c33896a187a618c305065126e652089b8985f1bc44a24c2d82d210aa615c9450b32250a4ddca431375309e1888c2698531bf44a24c2787960e92612c3df1289308e3198597128130864508940983f1c1c4a24c1d85ee11ba60dc7150aa21a6260cc311068d305e2e488e8982b1ddc3dd4c13897600ba608c3b31239303e442802e981b1bc44a04c0b8dc224ca604c6f71289301e2f88c02980b154c34e4c038d8a1a5a600c3d1005d2ffe44d894297fb12b40064bfb8d4a2472267c4cf0f71275e51f89d697f325844994bf790de24d25fac4d90c6616643dc4bf3898e18ca5f8c9a3141b28fc5064bef8eee23d25f6c4d10a012fae452894297d325a44994be78bce1c1426c863293c326fc51c89e097cb1de42f488f497c712843c74be18ede1e325efc5e111e92ef62b98bbc97bb284452089fc97b71ea43d2857f10fa00ba5ecc7a90f4a15fc25e4bd784da20f25eac771108220aa5e9c48b0b421f0c272803f0aae1734161857511cd2f463b8884910512f3e0178543007d2f362a98bcb84da00325e4c77110612f1e2ba8297005d2f160eb81ba9787099c1d54bc191262c1a5dfc5750d352ef62ba8932977709741d34bb9892612425dbc90512052ed64ae8952976721043c54bb1811e02345aa4baf90822eb644988c6975704ec1d24ba9874a05a434b4ba7820e1a5a5d2c40707492d3e5a786069747131c2d34ba189361e2a5cfc08706552e760f083289737160441a4b9991ee254a5cbc3a511fe25525cac72117271c7c01f4b91921a240a5c7c97f00092e362fc8b8b8bee00325c4c6d3005d2e1e1e78b66970b0c5c5c1c31900192e0641b883d05462dfe2ba802e96fb0b240dd4b7b837a06ea4d0c9a116f3009c4cac98113292dde44987ba92f725ec0024b758aa620ea5b9c005004e25ec520899296e31fac3c64b6d96da267a5b7ca1116db290450d4b6b95ba2da626887b896cf21dc43a802e96cb154438f869496c7241c49d4b4791fe2d1a5b0c3f712852d7e2508adc96bb23e45adc4dd16b315342484b57873e1a5a5aac1e703d22d4e002803712fe290c4d04b51934200da5a7c07f00ce01925a6c30511e92d2e2438834969307d43e74b4783f61f3a5a2ca8d0fbe2a425a1c35d14c52d0657887df15e92cfe31d8b310c3e12e459ec6470c962b7259dc64b15352ce653e8b3786aa2a0259acb3516221f7c58a4b358fb21fac58e4b338c8e2c12598c6410c8e2bb2597c12b005d) (ReplayFast.packedGroup 6 0xc540064cb38be212cc625c5530921309e41a82971079290e0be835b0885290614981ce947f0c141f08351173928e60e08be0945f25b46594a298c7e350a510c7d71895285e4888dfe9427100c61349fb857e3ba2013c9fb004d00164fd800493a327ec4e849db93f6276a4d9c9fb136500de5148036930f28a44c34a039452285a4ccca391331262651c8988930b28e44c249ed9472280a4c1ca3f1305273651f89cc936b28fc4da49af947e26ba4c8ca3f13210c3e521830e93bf290c51749dd948628824e9ca431425272e52189de935b290c4e549a7948626b24d2ca4113b9267652089d2861f27b41874037934e00da4ccc9a5006d009e4ce8026932f265c01349899332009a002c9890009261e4c38004930b26140024983930600123e8c3590fa137e63258df899931f6c6644e1380c2384a68fc5f91a3d35962fc8d64995725ac6554ddd8ede3772635c89318d5382e3eb8e0a9bff0c4c6ff4e4b92223b9a704c9111c11376e1b28dda9b870a4c7254d69921e35a24f2c5711b851f463278087065e0cac0eb88f313ca1f42776c64f1a693bae478830703861e32774c29105f93b9e1888e089dcb04ec3778ee3805a0f7261ac96b18693b8600c80de9dbf22544a14edd8aa21a5276dc551107530d61e58c3508e13b663b48763032a19b276bc4d11cf13b5643489349da7063c2384ed18b3e23aa767c55110693b361ef8c289d97154472f4ec9971a1a52763c07102793b1600c852e9d8715442d34ec18e063842737ce6f15e92fde4828bf69d7f1bc43b24ebd87fa250a75dc6fd1a593ae600c80e09d6f07341264eb5839a00ba759c70712813ac6419869a81f703ec0064eaf86320e92756c24f10553aae094846a9d5324344aa4ea783ae3932752c25d05953a8e25684909d4321c441a85710f453a7e0ab83a49d3b058c1d24e9b8b9e1da261ac935186a24da74cc86b10da00ba74bc2650745267e4cf80369d2b23dc4ab4e93852e09c2748c4d11c3535562688d549d1f16a439e4e8d8de22562745c16d0e7d3a26281850508ea12a2743c2bb05720ca2742c3ff1d071c0c4a24e81807e39ee5c28e7a9cff06c41d14e7d8916139273dc1010749266e0138a29133539e63838e778bce18ca73ac8ef0f1539ce09c87649ce324041d2410182020032737caf31cdb210c48d4e6b8d4a2baa734c8e50af623aa733c6f71a5939960c9846c9cc71dbc5774e61920a32a24bfc97f000928165148a049cbf1a7c34a4e5d8d4a332a72dc2dd132b009c4ca89e8940328fc5004e59855a0aac1944e5784d60e8a659c9051965395644d8ce49ca728744ffca4313fd39461e589349c9f2ec431a4e4d927e18e426387cc9c9706c40e94e498032035a723c055025601ea722c1b7036a0e8a721c4c70f9139066728aec9c7f079c3bd87ba9c7b1bdc6b64e3b8b762db65b680369c7309b41d14e3791361dbc3c688c90f7606f471ac2cd03ae090a719c6a51ab1389e24984c71c4d38c60ab8129033138be0b6873c98c7318c0064e2d800e026a715c24f17a938a62a8803e9c37386c3dc4e278b5214a2712c8c9037a0b341214e23875a246a710c8531235387e35289189c3b179c5754e1b91de18da70cc96f0ba223aa70bc4b70f4538561d583a3025a2e0262dc86f106d222643e8c5a910f221c01688889c27018c4814e1185ba383e01b899f13cd28265208a089c1b1e343c987730949382e3b7889b0f7538260fd83449c0f1fbc6994e05860a0fdc1c34e0396c2250c700c3e7153137fe100834c9bfb00ac014888a884f1a541518425825a2ef4017434b884e00e42124343869623fc1a14dfb9222310a6fcc4d10c7137de04386389beb1aec48e811d0e7137ce1ff8df18e222512690c9111a411936043864d0c6d37be272859d11cd37b637186e1005d37ae36e86df005d37a62c486329bcf116c22583449bcb00ac01683d49bc705a42144de18b6e224c3f08843118d377e31e8d2e9bbb1f643de4ddb881a025c1a34dd9957a0ecc5684dd78af6174a664c76f199137561828dd387c20ca26e8c1c90f49373e20d89549b9b19442f08d309b9710844ab4dc98012002c6d14dc78d2e1a6424785569b8b1dbc3b88b1a933f29044cf4dc3890e155a6e0c137189936fe4ad8953081225e251aca41146936f601b8091134a28e44db4dbb85b6233a6dcc687120536de188834c9b6b0b6c2204db38eee22946a44d1f8012016c68f4db180c204226d7c8c3088136b625084fc9b570da42334da988ce369e1ef89429b4b25746ba4da38636240a6d0c1f50f95367e008821c9b3b00442804d9b92221f226ccc4c71b2f179c37986470c65365644d8d8a9b2719146c8c4d11b1f16dc27e4d8d8de6354a6c5c6f7128136261f389428bf7001c00585fa9b0f202c4764d858ee21e326c1c8030f450c9e19387be9b030cac5d883289347268c01b4d7f89a218da6bec3df129135ee3ff87a29af301fc06b4d778efe23d26bac90d12a535ce43c8d1c9ae3179c31a4d6f87be119a6b6c8a5128135ae1fb89449ad3258464c4d678bce1bcc31a4d658012041c68f4d63907e358634f89189abf214c3c54d5d8d3e24726adc8f10f75356642989189aaf224c6aac7770f71354e2db86590e6d35461ef89549a9f10cc39c4d418cba35026a6c83f0f152fc65f880369a97226c4a04d4983c2)) (q (ReplayFast.packedGroup 6 0x25fa300c65315260f7c1fd83f707f20f9c53e8a811cc22a2c3f98d852072291c82783610c0206fc0e09048a09f1c0461b89410e6e2284455869f15222a3c826c869106a152c825cc0112714126329899f16a2400c82490410c09412603680692063337424c897e9b0b39845458671194a32ac7c9883f15222a3c3b88895171e33e44148d2d0936164429d878393a62d42300ca9307ce2a047308a8b0fe60fdc53e83f907f60f7c3298d852072291c30086fd1282177c30286b70f0626062cb86328f072d4401b90311302276451d830d0f0518063f9865300d218044c08b510e0230e405286349303411c47a878f06162602823c7750ee625fa81cc8fb11ee0d9481c4d859cc22a2c6528f93107e36145475045914a2c22821cb0b112a2c22820c5e30bca25fa81fc99f16a2268c4c18cdd2006126281ec1b504dd40ee56b83e1155940e61a3807f206f1bf469d50358942181a3c1c60711ea1dc43ba876f0f0607bc45982d7043540ce15782b9043540be1d6902ea063267c5a88cdd2006128c30444998bc61264301502f81c60e1a816cc370e6d40ae2508792a053226c56749e181e6278412c5027962a2254589502584c620da811c175087d4086008821ea03f272c5a8501d90ce405a80dc8730f5540660088504a02f1ffc3d2501590aa16d4463500f87a630045de857f0d36403c3134427926e24cc21386969f273e3c36986d51f25404e5b38934a023168c4f2500f80aa3cba806c4a11505402e3bd8b52a01322b44a15007912a2d82802cb0711362c2a801c6b70d662de2300c8ef0c021e3a800c89b16c13ffe2638a209ffb178c2f2897a9ff71acc7ef4be38fea2f8a32dc5b70cb61cda7fcc5ef13053fde6368acc9f3b241c7ce4ff590c6009c5194ff387f625127f8c895118d3fbe3fe8ade89e313c427787369fdb1df47f5c5ed11e93fa60bf873e9fcf077c0ed8b529fcb35b45834fe3910a24d27f0c6a31fbf16c439b4fdd82da11b27edc7a90f460a840e74fd990f2238a7ebccbb0ba53f5616d843c9fa7088410f81a303dd3f4650489fc9f9724244378fcb1bda24ca7e6cb230b6e2b8a7e5c885121224d47dec295106d3eee5088cdc9efb3df47de8a93152a3db47dd8fcd151e24144a28d6b128234b41f38a7d114a2a445408a8d10f2239448887cb0f4a0bd410081ce9f772a245438fbb151e24144378835126624d45de8fca9f9f129c03789b3140d3f36482886f126624d43d1857d1f9704ec3734fc9840a002c0d78bd89f8f3f1c576863f15b93f1e31e864515b13f162d589a09f870fdc5ce49bd935e26f27e0c3f706553efe43787a29f7b3df45498a9515122a1c7d489091f3a2a3c6058e6715213eee6c58895114a2a443ff8a8c9f731fe416d8d0e85a30b444d04fb78be612cc2484f7d9efa2a2a7d5c2d111993df61b98f7d1526241c7b68a9515122a1c78085e71f56362c47a830b061a18cc31a89450b2e053c1fc837f134619fc23e89829f6b0fec1fc89a09f67179c47a4fb18ee223d27d7c98513613eb64ca82e09f571dc45478f9d1f532a047d3c3e718513e960778b729f4726bc4cb4fa1809219fa7cfc3f91282165c5f884da9f3b3e3c37186e11f272d9c60089349efb29fc7be8a8b16622a142ef8a89150e18cc7c986349f37129c0028a069f33251454a4f938d42181433b86030e72046c021847d0aba12847c98a609eef3ddc0784f97930626f27cac49b09b53e4e2c78f9111ea0c2c4c18f85142a265c3ee853d109a28e27c8c76f0eea3e127c7c933126e3e361e98b669f1726d44d14f8982fe3e1e4c489c69f0b163c26d8005141d3e0e3598f818946180a7bfc76f11e93df65448f7b8de62a1a7bccaed0de62baa7bbc9bb16a13dd6540835d14c13dce4a283e715013dc6530835714f93dbe6b58a7c9edb3db437e870715f53db658786f316053dae12f88389ed3167c2d2852e9ecf0f841d9843c9ecb09b470a4f638b6a16bc4d04f61957a2b447afc3e1070d3d7631a8a59010e2a9a7adc5190a3e239a7accaa710922a8a7abc361002208827aac15d03313d4e444802f09761eaa7a8c1ff0fa53d3e1368e99106d3d3674c88349e9700f42d18f49907a309c1374f47900a1f227a2c5a50b4612427a1c167013d3d065258d6b14913cfe55e8d6b154d3cf62cf85d89e7716942754d0d8eee3432793ce011e4d3ce61f383f7153138064a28d6b1c013cb67968f37964e212458c4f359ad62aa46968aa69e672c9c5958b211e63224c4144f2f82c60422796cb271e4a2c62795cdc51e5321243c54f27955e31cc54b4f258ee21e2a78dcf1b1646212458a4f199de23c62791cb1914f62c84556876f19f91c9e01c87288e471c9c01d87229e43234441a4f1f82ce026a78ec16701412f065e08b089e37210c4298b129e3317c448484b30aa6189c41a8c270d3621c45974f17858a00fa78ac6470c9e294a787cf0f12313c4e78886eb0c3d3c4631281390c3d3bc63668ef09e1f2a243528a869e1b0bec14e8f0b852220da784c487095e3be2783c9191e0b214c5454f038f961f4c289881a9e03191c5444eff8056042277ec76f03c23bee47a87bd0c5e0cb277cc835184e224277bc8371deb1eac520c1b114813bce2f886250c4615f4778c6830da2309c0174eef8be2154c2a58683097e187a774c3e106a210f2773c3131bff) (ReplayFast.packedGroup 6 0x2a5454483731ad625144a08d2d14fa0fec1fc889b11422a3c7808a8d21861ce454390bf0bce4332863cef30c0229846298a8b0fe642a44b58a91085e17f454a8a8906e644846b58945128234b453e83fb07f2226c4508a8f1e022d4454690c3225227fc5438565117a1a9c8634ef38c0229846298a8b0fe642a44b58a910bfa2a2454a80a30cba3bcc37e902d128a250439b8739214a16d445e8179225f27fc863d12f16f13bce5448a950dfa18045308c5315161fcc854896b152217f454a8a8906e635ac4a289411a5a29f41fd83f9113622845478b51151a27fc77990c7150e1a9c3518b7910ae44be0e08e0ca1532a547d48a8898a72a245308a950c0242a47ba835d06c225ac5488f0118a62a0c2db912da25644a65448a952242447a854ca95151218048548c53150644a4548912b8dfa354a894ca95151225ac7d45127950e1b3c892c697224742d431350a9952a2a2453086012152314c5418659224231b4540896b152216dc88f512195121bf454a511f928a250439e83fb07f2228408f90fc98a7314c54450a98d3e1e0448385fd152a2a2432e8c5315061ff400890a9223e2a044b58a910b6e140c80c8475092615a425489ff2242189c03380b30e6225144a090992149448654a8a892206251485190a4a23f0f9c84750a98d3e314c54187fd075a04948558a8f223e2a4469688950b6e1c044a188cd05ae42a288fc87916c5314e48386fd185225041f38a8112d62a44696889b151e2a34437880118a5447626884fca23726444cb51198e6e051c39f51178bbe2be288ac5b50ad6231a889c5e10c0544463be88f4a21f1324880510d8ede2c82867d0b5219e189a885c2ad043d442648385f10d9e188a883d0bd030144162ef8bf2a20717c47b651018bd218ca87fc2d710b6232287ed0bf0e7943ee06e80df0262066a87cc1d71c1543de03f8d3aa1eb177c319447f88fe136a879c313001943c641a89270d2931c639e807f18e143be2ce85d6a1db01141c650eb8b42155a860d0c10d2943a643387a2a1cf1eac520883aa1cb29043d250e38b6a1cda870c5f9062a240a86fc9a504b143763ff88790f49433635390cca1b71ce439b814302fe16d47c350d98c8a16dc6a9811f0e79435e2648482a1ab16cc42288c6a1a70c4c48150d1849e0e12867c4b90cdd43360748678a19719e42af867ea19314f433f50c39222241c2f886cf218e240c18a831321860032863c911120e17c436789030d2a0c5418990c58aa60032779c96b0e46244448385f10d9e240c18a8313001a154c78c883d184e1a6c13790b504063c0c7794c8583ae3212861cf4b0aa61ca4860c1630d3542fe0bf90bd9332271a85dc73d0aca1ce284cc7fd0022426285cc2030fa542de6cd8b10a16b04ac02a8078a16730045b150b192122c5a857c1e1186142b634f90ab920a21bc49d50a9927e4294463856d16f1418643787aa9fd3093c41b46018c022a548308a89150e1bdc4a283e707f20fec3528f0f123a0a341db8fe90cba427a7f4cfe91511429e1da891b05020e127d5c8a31f5542961fd83f916a1428e2d584cd0a05426661b85970a05423642f8a389f830c147e050618c020dcc54a908d150a2a2453090610cba1bf46b589451bea29f41fd83f907ce2a0484f869f0d72428c5a88b79076a246c41f885f10a2216c143828b21322a2c5478a911eae242441b8a831482202c3d250a3952a25044a283df151224542c28c3918b2165c45588a102da2a345478a9121460eb448d883f106e0a541ed812d19861ca401c8167142e09ba851c46d05de0bd401f863900fe285c1378837107a3a642a980f9001a428603a813ca13f25141fc83fb123a246439b902d076a159c4d0509d870a0e2418680f2a13719948345061948e42345428a8921361ae435d86fd1ad6251453e83fb07f20f9c54083651e0241845bc8279076a246c41f885f10a2216c5458a8f1522242441b8a410f561e947a984b90ffe063c03b801f150635e66bc8a8ca1372a2448e891918220ed41db86fd128a0fec1fc8fe99e023fa284cc7d50fe61ff45458a83212f2424629509598522a22849c56f0ba542461d9908f82fa10fa846ca890d6a194c48e8919182240b41d683b5076e2a048468c289fd340b44cf90751382159c7f4508d907e194c35a837307be0fec1fc8b5116f2216442785670ad62a44547873f0c0605b4820846d03420bd4177908b84de20da735c6b51cd54226578889b15e9421e0a4804901e542160a781450161420e0a986fb16a142063b787dd0f1d41fe360898914453f7e35c8fde9af335e46fc507d8c7218cc0268090a0f7010c2f58634a0eb2de483a8b50a0f30bd44765077853604441ed50758e0240b461b90738d7241c67c4873ca0df152c2e9506d89721e9a835cc370e7541a648484b90c3d419e2f580490c694196259861e83df06b40f75063937e03ca830c9c316a230dc0bf873ca0bf051439c505d93723372611c70f184540c63878c58a05b1c048164f7d933e40c45a8460186e63df454a8a930c022a142f886cf120e109c3788f73201f241c3678933126e17c48078426a0b71dc454750599522415e44d8a8ca0ab2a3c829c8951521414603680b2a09f24dc49a8885171118065448a610c0230a281cc17d148d3616329899f16a2400c82086050c06128c24d8cdd00d6))) (q (q (ReplayFast.packedGroup 6 0x30863878c20a433021c056521785d60b2a8aec1950ece1da4333915ca42b07dc2058342a42720cc1d352118ee623d2907c3fd1d0e250a906c26b106d482e3788f26a4130fb419452078f0a2462902c5ff11e91e1647a87850c05480e3b88cdaa40316ec0bc873ea3ff179c33b51fd832a11ba8fdc30319b547e60b48163074d47de38d8bb4a3eb05b406b51f38de235aa8f8cffd1392070a8f7c7730eea25ea8f6c89b11913ba616d8ee8a3d713446ab51e98bbe479e3218d34a3cb038406e81590335478e4348834a1df14b48778530a3c30cec3e951df8f7a02147f351dd8946126c5b951db8b461a6a8ecc1610845475e0cf81970e96056c4ab51d582ba066a8e9c6fd1e4d474642f83b9123d473e4398871005d47360f08779065a472e0468982a39300ac014888ea38f13448e2c7e90f79470e246859d09d5470626b84d916a531f649a89330f4a04ec63e51bf879a0f3c6f6802f0afe24ca8dec0ff0d3546ee3788632a373121427551b78c921bec6fb51b5825e0ea28d9c297075146c647f83a5235f0eac14a83dca35b0e9414a83aaa357055c3b251a9856206a412b51a785b61fe4466512f8b7244bc50e51a58656463c1f5899ea347246c48c83bb0772159489b51a182ba065a8cfc419074546762ae84a4a33723e434b869d027615cc017519790be246a8cac76f0fae226c3dc889b128216548cb8943232a054c3eb876f10a6231c4cf8a1b0f1616542b186fd0b7146665bc9192a32f226c3eb876f10a6231c277878aa32b0adc70551938b2a46460a98b50a31f0cac15b832ca31b17a426486369827188c312813b1825462e40780190a592dde3bb8b76a3131e643cf85828e171c2c62c5187904e0e2a8c2c4930c3d460e25d8d7aa3032414499517f8e1625028bec5cf0ed945ee0ca836501c145e62f08678a2ef014c03c51758cbe40628b9c2f511d145c64b48936a163241c858516f834a09f412c516d8fd629c28b5c29b05f545a642988c6a2cf24248ab51658d7e1af47da51638d5e1ac47da51618c8243d28afc1950ecd45762cd85d4a2b70a8c1ea51598a16121425f5141a2822d428abc5f10d8a188a8aac48b0b4213928a9c6df126d45463b3876d0b3e17528a7c9411a5a226c58d514d943616e289fcf8f0dbe44fa8a5c0670c0d45261fc91479146250a607c883181d451634f883f1271450e24e84fca283411c47a4d158eee345289fcf8f202644f61e88deaa277241c36c8936a273263400a51378b7244d60138a1ea2672fdc1e98a2ea26312743548602a0fb192c83e512d9de62bc2894c6610d8a17c483451278c8a447e26890998f723ea647786329f4f18044f38cdd1af31ae442c891893cf1aec4dac3b7123918061da821d90b6246a0f7c1ef122a2a54544860112ea25c437e821c89530abc15c821e843b251454486fd04390b861da891a843b0fdc53e83f907f622ec2178a8914c208742768659003e37d484f8fdf0d6a2a141708a4720ea0d9413c83b5123620fc428885f151e2a2c484883714821e947a987ff00ee063c6bc42e18ffa19646fa909f0d6a3f7c4a08011213242941708fb513fe0ed4268891b0c66140442f85e9095108765308a831f4e250454183f907f610bc544821d06c2291c7808df5213e1a7c35c86b50d4a41d45428a87076a19942f8891b20d2217c54542e19bea427c35c911e843b2a0c1fb83f907f622ec2178a891f52449c457899f134626344f389b5002a44a410f821d05060b82894c7b71e0241f2893ca4715060fdc53e83f907f622ec2178a8d224e267c4d1898d13ce275c00a8fd305c20084012911ea24f244440285850f963d1c100820309be003401f83151bb53ea632e8df5213e1ae435a8a851f5222bc7da83b5123620fc42f8a8b1f5b202c84b4fa98cba37d484f86b907ee29f41fc88bb151a2014488911f1872165c7d487cb03ae18e4053821d05063eb288fc3f907f626a47da8a3d076a22cc824c85112353ea632e8c390b2e1f2c0eb8639014e087a7d3c3f714fa29843f38a8d12221fcc54587d515121f2c78082011bea427c35a8a851f3f12e44848fda9a8f0d6c629c17d088107be5498a951512180462981ef1f522a245428a61085e25ac54886fd0b6e1ff43298ffb1a8e25144a086b7223e22847da82d71eae0a2c46741ef95122a4c6298a850ca6298454a860103de3dd41ab836112d62a4437e894512820fec1fc889b1142268c4da8d3b20fa02440008f9e83df2a245498c53150a194c5308a950c023e9c61483e7150225ac54887f90dfa0fdc1fc83fb150629844a0889b1142412485289a3151626d44eb81ef0bbe41f4801860308ea3e7a7d3ca891526314c5428a83152a18047d48a9312d63e9c548512190ae23227d3c6fd1f4d43963bd81db0f75412644a889b151e3bcc5464fa794c21fe43298d6b128a250469683fb07f2226c4508a8f16a2268c54689d71de62a2c0f79049200606fc3ba8737117a1e320f7c2d710ae070410d81ef0f193bce482886f1002439441b4c5394c2314c54587f315123bcc32c84ed152a18047d38a8112d62a4440d85b7225a2a242db8907152a028c00890190a06124c26391210de21bdc8819126a24335ac4a08a7d1136366c5464fa795123e9c54a50c78c3e430e24390a98ae212fa779c601215225ac5488a89152a3bcc86386fd085e) (ReplayFast.packedGroup 6 0x4ffe4cf84d9236d4ff621f8443055a0b7a9fdc965081225529fcc7d917c139d673a8602a7a31dd49e853f7a6a222e29fac841118d4fce2078cb6a7e321044644d298fd634a29f7c90d19214fb618b83a2a7d722c44a182b727b9465e1da9196a7d3124c3c54a05940a27aa9f3c56d0ace1cfa9f2c28505bd4f8e38193e187e225129efc1fb10354f763b787baa06f18f481b53db8d4a333a9ecc85719b94f5e4ba88e8a7ab093412581af03a54f4e4348932a7a3068c3c653cf841a090a9e6c11f087d4f2e35886af16f13c262598f08a79325149e3c14f0c694f161dd86bf12394f0e35e849d0c054f061aa832ea62f0b4c98b53bf90b60b644644c19883230629dec6411a5d08e63d187ab047220629ddc677123214cc41f8834a773019c06b53b7a40e129a75ec8a31d794ed64d48a2b0e254ece1dc821ca76302143888634a75f216c48d93ad850a23229d5c3631c1126062cc8980974f17e45d353a987de30fa644c919092632229d3c1ab11e94e961d9891aa7470ee421e53a18b161664463539f912a36229cec5530d2935466a8843ca7370b6c22153998fa61f24119881aa72f002403c53958ff234ca9c9c371068d4a0e941873ca7230a1c21e538f92be24da9c6c83f117e24ec1d6843ca7170d341198346a713041c1d4538790ba24629c2c6af12314e0e424878ca70319dc4108940a6ff179c9bb537d80e619ba9bdc11b26f344d42dd53778c9633429bac6ab12314dce35a8ccaa6e31f84688536f820e1a6a9b6c05f00ba240a952c64125494dae07080df00a602829b4c91112054d9e2dd873ca6cb14bc8dc8530a6c713ac2458834a6c300dc9afc9d903d54d764388834a6b70ecc54b535985ee23929abc841105134c632a8d30a1532d2c8545355952e2b0c6d98abca6a709b441d5351935228f29a7c6fd128218cc2cb84da96fb0a845be8e14a28f0ab48a3534d9232247442c83b719b94d2e47f83a5075604ec14a802ea3bf42643198639115e23bc2f485eb23bd3fe62c0813b005d17b62f68ff8a69304a40855347861623d29a2c6f70ca6362c30184a3094245e44a2902d0e6e052c15d8e3aa6874cf436f8deb189a4d061e689349eef19fc33b814b02323dda99fc9bf01e14cf649b8933079e313299dc5d10cc21d8a99cc807266f07e43e54d0b90ba342a2d5cfdf0e6e1ce42d5811d13414cd62098956a66725842d6c41112a90b4646390ff119243542d682d0a6632474398c731087d4cbe4a18c2b25420abc5a8532d95aa2b046e98aaaa50f1954943532b8ba225bc3b65329a51e0c1c4c15327804e28cc4304c8787ee321c19451db8be2476c661532580be3c7a991c5b50d664baa990c17b0d6e1ce298fc90111fa0d141a481650135470e29891c30a594c764498a8ea63729845468a7d150228fc53f53198a3e32ba98bc2d913414c5623a9100a627177c8dd5311827604bc1d3530f826e01e2986c57f097d4c2e30f86272613199403c53078cca0362982c5710aa94c0e1af908ea60304b408452ff8db22fa297ec85317c14bee149826ea5f3194c30252f7826211b297ac135033146462c59190a5e724443e952f1921a1f4a977c1a903d94bb638883f1128d4bae37e8736a5d3257c49952e797ea135c971c53f09054b763b792df25ba4b8497152e58c6e165431a52dd97c228e496e52e39fce2d4410d828716f14b860ef90330f7544fe4b6913ea5bf070496ec1bf16e54b6e1b184031c954b661b18342a5af25744aa52d590be0ee448d52d392be2552968c7071a594b3e4038dfaa59b241c48152cb89a24b262f386f30c654b1e03f834c9d1716a474552c581460dc2747ce8f0a51055607683e502a94b0e16a81c104354b062508d9ca4d749ac10352bf88d6119c46f8970a573179c95c52bd89a2377295dc5a90a554ae63838634a56f172447152b5931a004a959c6670a514ac61698f62a55f01fc1ef8346a55b0fc44d052ab92ba255a64cc90f19314aa635a8d2ea54f1dbc66d52a58bbe18da951c71f12b54a860a2814712894a7e16182fca53b10644ad529b86ca026a94cc365032a119a94bc15f01354a4e4b29292a52b06343b25293881e2552948c2b7055610f2947c3090bca23d2946c5890b794a2e0be8d4125131cfc2c585baa50f128466988ef0c0d4a1635a891ca50723142215281810e0cba93fc49b0c0549f63488838a4f71aac48e52798bc21aac302527785b616dc466527588360e8a939c283087949c637b8c72a4df201c3e5526d84d60eaa88dd11b002549ae1628836a4d309ac20d83aaa4cf09c41d452658e1e1334319526387da2e7a930c3930d2d497e3798eeca4bb214c48f525b840a1f4a92cc8ab133d495e2d087d2a4ab0ffc19581511289494e2b48918a4a30114078524f87460b141384ea79d4e0cb2926c5f10c4d492e37b89450cf20f7c07183a4a49326244f94c8f92d6323a923c6bd123149162c9924388ee14ea920c5e71dd948fe3bd88f4a47b23f44a9505f8dfe417a91dc08f0c6948e6182832ca46f1ad46ac5235931227cc1de52338e421a52918c3cb07453a0e1fd8e8298af228462b522f91421c3c4a3522d8c82346a915c441023a10f2914c95f12a5489e2b185651a5d4896911843f023e046c68d5223824a048468d52218de61cda90fc8a10e02250290ec49b16a5486e1698e871191)) (q (ReplayFast.packedGroup 6 0x1f4419486b5244a01041838ddf245a01bc24a8faea97f168426387d5151223e427084dd151a3c043ec87e7151629844848a850d6a177c6ef863309261bcc543869d01fe041c444800d03921e9a99fc8f712a61f544b18a890f922a343ec87e50fce2a2c5418a611212171c54286b5150a2a246ef84930a4e14ac945c0190cd522de47b895312ca2a044b18a89083229fc45b8a8d0fb22a2c4848a8519fb1ad460848b78faa23dc3e48dfb09c229843fe8a8283c7161447b895312ca2a044b18a8911762a4c49e83df19fa2a2c4848a850ca61ad46088a7f083229f459b933f151e4f1448e8919051a213c66e899716f226e45088a35143a52fc94588ef11e6178c7fe83290a76078c0d481e7116e20c2945c9af0ca6180c30294c100021254945806ea9834ca4194832b11ea010c0d6897aa97f178493c92510a72209499488f4a4a319f433b814d24a14cfe5408909150a304453f8867106e20d4132826d0a6615442a2854f005e00345438919022201042f0927b0cfa19dc301828d029a03c42b5905c99fb23dc4a989651502258c5448a9311f21e044858cfd14fa106453f83b3182233fc5478ecb8d3e1a945b28a8699fb161401e88f712a625945408963151222ec49e83df063a2cdc2118cfd0f5a3b2c547933f0652075c97887cb0b423c8299fc8f3267d3b2e47c87711092333c67f8e1f0d3e1ae435d83b9150e1a545bc8533146e2f4441782b5116d33f647b895312ca2cdc540896315120f7c5468cfd11e60ca419581e700fe01347658a8f1e56333c67f856908f21aec1dc8b729d9723ec47c8ecb107e20dc41a839f04ca09b42a2854f005e0034a5ec07500c933f6546876f11ee254c4b28a8112c62a2467e8a8f11ea4cfe1b983091d9620fc42e885f106e20d413285330aa215140178a8702221a9433e89890cee053499f4ecb91f2387c48c8ecb150d33f63b788491e562fbc6678cff0ad20c1c18486bb0772266c66e89cf12f63bac23a8cfca9771c6c4a954b98faa1f64a458a8c91db204447654b7803214a2a59c24f0549526617488e89afb104ca254745a932452c54694b30de21d1449c8869189a2a3c0c988a51afa11aa3a2cdeb0e8a52d617a8470a9675264a598c4d125a064c3b488db08e152cea4c89391bd60bd42388759296152664978c010b9e5264a57c45d11d1526660085cf125e452c4748c010b9e24c43b68769079629fc497890515162a343b78907150a0bbc17b84570bbe52bca4c803f0b4652ac2c1851f102d52be5a68a7ca94729fc6928a7ca29724145458907150a52bc4028a83229620fc4348a8f0ee2334a8a5c907150a52bc4028a830caa241454584a1294652c4403801f11d224e422e84570ed21db487b866d0bbe452c06b50f78de243daa58c92d22e637aaa51c8d30b9e300449c869f0d92528aa57c9051516241c54294ab107e3134496819310d22a3c2ef86410ee252bc2e88cd3150552be47b87c9098e46ec3b454ad9e4a2a3aa55c8e511c60bd42e78deb209552a60b28064a94f1a5c54354a58b36424aa51c6030bc22a1aa50c3f714f9527e049800ca93b063401f549ba32a2a42a4cc8fb11ee059c0b48346a92f0a4417c54958e9e064c74c88e8a92707dc65b549182ea3d8aa47c1f50491523610187caa91705a447b87cb0f9252262d28c3ca90f1a545435217835e485c0ea5485820e041447d85510aa600fc006826928fe20daa41c29f0745520666e89a504ad51fe2a9854b01fe041c0178b7d001951f641b8a8ea8f71c5401f5479928a250433b82bb0b26331aa3bc8fb03fe06ea794c7711e511f6e26887db189151d653f830514f951ce2b98556a44318f4910547182ca108aa37c8f928db1a7434a812f021151ae01486eea8d32afc4298ab8a8cf016c0845091950229f45238a7f06a60f848484f0592323c145484d8f8fda12843288d8ea8cb2a4498ed31d1519518e7358aed0d562beaa30c59b0ade175aa2fc3d90d3a1a54097857d0ddd51760fb8344a8b723eca2cc26b1c29515e1329455826e0f72a29c41f12a9514631e8d42a89f14b429785770985513641f88351e35512e208803ea893006412652fd8032092a77ec7dd1df9321e1828c86a3a710bc8e9526386a6498a795c81d1e55428e3eb92fc8dd3242485146e58dca00ac374532991e24ca29aec7e71a914d5e2a0935ca3071dc49ab50a390f6460a7fdc6511ff53e4632290a294731f7451c4f8588fa3e12240c4811f213d5e3fe8f56a11b1f74846521586c648528cec4772339467e188919ea07b0b1481e52fb83624beaa23c52d0b3a14c264acc95007d4a5e02d9296a88b01cc032544395ee40dc5965441921e240aa1fc77909ae1ee2a1ec9090972189aa1dc30517dd50e61fb8c30a86f1ad46ef5435862e240a67bc17519ed50ce37f899ea863279434a542f909e2682a16ca41074550ae5208836a853123c2aa5427921e0c4420c8344a84b001c03c542380120422a10c1af0f5126f603789bd01e1507e1d98ee8a83b189c25c866f0c45506e3808c58a833134427e872f19a148660be9218a82f1bcc33b4b4989ca2d22a0ac289050a086aa09c1b7040950462458f48a81f191c6b35249a4920f0a61dcc3b0a5150363328528a8171994311540984da20daa03ce2308e150162fa80a0a80707cc1a25401800e01ea689c3e11a25) (q (ReplayFast.packedGroup 6 0x20fc9019417a74a2a4a901c0bd02d200fc163864d151e20f441b8575267e29f420d8a7f060a30f447b8907120a2a1454585df24061f4c7bf8a8ca4071bc4263848b0aaa1c5c78086328c9b4cfc53e80bd02d200fc20d8a7f060a480c3268a92a40702f40b4803f083629fc99f8a7d060a35f454083df07664e9467f83851516209c4848ffd91ea1e162ef8a848c9b241c4828a8501cb480c54540bd91ee078c4838905150a2a2c3268a8d0fb202f499f8a7d1afa2a043c28a8f12a6257c4ae8a8915220394a3288410b5e231a3c2c0bd03c623dc54089530f0a257454840bd8c9a078c4828a8b120e2a1447b8585176a505c540895312423ff407288350b4202f2072ca91151a2a3ca3280e4817b00f401d94171ffa0c7421181e311ee2ed44838a8512a6257c5448f01124624944908905151623ec47c8835106e2d94a3083d90a8a153c1cf826504da2a1c017800d0d42178430186050942019c541813d00ca067405e80c10a513ff63268a8d03c623dc5da8a91120e2a144a9895f15123c044918921282e2a042c2890515161dbc3ec88f914fa106453f8ffd151e20d45b28533150e1a842f086770c0623d433e86f90946126c185830d01d225ec4bf8cdd16a2215c16c889f11913ff63b787d911262104694882b04a6094412a8e0727ba070c0f5899d13910396420876f0fb24d745c784a309362f844648e3f05060b4c0e189c9139e267c7fe897b1336023c072830900d60142a0bc1e311ee505a326c1e311ee1934540941792c2254a99fc4212237107c01f464d83c624145458da5152219343c28a8f0ee2241c54288f712a6257c544865312461fac1ef8d2919f22e3c671849b1506446c01f8c3d083e1f2c53e880906aa2984947922525bd446e0f18907150a23e40b0841d08421a5c53f8a7d150e0c145ef478583c6241c54288f712a6257c5448653124624844828a8b0fd60f7c47c8835106e14cc12782c7007e04fc0b0841d08421a5c53f8a7d150e0c141aa86a10bc223d43c283850cee1dd490d83af27423612326c1e31b4a2a444838a8507be23dc4a9892112be2a2488d864d151d446e4838a85120a2a2c3f58585085e23dc6948ce310822a0c27087c90fa620240eb8f7514c20b6c9618e07037e110444c81751b09193641a8ecf0a662a1c35085e1282d078e47c8a9303c62a4432684190842103c20f8a7f007e2a049d28c1110a6210c34f8a8b151e2d944848a870d562a12765c64b150519360f18a9115260f7c53e864d151a2d1488d8ecb14fe107420d8409007e2a04a67933f12122a2c3b7885321461e2ca66944d0ad2265c4e694c306521ef4183830908ea260aa61c1e103ce070aa26c9091e094cfe5488a93150a4cfc6658a8f14fe4f1448c883f10b220d441b89890a6615442a7826d137e2a1c00685e10cfa19dc020814d01e14cfe5468a9111f21a7c3558a870d2a2d942998a8f28ca210c3bb88289d97446c3268a8d14fa23dc4a981e315222a4c1ef83050c020464618832b150207a44b3841308222a2401f8f011f4e279c2c28ecb133e24240a88083150a1ad486d511b8c9a2a3453e88f712a6078c5488a9307be2cdc4b3841308121044544803f14fe0c14765890922362a12765ca911f4e28442c28b45151a23e45458f070ede214c35c86a51d961e2c9218a8f28ca460a88dcfa70d6a177c9168ccb123223d4547883f0ef21dec41b897b049e43b2326ca7d11ee254c0f18a9115260f7c326896708261024208844f08aa2a2401f8a7f1e023e9c4f3933f060a1804a268f7106ae0d6452394c3098e138454185b72235530e47b87c90fa6200c0eb823512160cc49b5807f0c2e035a88dd4c92236140aa26c305267e161447b8c310656075c3e984c709c22a0c5cf808f0b6e53244cf8503132e07744c880128c9b29f447b895303c62a4454983df12f22a0459b872d023229fc20e841b007e161499f94c309da531c26385a10c96533ca64944d2996262410782db138e0dac00f844102da1934485881b0fa2291c331936a8c9b192c47b89090c9a2a143e885df0302023c31b544da44a53345428909289953262d994c909fa2a2c24e89091509532e530864b11ee265c4c894cb151624244018a850f961f440eb80130652140424a9328a997214ca6554cf87720b6421e54cd87764f3448f54cb9f0e265c04789cd1dd60caaa64c5b3093e13f27c3ccdd132e267c4e68eeb24351936325890910062a1453085df2786489416d86370c9a110421e808f03020ee47c354c7952223dc3e487d303ae0ca447888f3060e0c2432593b3298e1e044848803150a29849e293c305b6265c10d89cd0389531e2768a911516206c429878b0f1a083c24b81c3298b261c4e754c3a67e161447b8a8309c21f2440088091516298442994bfa34636ea99fc8f70faa1fdc3e484e11505437e0ca876a916f46a44d28cdc82330ecc1828c11274a18046188387070a15b408c884319ba4a440d490de83c72a4c1ef88f712a6258c4b28a891502078c20e8421116d078e54988f712a6258c4b2933f03c600fa99fca8115120f7c20f841b116f29f453f8305076623e460883870d3e1a9407194a683c723dc4a989651502258c5448a9307be00f40f187d5116e29f42118b37267e52fc54187e50cb21fc43fe8a8d151629843e584e3121207d40eb8a85001a) (ReplayFast.packedGroup 6 0x2d9c24594e781fa0032a72d47d150e2a244c38a850c9a2a0c05e8a9507be23e447b883f29ca24143648a8b104e00fc61e82c7058620dc5478beb19c62a3454887d312d2131c47485a91b59209e0b48826a9cb20fca3e8a871512261c05e8a9507be23e454989450de2538c5488843151e20dc16394e5007d538e05e8a9507be2514378898728fa2a1c54488f929c653960b094df0d2d538e05e8a9507be261c48588f7007e30f41638837151e2fac546947f8ffe1f2aa3ec0bd152a0f7c60f4dad8caa1fc46d649878c9a2a0c05e8a9507be17f4484890715162a4ca3e803f183e02f454a83df185625143f8894319222a3c1638837107a20fc48d891929c61a7c09282a70de223ec47c8a870d2e154ca3f80e314fe0ed483f8d0b093e23c43b9876f0eea1e4c1c68a8d037a0964a3b89e3001a01044c354e38d3e049415386f111f623e437b87030d722a1c5a8869728fe2de4a6cc3b514fd51f605e8a9507be2514a3e94858dfa2a22a3ec161017a2a541ef89450de2300c7f8cc1f150d300e47c8c0299231dc467f8849199e22b43c68d0b024a0a244c48b7914462d44381870d0d81193605e8a9507be23dc60f8a8729a22a247f886c529ba250c0b0803f187a0b1c3268837151e2fac44a8a8d19222a42326c0bd152a0f7c60f8a8729a22a247f886c529ba058401f82a7120e2a4c61589450e222d444ee89cb11f21bc434a80e312122a2c2fe864d107e246c48c81250d8200942b4947d103a521453f83b31502102c53e8305071a09648b787750f2151f62ba888713ca155c2e8933b091623442934ff18c9a534454480bd152a0f7c60f8a8729be53740b0803f187a0b1ca718a8b121651f44908c2f107e1d8c3b385a90ba204a45488b670fd63fc4547547d817a2a541ef94d928f9538e05e8a9507be23dca5c8837151e2fac54694e190021f2aa5cc8f729721e543e58a8ca9bb23e4a6e8696a9bf2a1432080bd152a0f7c60f8a870d3e1b2c36486c71a5e00bc549890b04f2250c48c87811856251448e856b0e22488c66e8027133e28cc45188ad10c1537605e94db952a1d561ef8c2e8c9b53445448661017a2a541ef8c1f150e23e447b864d1526242c4a286f10eaa20fca5c879512322a343e5869f104e30f23aac0bd152a0f7c32689450de2250c48594d11512199c60f8a8711f223dca6d8a8f17d622545468a91100217443e588e3187a1d5441354dba9a22a2405e8a9507be307c54388fb11f220dc41a82c70aa6152c01f816502c21a5c365807d005e0194a6ac26300191936a688a89017a2a541ef8c1f150e23e436494d529b22a3c41b82c7007e193441354d997d6250c5468895152220142e8896911c5535605e8a9507be307c54394d115121b2447c892129aa2a3c4a18945112a1bc454886970ba23134a6bc1290ed15356490886916ce2a4405e8a9507be307c54394d115121b2447c88f71286251444d86f1151a1a5c0b08129187a1da428787d2a9a723ec07f83a8a9a302f4766cecd152953061328836a97302f454a83df17d62a3c4338bff152151463ec8a8ca5fb0dec33c5203914a2a3a59bc81125f926f61ac8a7c904f058434b464d82d251ea1e2c96f26b102f605e864d0e3e2a1c9018a8f0bce1c6c7808a890de20f7c31a8b37085e103c2048a7d14fe26f40468305219a23d47f6877f0ee220944138985151619dc1c289f3121239ac14683c4966f02f4378864d0e3e2a1c2f3871b1e0218cc31a945124062a3c544859f129e0f7c54094b914fe106453e89bd011a2cdca608a8b0ee2210447a8a91060e23a4a6882cd245553063198909120a2a1454986b52642377c3028851109e11d466e94c1132d52e605e864d0e3e2a1ca5c8a8b121224145428a9329930ecc93d54b9817a193438f8a870bce1bc438d8a89219a3c043199203151e52e43b888f506160c34a688e1f29922a4c6a089070d422a12a68c849109a212c5498cdd120e25ec542847529971a846ef54c99c3e1e2c5498475120e261454289b10d42531e0378604a8a3480c54780bd0c9a1c7c54385e70e363c0454486f1107e26f453e8419081e29fc54094511c3e4334185830d1526241c4828a8515161a846ef86051a82126c7d7cfaf00dd26f69018a8f017a193438f8a870bce1c6c54489bd081229fc182945191ea387c3b88a93120a2a2a4dec31d017a193438f8a870bce1c6c7808a89007a05a43788a8108460dcc70f86351dda2a4c046808f120e2a1499086a10c0a26f48bc5203817a193438f8a870e363c0454485a30b4a161401e86f107be23dc41e8835184e20fc901948b0fa61f543ca81d7036a40f45458419081229f41028a81166e083c4038809065e2a44541808f1a1e43647f082d91f0d480e05e864d0b4620d441f8c27107a1c7c54385e70e363c04544803d0de22a349018a7d0832103c53f92fb207a2a049d28a93120e24144348b67298e2a145458b3513f60444478830d0d425144301878d1a822a0c251849b25be291c53083670032090a901c0bd0c9a168c41a883f0e3e2a1c2f3871b1e022a242c286f107be480c59b840914fe0c14a638e1f1525531e5468905289b3dfc5455203951a20fc2f38e1f0c6a18cc549808d011e135c482886916aa36045458a91166a4f74183889f2381193605e81691afa00fc54082c7083629fc3268a8f106e))))) (q (q (q (ReplayFast.packedGroup 6 0xafc148880d05f1325e2e88c96abff1984a7a55c383ea570aafec7c90fa6200c10255fb900657e60e48bd8abef046c85f5491a9221102afac853274957ce40187ca9f4b03a47d24fd586ba3f52af8c2c9040957be9d28a96abdb20fc41b8f58abd70f6429555e992ca2552af3c09506e15796210871d12b553d6484880129e9578e2db91a6abc3058c18883ab1d3a0a5413855df820a00faaeec9b901e1576e5fc893707a6303aaeccb1b1cda2c72aebc01d048557560fb834caba7108401f55d18c4a3c4403c55cf83ee0d0a05dc6270176187aae6c7492b992d1e40484df168d57363a1861eab972024a9655c98e3648a2ae3c421012e0d0aae2c6570caa293aae1c8030f9d570620183a4ab7f0b0c47455bda4e60b54110505182ee4142addc8eb11c60a7417c55b9939a265aadbc96512b156d62a988349d5b3ab41d155b390862322ad8c3b11ec556be239853cab5b25e44ab528d8a024a3428242fd8496092414c82fcab5700bc25d861eab53518c48e4d9f86c2367aad3c7cb04063252ad2c29905f5568e2ce84e4ab43198ca818622ab3f080c20f8344ab3b25e44a9559b803e037406b875f0cd1566606e80d70252066c3af895299c3124c67054ed8e3253b2acbc2ed11cd565648494f4ab2706dc0d98246ab230b0417d5259915a49628a1d2272285563e1b28c44ab1b104c4aa558b83f624441a44d4f8c8e1bf435a891d1a9e30a2ac4c6ab0cf9561e46f88d10549560eac18696ab0b17c466195838d2a03fc2a5802eab0320f4613903caaff17e40064e97879a3a5a9c7c6d9120e4e3aabed57d149a0d54524557d86be0d6454c557b94b20d7c56851a18eda46843b1531fa63e07cc0065579852a09caabbc38d07120c2c18683b7076a2dcaabac1c90f514f2e36d8e989a8f0b6c6a35163a2924f2c8b1917f914245fa8b1c3fb0c02458c4cf934ca7974524300894518561c344cf8b5127964d3208cc3e1023155ce134803eaae31b64974556f87be3022ab6c3e7181155ae3e987cb10021392ab4c20103e62062ab3c8dd0ecd55961e483c7005d558e4008c94aac323e43d584bb0c16557e49d955d879e556e1e6802eaab324dc4999557879e303aaaac3cd1bd9554e4ae933caaa31064a13895b069a0d9c78f534392d24d0aaa7c8fd12b655362d287d2aa97100c1a255498e0e4ddaaa3c9431856331a9c8c28d272149ce1449272aa830d4418381d92411043648386650c3e12d43118b2f2a8212ac0068077021a0424797803b0d2a2794aa2cb672049550e13083a2aa83018ca9fc073281554f6a9e8a710fce2c42a9ec7d90fe629caa9dcb170fe629e2a9cc28d246954de2f185e516a954d647d953387460e94132953181fe00baa97c8052a5b13843e6552b9602307c5965529921a4fbc3e484e11879549e3b787d90f15549636886cd005d35fe3258d7eaa470d1405f834ca7071dc49c15521853e074aa8fcded1119547659583ed15a5546e8e288f10659546655081e1160d545e47e94f482330d5408c4ea1920a3a82a8ac6b5199d544e1f08118aa232d9c41b550f8bee00bc5c485470d2954361e783cd072600bc5c4854b0d31542e48887caaa13106c4ad4e9d82d23a72a83c8ff0f91541631186270cc212faa81c6d70db600baa80c64519a153fe366869aa9fb0fb44a3512185b24482a7dc3e129f30d546c054f7858e09baa7ac4b920d21e8c3d48f110b020a8401751c583c24712a79c5a109161552a78c8f90d961a5aa77c00b0a9e09c2a76c54b005e1b2ca72c0f90d2d039e5bc897f00d6039c02854e3862e0032a3ec039007a1394a33c00901354d166c586a10bc2226c9a2514b82be519a72fc76711ae1d92648c64d1cbe168464889051516241c5428585017a2a541ef88f7183e19045438551151e2fac4a188ad128a30a454688950e222a243e987c915222d444b4914b03ae1f544038a811eea33e4530922525862de272fcc910c9a02f454a83df11f251f45438e5f0b4a1a5436490949cbf539405e8a951cbe2a44a71889529d5397ea7280bd152a0f7c72f8a8d17d653ae41a8a8e9cbf32444838a850bbe1904a3e8a87120a2a2c05e8a9507be23e447b8f47150612844a286030de2397aa74c1bd0549539605e8a9507be3fc4648892d017a2a541ef88f9185e1a52a71c0bd1b4e2a52a68ccc91505324632680bd152a0f7c47c8a93128a1bc4a68883f12321a7c64885a10d2a3fc2648c0bd152a0f7c549894329c62a3c44a8a9117d62a34a6889450c9a161447b8f470f922a0c3ea87951516242c2fe8c90a9c72a4c05e8a9529a220fc48c869f07be2514378864d11f251f4a6fcedd150d53760988196a9a302f454a83df0c9a534454788350aa23fc2a68c0bd152a0f7c7f880bd152a0f7c5498943112a2a445f58a8d128a1bc4326858511f223dca688a8b1216333c2fe869f0d2a16847a387c915061f5464854d1817a2a541ef8943112a2a445f58a8d128a1bc432688f911ee24243ff87c909c2138c2d0859d1bde1a5447194df08a625d2a5cc843151d1936a688987017a2a541ef947d150e53943268a931216250c48c869f29ba058401f8c3d058e52e441b94e320a91936a72947d150e2a244c38a850c9a2a0c47d88f911ee24143648a8b104e1fc48158cd3007e30f40de87710ede0b1c0dd8a8f151a537441b883d0fa6) (ReplayFast.packedGroup 6 0x93c139802902121a5c2ee96a0ad5f2ca45928a7915562c7cb56c8932d4b1ddc9ae56a196622a44b52966f16125a8458356a595e62bc4b50c777108620baa8cd51914dd5a66487840f2b395a1619f9643007600f4b4c842d2d4210a43cf879b07be124cb4296a50e2a20d4b4f880f096e5aa4b55cc0112755aa6b3c81ef2d4f177c559569f8626002c25e95692d3d5a96b50803b0016001c24986990d2a04242ee802b025a04a425e851f0a361d94b1b8b312ce75a0c54696732d472ffc594567396622ffcb3956a186261e7c01e800b1d9e200410084bd2d3f06ec0168272ad0b00ec19f803d2d3210a4b21879b0016001c1ef8493101632ac25e802b02121a6434d86f10e2a17745989684ad3b2cb4b4dcb251a1a2c7ab4cc33f0076002c003871f2c8e042401584bd0a16146c2d3565dacba2bbab21c33f007a00ec1ec80070016130c01581092c8e10a421684c10a160f7c24996430d321a6c38a88f90bba23f441a8d232cf224ec2258932ac8f1c7c34c564387b200f401d83df0926590c21486990d361bc438a88f90bba2cc46559684a11f1bc4222c9451e590cfe01e8317088a423c8ed85f1073e591c3cd879f101a1ffc0dd8903067e082ab4bcb1316222b7cb49c4d11a29591e84791db07262d8cb4985a326a61f5424984452c8e1d547965695889e11344745693888a423c8ed839316c6591c2f8800b0faa1a542a18551097e20145b184931e5a0f7cb4756919e5a5a3eb468b2517d62c7ab46c9432cfe5a2e7958a8e9e5b3cb45965689acfe250ab43c44912861e3cb3fcb13114a2c42b23d1db01fe17c401d800b0e3e590c2a1859b097e147c29088112c8e59a64b18762ac8f1064204819b03c6188c1b5936b2169423e2228317007a00ec005800707be124cb34879b10161e7c40687ff097a00ac01685772cfe591c37887152d0e32ac49d893300f610ac1d6839103760cf419a959b128a2b5c5878a5f1eea423ab43cb31062e00f41ef966d0806244c48185dd2d0b2514b41cb2d15f259bc5875647888a59a44059646ad03250c54a5675acea2cb2b3fc80b0e3e591ab34c00b07b2590ca6d9668acfb1eec54656438e3e590ab3dc3df1f3159b617c93d6accb240c0dd833f1225595659686fd1619590637e8b06ac732cac37e8b0aac3b1efc2688ae29b8b2c742688ae49b6b082c0dd44499b8a2c4c3bb8b10888b36d418b803b2caa1e6c3cf844523b617c425c84bb073e0e4c07f8903037600bc3e295692c3a0a941788818888b59543cf879b1b6a0c5c01d83df092658e42d285a30e2a4d4cb3584452cf2177448196650d35111640086690de20c5c1ef8803003e590447e868f0fa606d4100961d0752112422283cb26d659b457b8aab23d22972b36c9452ce9590618b89030d361f141cf81baac7359543cf879b1b6a002c1ef84932c82591c28f850b0a3620042d385512cda1774b1c9679acf22ca45968b251d762c32b3ccb312ce659deb3a894318522f02b3acb0f286e2be2b39caf5161659be35a8602acdb0c5c48186972ccb244c1cf833f037559566da800b2caa476cb3785430d22166c25f851f2cca58e63b1876508aa58e2b32cdb52caa17c48ed839f072659bc2a180ff005e15445b183170926599440a81c7054a08bc0dd566595263c6c1ef87d52cda59cc0dd81bd2cc959ce3e296719922240ab37d65523b60e4c5b185f11b6a124c9a986952c7e1bc41ef87d52cdb251479656578f8a06eab2acdb509260f649a9965511f21774b3487152cae59ae49d8933079625dab2bd63f1662596430186b52cae2c2ab34c3d90016590ab33cb29164a34a458b56659e5a1e4cb31c6fd160959569a986950d361c541c996552cc3324449d5655acaa58fab2fc9131205597635a8b04acab5954b2c565b8ee21e3ab2ccaef15e62e3c57a56559e362cc4b2a92a92caf2c145c78b08acab33545854db580161c7cb208db48c935954528864915d9595631e864314a55906b2085432aba58dab20c6950d3223e41c9893a9b6b0c5cb20879b0f3e36d48ed85f1097212ec1cf839301fe2e4440c81bb005e08bc1524db5ac821e7c38f8419062e00f46da8d752caa203c10581bb073e48f434b5655801612f42b89653a6a65932b28cb2915ce2c7c6358b24ac9f2b4c5628acf18d62b42b26ca8d1522592e5478c6b150559265448a9315222a3c9b98a849b6b1c7c204841907be25e4b23851f0a36203c3b2816d14fa2a045488a6106ae36d2b23c79f062e002c25e85710aee1a642d3839f09ce59163e381baac831c7c00596412c871a542f884c3098215dc28585a6ac83124c2a8963cac7f2ca45928b8f162d58f65488a8f2c772e3c54556398a86002cb1a8697072625ccb1bc93b16c61e6c261563591f2557c4b95633879e00bab18c71902b61d92b17c5192c5b15dc25e562b832a42d2b14c28520fd589e2b2907eac4b03fc09b83a8ac4700bcb10c54b1e99587e0b2815f07555876164842aac37057c02d80a0ac332c7c3558afcac2f00ac01683daac2b25bc86f56138fb24f729cec5f72739454e1f983f516a128be4b69153145d58460ef960f91521eea8bec96f22f95836175960b881611bab04c2f7100e092ab03c46908da0d940cc56058be2476c4f2869aac071b3c2f88909209e46044378c0f025a04dc8ed869b13ca189ab00c8e911c6)) (q (ReplayFast.packedGroup 6 0x4cfc18d572bad4e3bb4525572980762794abc5727952a5c96b898942866f036419b80e0ae4707bc561571d83c65c745c686970d2a05844f29721807a108ab8ec3350f36078c4878b8d2df3240c34b869500c25c6ab30c6f12e390cd6b3085f1066a078cb0281072e361a541c98b632db20f7c24997212df1471e0f091c6ae43106cb7b571f88321bc41ef971d89261112b8dc48700190cd6b3096d90be20cd44838b632c0a24ccb32844b2212147c8618695129e1d242149719807a1ca2b8bc80903dd5c562f88694ae27480c546571189a2312219ac3352cc20f7c24996f92db217c464897130c46147cb885713acca5812b88d0c30d295c3e2859708ae1b1d1c3a488e8a86317c401e9430ae170eb4b715709890a1392b83c05b01355c1659288a5163d0cd6b30960502c20cd438f894f0e2e5b4c01f82c311d25b9ab80cabb18d62ac2b72cabd15722e3c55f56d38a3615dc2e94335acc258140b096650be2078c24987d50d2a27942b884870b3600f42d084bf001a09dc28f852100b603f4311802f11ee254cb7283350846114c22582a5037a074440484492da62eca19ac1612cca103cb4c8765032e566419a83670fa62052b72c8df102225940e896b787ae0a92b30d6e507b25adc0f197010bee1a6c1c99660ae070744152570187b25bfeabf869b2dfb041c00656b7ad6e5b940f196fd07b20f7c24987d5211e2e9c5c5cb8b0d295bce0f08b76ad6f5b941ec957903c60f7c249803d08362e3434d869507261bc4b7f89392de65adab7fc4932df31bc4b4256e587b255e4b1881e309265b94b7c96fd08522e3434a86f12dda25acb78844712715bf61ec95792ded5be61ec957907be124c3ea96f9171a423c34a56fb971a1a6ab7cc3d92def00fcb7ac71f1d915bc64b588e8adcb00e41ec81e3171a1a6cb7286952de21bc4161803d2c620f7c24996b711d25bce4b48728ade300e4208894f284724e46f2812d2846130ab72c3d903c62e3434a96e52dcd5bbe0de8242addb0f7cb5b566580aa5992b75c3052dd3177c5f74f1b97663c6c3c58aef19aa2c12b73c4932c795b961619631092623a43ea83df129e423a5d9cb17164a2ecc59456e39e36246ab70d6cf1e595b7e571865515e53bfe26084c500123bfab18c51b0aee131219fc50b090a13020f1c1e3067e5b6401f96312da25b24b6f56d18f3e5b42b6fd631067e58141c98b630be2078c4f286950de25b6401f841b07be124cb4256db928a2cb2b18c1e3067e5b6401f82c70be258c43cf84b9097620dc4f28695187a00fc16381bb11fe20dc1ef96db2dbb1bc47cc56a3965a5a8c58f56db8586002c4a787170ba613944748f512c995b660b4816119855b5e16d8accadab064c01756bf9e365afc58b56d39e361e4c5455631ad92078c01c833f0be2002c00396050212599401584bf0a3e1934311433f83c60cfcb18879f2da200fc08281690d3250244f256d1862e0b24b66c26703755b1e20d965b883a00fab18c33f03c6002c1ef849307b213049a9850b2c6205a401f8c3d0836596ab5fcb2510822ca2b5bc9452ce72c645938b8f1655596e13386f1062e1f540dd81bd128a2c64b2d8b26ac634d4c18b83df0d321a54082839f11fa00fc61e841b03763d440de96c6867f078cb5b851b0a3e124cb5f879b0f3e200440784b710160cfc4f296c9007e58c40b496c9007e05841ef869716621774b6696d106965aacb3956d196620f7c2068977230259cab67c945128658e444d9640ad9b5b2401f933f08264c6ab65ca45173a2922b64c2c7106d0cfe1ef833f2d921bc40b4803f187a0b1c0dd83131f32104498d56c98d3203e401f8c3d058e06ec4808694ad7f078cb5b851b0a16002c24984c307b255e4015833f000e00fc08488352d7e1a6c47e8f51037a0f7cb63c7d52d831124b6056c592de23a2b61c64115f15b063c7968716315afe00381090d3200fc161894f2d7b23a4b1e56b78016130425e879f005615c419fc33f2af305a40b08698867f001c01f8c3d02120b1c34d89010375078e19f957903c6147c01d85f1000e476cb328c910c455996095810883c700ec19f803d03c610b418995790be2001cb5b879b0f3e5aecb5e85a3106a5992b5ec5f11dba17c401d803d085a5aec18980072ccb476c084802904e65992b5dc31326d15ade01d833f2af2002c00384bf005604248ed4ceb964233ac57456858faa11120f1d5790be20cfc01e803b000e1c7c5b2869523b6150c2d08109005204ac096812904e62d8cb42851f03c6188ab42c5f10016124c25f879b0f3e188c31d96852d521f5440c96b711fe06dc18989530846114c2278243001e5ae4b25d64b15195ae658e8bed15c95ade48181bb121e2534119822f08e2108ab54c90d0fa606dc4815685901a1ffcb2188ff0626254c4b28422ac87240c0dd890f041555e619f803d0076002c1ef84930faa590c3cd879f2d0a14cc2a185510b36168c25e851f1002203c405957908525aacb37d6a90ec611543b2557987be55e43b1876525d2259c0b68a931eea29fc54083b3087d55e6b37893b17f2108c18995790376075cb5056b581ba037c098807aad432a445468b77151d59beb4c820b2d5e5a84181966f11de5acc2ef8af315e229ac54e889326b95ace2ef8af4acdf2cc447a96b12cde2a22b58caf30eee2bc2b50c0070376) (q (ReplayFast.packedGroup 6 0x32a64b08ca8aefb180c57a8aed14d629446a38ac6a1bf259c86f508fa11e5d2abb4c64f0c822942847c90f1e961a1c2d3933e866b0cd40f1908f2e2f1a0c41a56cb9d9e1ca2847c33503c615f48ac908f0a365da42f8861b2a4a12acb6597832e2e1b14367869f07be5df44048ec8aefb5df45608b0d155631fc596577dad9e3c1c5955717aefa4094b8b578584c63b6e76d803eaefb5b24bbe57838d8a0f7c408978183de5cf6b9e8a94aeff103401f571782ca0584006831500c95b2e0f18335211e5da4255861b0a3615f48ac96cb2e2e104c208977d9d8600fab8bc6cf0d8a5a64a9286cf0d8a17c44bc9716aef32a4c53f976d2eef0ecc5405717a04a254c47f88352d921a2ca3896e580ca0032b65c1e3066a423c28d85210a3e15f48ac8b4b098617c430d95251d864094bb9880510220f7c99f96c9084651c40ad816101b2003403283031eea2a34b658b9f14f95b865608aab163e42bc53c563f95723044566508f8afa5ddc2624931ad7e2464b1f43358faa124c1ef893103c60cd4367908f03c60cd449886cf0d8a0f7c24987d52ef25df4b7097172dc95df619a97791262078c362977b90223b22bbcc1e30afa0cd4bbbc5f121865d9c25f577583f61f4a764c1ef14fd10b601e842c9263078c19a86cf0d8a1a7c24987d5126205a44a8871f2e1e30f4b6997710e3e253c0b4803f05863b22bb8c7d3089124c619a85f103c624c400484872ebd24c619a85f12dda078ca9286cf0c3215f424984bf0a16146c498869f0faa5dc4207977317661124404890d2d52496abb9c96522e55dc6b5e8422aedb24745868ad526062972b76c03b02c2279434e56bd921e3d2e77389029263078c19a851b0da218642f88493007a00e416189e50d3a0424709894d2d790cd60f1849307b20cfcb188cad001217dc19a8f4b0d3a1f5449881690de22e24bb684292dda5dbe17a96f0aedb05a43649718926305a43648b890bee002c004869f12a21c7c01f933f187a0b1c16187d3089224c415281bd16621e3cbb549319262368abb5cd2f15dd3d2e0f18cad2c620cfc1ec83df09261f547a5908f2ed55a1637883df2d095dae0f19769995a17dc1ec976780125d7e19a869caeb74ef457b56f7ad7e24627a5c009066a17dc34f87d50d3a05a44a789510e3e30f401f87d305861124764c8e917675afc48c8bb2866b04bc0b0810883c7078c19a8f4b1d925b24b7b84b32db25cd4bb156f7866a3b24b648f4b03c65d6c0b496f917fa5ccc19a4ec9aebe5b647a5975b1d925be419a81e32ded5d964838932aec72e9c0065761974e5ca2bafcb8b06693d2e19a96c903c65d6c0b48f4b007d5d760b4803eaeb70cd4b6481e3273a5d66bab800d1dbb17e476e803eaeaf0584ba4c00d0bf21a5ab99d73b10695ca69ce800cadef42a4255800cacdf2d9401f50a9a15220d2a18c5f10d2a1a5c86196650a3e188a764d6c906692e2e1ec8834866b078c19a879b1d922e2c49d8393079a0f3cb02802f096e12c4b374b8b83c60cd47648b8b09665bf4b024b8b83c60cd43cf8ec92e665ca41ef94312dee2e2c37896f92e3600342fb803f09621a6c38a839f072603fc01782a505ea5d22ba8cba72e361a52b7bd4312e525bdc2155733807a0b1c1618b8d13ca4dbc34d800d072603fc2589732adef50c45c5972907be1054b7b5735801a5be601f85a326dd5bde3788493007e1c544a29674acdf5cecb7f536f8bf24dba5c5cba72e362e2aa18d72908362e4c20d9729174e5c6cb7b4ec9866a1e6c76494312302112c49d5431ae6a0f7cb6e83351d9259bc0f197352e525d44a1884b92e520f7cb7c86f12eae2514baa575788160f7c401803f0e2a5d4ab7cc3df2df25d0abaacb2715d22cac6358b20adf31e6c2f889112df15d4e54a81ef157a2afc44a9680aea359bcb9a83df2ea25b74b949431a86210b2ba8d735066a2034764972907be102cba886f1128a2b0c01f871503dd5d460f18ec9081609dc19a966f097617c43cf86952c0a27942cd971b01fa00bc8b982f508960a92b49cb25163e5a4c5734d9d95d229ec5908d9d14bd5d3e5718a751636367452c574d964a2aac58f8db314f139be48e86b51cdd37865938b2d15d22cac5908de1161d5d2e53f8a7d151e2a14b758a8cacdf5cd4b94966f085a00f44f281e3171a0f7cb6e8694ae932514ba0d74116595d1e3bb91c6ae832c9c57c8b2b26e62c3a062c0c504854d5655d935514c959beb9a8ec9066a0f7cba088fd12225b7434a973b101659baba2d47b16615d0ea329680ae835cd4a6d81e3171a0cd43cd81e32df159be1ef849313ca166cb9d851f101e59bab9fc64b0c822b62b98d73115f1415682a8a94ae7b30a455b573b8ae2121c25e57399576226c55f57359d920cd40f197350be212e425d96052e7224344a8894d0d2a27942cd971b01fa00bc8b9964cae733b2420783350f36078c481806106355cd6208840f0f36124c3ea8b8d2e6a24344a8894d0d2a27942b884870b3612f428f880f10161d8c59896af2e6e4aa4542573796162c1c5848aa12de629bab9ad72917265be2b99c2a5005d5cc631f8ae8ae3b2ba46a18b209d933b24378971d2cf536762688d9c9d935ca4b8e8429007a27940f18ec8ae5f2c9c4218b2aae5b2b645788c6b15e95c76b8e8951066a1c7c4f2879b03c62e34481869b00c2) (ReplayFast.packedGroup 6 0x121c24296311db6124c5a596849db7106c20e803f0e3e169a714c33503c615f434f83df1c521b1436795252d6e3b6cb4697bb10065304bde57bfa88a0032bded6cf2f7d5eee0f18e290afa3b6cb46833509261b3ca92869f2f75357e58c8b2b1abe2cb2b46c80d102212fa76dc1e31c521b3c36296b7066a1a7c1ef8edb2d1a101420397bd09725b44bdf979b2c72250c44a97c18dfa2c22bdfcb271656332c59656d19d9e00fab46cedb2d6e078c71495250d8a18642f883350afa5a34bde94c12da210acb76c1692dd95b4601e80392da21ca46b2800caf7b078c19a8e292a4a1a7c3678edb09265eeea608930aedb2e14481568d8be20c44b4684b91206244440c568d86224da440a4edb83c638a4b5b9525066a0f7cb46879f0ffe3b6c1e382f5054a0994b934edb83c638a436783350c365a343ff84b90d8a5adca9286d10be2423c24987d512ea5a44bb68b3d003e0f7c20b819b066e367476d97b7967a2514ba7977d97d65902b48c03d2da656fab46c1e31c521b3cb5b9525066a15f41ef84930faa12fc4029691080a101c1e382f515265a3413297852e055a36b468a94ad23078c2be84bf100a146cb5b8e292a4a1b3c36285f1066a124c3ea89752b7e5a44bb6c42b02d25304b765717862e0742b48c3df082e3b6cb4856b783c638a436283350afa106c20e96b709725c5c401880d0bb6139cbdc964cae2f38a4b5b84b90f3e0cd4204841b03c6549430c85f12eda5c5c40c576d866a10640f1908f1c52186420e96b70972007c36284090da2066c30d836b01c21b3ca9285f1066a106420d87ff04161e7c20481e30d3e0f7cbb683ad170a240cbbe89512da623842cd97ab05495df62048903129a58040dd97b6ad6f078c7148335083a106ca9286cf0c3217c42be869f09261f548ac84bf0a365adcbbe97bb102a074418b8b90af772024bda97b9807e3b0e38f8ec2af6f5bf41d4577d8faa2014549950d1db7099476d56b78faa5adcbbe880929825ed62248bb2aefb102420d88152e2f0bfcbc38b90ad6f1f544028a9329825436b458a8a9c53078c19a857d092632b4657879b0f3e2004407880b2efa38a4365802f29821a7c1ef93bd2d6d38a6656857d092638a42ee89010bf21a24343950d2cef4d4c006550d87be59e45c483cd2f620ea2714d6772d925c5c714950caf570e7c34e550d906e0e6cb2f4e29882e100c17f950d1c5159deb3b97ab17120f34827897708a65e1cb2f57ab8d3e5eaabd7caa710862aa2b3bc3df080625dcb3b96a397120f348275677acf25accb3b96a2aefb078c6568caf1016203c40085210f3e1e6c84783350afa1f54bbe97af0d965ecea60802eaf5f106c20482ff2e2e5434bd7868726a62e32a86cb892a1a099415257af883a106c714c6ef01fe38a2bbec69f2efa1b24bd757b184c20032bd7c4192f575e5cb5757a5912634cabc3c39b071e0a92bbec419195a5df4598869f09265e1abbec41b08120bfc20e84190afa0f7c249977d17120f34152904f07365e2e4a68902aefb0dac34f86ef2efa04d49b5577d9eea5abc598977d11e65acc6658a8d14ea2e74553433583c65e2c3628334af17078ca6ac69f09264c669de8a84a11f183c98c4335a11e0cd41ef94d510062034bc554d587be5e02847d08f03c65c5c84783350f36078c2be869f09265d7cbd286cb0d8a1b240178caf1002203cbd585f90d0e535441d57ab87be5af4bd584131eea5b84bc6d78d2f5b1904542578daf1a34bc6088ac6af575b24bd78422af4b078c847975f066a5b243cd869f2f4a17c425c861b0c1e1b3ca9296bd2f565eb412097af906a15446be424187be108ca38977902b6036412080daaf5b423cb6481e30d3e0f7c40c801f106a20dc2a882912da623a44b2977906d651c406e57ab8f362434767880317225c3ca0987d2aebf17dcbaf57a5af4a078abd4c413007d5e9634f97a4af4f04bc714ce290d395e962498b311a5e2a12bd0c35717395d7e00485532ebd5e7e38a87430e825e7abcdc94515d22c3c6a98b2aa11f0cd484784b3095a078c34f84932e85536e365802ea11f5e6ca6d908eaf37078cbcd86cf066a12e4362908f02d21a7c4a8871f2e1e30f4b6987d3129e5e84bd1d7972ca15e860b4979fab7e00fabcdd08f03c60cd43cd8caf1002203c405979b29b55e762ef8af6af371a7c249871f2f3632a499f931aaf371c5cbccd79715ee377c58656b795e65adc57c579795225e566658a8eae872a14ba18a82aecf225457a508fa11e17dc243976703c55d4e53e971316c15d0e31f8d2ead6f2fac578508f866a078c84796b72e861b1425c83df2ea65e52216c03b08595e56b679754aea7200c36283df2ea55d0eb5b81e3211e0cd436283df101a1ffc0f78abd15762fac56156b7a11e5adcba1833509725932bc9c08714955d0e2f881e32a4a1b3c36283350f3e1e6c48689032b3a10446ba845308960a940dc8276ad6f078c19a879b211e17c4b5e96ed0d9e549436886c50f3e1a7c1ef880d0ffe5adcb6988e1007a166c34e8109000e09dc15283ad1ee22474b7056b7aa4a1b3cbb985f12dda5adc211508f866a1e6c0f18caf0a16146c400880b211e5d0abc8cb312f1f07bcbc6cab32d4e180abc5d6cf15295e260dd800cae870f7cba156b7858e0b0cb5b57878bba180c5798af515e25e0e53596f31539)))) (q (q (ReplayFast.packedGroup 6 0xf8454057edaf9e204428d851f088a5fb441a88370a960f6431197f1129623a415f9496afe31a5c59780552fdf409400657edaf9e147c0f1844512aa240c790883707b206e431197eb80ae0032bf4c0750019548e0f184452f9e147c28d96dd16ca243c949895b12aa1c8477394411e4220dc1ec86910c3a0f5ca9196232fcf097c01f5523805204f481e952303395f3e85484449db72c7c6688ae68bc70e2c1c6977715aa0f84555444589261f5476d85e311f217c42fc8cad09861304b1883d90a3e2014408844519565dee6f2893a9e472c2495e8c28888b00ac79186f11e5a3b2438c87150889508e1a2800d03fa00fa791c6990212055c3b28ec88bc73b6c0f184930faa5decb8b94e92f9e147c28d880510221124bf184c307b200ac34d8f2f2296058c02080611e4625a43b689331272508c47b8459068e1d142f157cd87ee2a72791d7cd2f9d178e58c8ac3164229ec5568af9060a07841ab88f50f1e178c79193dd065206fc4bf859722a55f8eb0291092fa7058cb3257cfaef65c5c25f84c116c6302c6f24f5f860a3d7aa74c69507b2241ca74577b9db61f54be7977b2fa6146c40284930e321c5479686f1088b11144b788e92faf0bbc01f4445afc61112be9cedb2f9e5decb4881e3092612fc015802d2fa65f5abf2c64b149d5f5e37887d52fad5f4e38a89e50e325f9440b869b1e5e00fc00382ed03ee5f4abf2c9110d36452c6d8803f2fc3080c1a6577baf9e3b6cbbd86f109261f5425f8f2d0ab63b2440397e0afc7250495e97d1114a3cac58f57e1967a11244a289412cfe1e3c3c5828b2e0a3cac55e8b1b161240c46fa8fb4afaf3cb422297d72fbf2b041fb8aaaafaf3d641fb97d6af9f3b6cbe797cb10223b244b796912fbb147c28d8762afb718b447a57d7afae2ae27accf5915455f6618283f71c0a2d8492a90a718560edc74389a0afaf3ca455e4f59954e3d6479257cfaf9e5a4434a86972f9627942b8859b07b2147c408803b007a4cec3b2812907ae00bc084800703a209dcac357d584125f4e13a82caafa32ae41f38accaf9f5f2cbe6c8111db63b22be5d0c3097e15f434a57c9ac8230a45f58b08af8b452c9c557bb95820f9c56a579f914a362295ecabd07ce2b4276dc1e309261f5476d88f911fa17c44ad8cad09821c5c68c880512aa259495e8a929db7078c76d97172f373464bc3c8f725ad5c5e3678cacaddb0bbc47456e18e4200fab6ec71712c61d8cb48c6c519595a1e34f8752ad0b2b0453c8aab15aa0d5c1f096e0a9d31a54a18803b13c951ee773834c9db72a4c0f18edb0faa124ca8652bda57a3cac577965d27794af66ec909195e64a145845053962e2b9c95e8b1e9db72014403890d218612fc260801f12aa256c015802d29fe257446f896312ca1c848ea871f021236c4003803f04ea0b2c101890306d6184c9b5838e9c530f845664753ac7e24746678dd8871f2a4c8488a88866f0cdc44d889516350cde58e88a516450cd6b8b978683c70cd40f1857d0d3e0f7c71485f7090e12145a596ed29d21e6c3cf84ad071e2e2436483cd209e5c7c01f83370bb61d4c4bb8453054a0e7c34e86f12f351d4e5c985a6866f38a419a85f716965bb4a74879f03c60e3c5c483cd2e3e1e6c36a86c9096612b4004869f07be124c3ea880d0ffe32ac68e801f0856066c334807b066e5edcbde438f9c5253a425984ad0f3e1e6c19a85f716965bb4242848703c615f42498edb2d0a1b2c01796872d221d4c4898903073a0e3c34e971f28f51d4e00480a10d9600bc2fb869f07be1f54401801f2dba5c7c01f842b0e2a5d9c34e85a90ea60e7c152844d2d6a414abb3c7150b4d5c7e16382c305495b7634f83df07261a7437889452f79414ebde894320a65b7c3209766a0a7414cbe456918bee12b4be3964cad0f17dc5c9869d073a2e44b2656858bee1a7c1ef86ef01fe1a743788b932f353b6ea74879f066a38a42fb8b4b2dda121424381e30afa3b6c365802f2f3e17dc34e839f07260a9447097ba9db753a40f1857d066a38a424384850bee2d2cb7684b31db60f7c37780ff2dba1a72933c4150622499a76dc5f708363b6c01f859f0b921a7409786eea9d338a45a581e30d3e124ca7496850d9e24c2b42c1e329d21a7c2499661a77a59625c9c41b172553a67148487066a078cb4295252f8638a4b4281e32a4a1b3c30c8485090e17dc19a83df09261f54b7697c52f9653a4201966112261a741ce8902a9d3078cb4295251c5212acbe5881705e6124c19a8487090a1b1436785f72dda5f141ef87d52d225c7c796869d2d0e0e7c1c994e8af97078cb4286cf09260cd47148487090a1b14a9285f72dda5f1430c800b07be1f5440397c72d220f1c17a96610d3a0e7cb8157c994ea2b8c80c8a58ad2325d4b48842aaf8f0c449b457c58bee1f5420d8edb007e238446e859f1aea1a74224839f07265b0615281bd0f1e2a2ab42ce29090e0cd40f1968517125b04be1c26510755b06b42833503c62e242be84c5100a58c47148485090e17dc24996ed2ede0f3476d87d52d8210ac20b803f07be5b742d356c187be0b1c16196c105495a160f1857d098a201419a8e29090e1214b188edb0bee0f7c24987d52d0a517c34e86cb020a0e7c1c9802f16ea5eecb60c1bd2d815ef69de8af8af77561cadf96b78b4e00fab42c3351c52) (ReplayFast.packedGroup 6 0xc147b0918711e961ae54d911d154961860f198610e2e61acc37c8fd12b561b6084802b025212f428f851b0ec961aec308717021a1e6c34a86972e76599428f85210a36203cbee876512ce04a40cb914b1b620374481890f06d561a648088fd03fa0d32c33caf115da540456c586596122ddc58358639a762bda97bc13725ed60b6c0094e7305961862498a9316626172c2fc18f01b1617654292a91511616e5858ab71596544c550585995ea2a7456395131565615e4f2803d005203f413981bb2e356156234846d06d238c2c28c9e517171c7c4ac410d821a17c45c557f7ab72070ab8bcad307c22aa2b6bd7f715395a4630381230c0558de22491aba8ea23d26afd6d714e1111601f8f51001904366af9717088a5a4401d90c113ca152c1ec90c32c6e3004483851f0a3624cc08689770e3246ac34b410d9abe5c5cb4890c107b2430c28f91090e421a5c08690b4b01f02348e056919abe5c5cc0796911716241c5b1893328621d248ab97cf026e152cc15d807005d60a64a08a9497172e2cc07580b95f22ab48f48a5eae575cac54b5691b01e357cb8b84452d22204c28f8b8b120e2d8c25a91092d56602ac0ac05300195fde1f08ac6afc705f49415691b01e357cb8b844503c63b3c5c5982b120e206ca18850b304a1ca2886c9072fc61d244994d5fb01e5fdc6af4e558d6a2c1a6afce552d22357c38c97cb0d2e147c28d91aa9abf1114c078e553052078c3ea98150de21c54c288813102a147c01f9691092620d41ec985511ee23ec41b82c5221a32dc6af5855807e188cc29c8350a96600441b825f2fd96146c078e55302a1c54b8784452d222e2cc15881b0a3e12d401f984db00220dc12f82c52fda1f4c47b8622b02b603c72a96912f961a5434b851f0a3615442a598150ec9612e55c8b61154560a6b48871716ca5f2c34a86970a3e146c2a5876502ae6056094982cafeb60d40174e55b01e11140f184930faa60a4c158e552fea612c0b3815d302a61344b886f1106e0a54148846d1abd613e31188fb00c9613601c908ab02b1bc42499025106e40f40dc981511ee0d3488658159206244c96c8d5f9abe2514c0a8c6d14fd612ec078e552fea5b2ac24c69f1e0944368868d5f308f610c44d8aa9308b35ac55f5843957635ac552510d9282357e58c910d1abd60f612f981d00195fd672a8445301e60a4c1588130a36142c29081e31d861c84bfa88f711f62e2c30e803f306a1c84c008835106e255400681d30d2240f415f897900ca090c65b83691e855fd6222980f305260ac4098e550a16146c7618b8b0e425fd4c17d6dd2a495fd6222980f305260ac409851f0a16146c7618e550e422e2c25a97f50c4560b6c1d802eb03b07c40dd57f1b002003272ac445301e60a4c15881303c6124c3ea945f096a60bc72a88f711f6607434a86970aa25ffcc16983d005d3956222980f305260acc17881328be12d428f97f10d3e3c145948b1f161a39545965841838e06eac1fd30701ba0da40cd583db01e60eec1a803eb05b03e407e9823007e0034ab981f1037606f4c168b29163e2cb4bef8bfeb05b60b4545582f888a60bcc1cc69f306f3c14549583584be20dac19c103001960b63c787930ede60b2c17c1e3305e60c647b895ab05f603cc14982b088a204c28f945f096a5fc6bf88622b05b214c58e582b901242a2c14d80f088a078c40d88150a163b24c12d825304f24344ad58259d9e1c849788f17106d608e01f982183ee0d141a683672e0d607e0fc87d2b03b1864656581b91f623dcbf05819b0223cb2c0bc9730ed2055c0cb5815959e5f4456a919515a5604ebbb891ab0230cdc4a0580f888a5b9ac06c3ed087d548e47c85f127a60f647904445aa461114c0689071715603622290a90a3e548cb8b8cab12762e2c884980b826e60261ea9807852a5442bc0c1ef2f02601655783ed152d5fe647b8954aa471114a9197f78be22e2ab6ac7192fb95a364a08b610dfa2a82a91d5232ff25fdca9184452daa43042a590c32d1a147c7649803831a4caab6ad8032fee548c22288350a960f64861968d0c26146c53f96d503dd600e22290a90a36147cbfb9523171612d4a1886232f9e154439496d592de4cac8b996d4b00355cc41b57f7aa465fdcbfcc57d2d225a3476457f7888a5fdcb46857110695fdea9184452152146cbfb88fb2ff243041ec861d2182152c01c97ff1986059c38c80652fde59b2bffc0f902065ff6bf7802eaff320d441b85510a960f64ab9861d07ae00fc00682bf04be23a4017897501fa330c3a8813cabcf0d341a295e700195fdebfb84452152146c28f95232ffa12d4bfc8622affb00e426183d9005a1a5438c966caff72b5c6728acaaff35fc438c8ec8afef1114854851f1716188cbe78551096a5fd641b95732fce5fb6bf4802eaf9f1a54be9869aaa47548c2be8cad2a4a12fc28d9773088a548c2be9159097e146c76181e3195a5494bf697cf088a15f40f18cad2a4a4094b46861b12b6256447f8f210d160034bfa8064afdb243c4ad97cf8e425b763418f6b007d548e22281e316ca5f3c28d952312ca256447487212fad548ea9181e3088a5f3c28f851b2dba204429097ed11ee23ec41a895b07b21c84348861d07ae0dacbfb936b027a3d0cb1180652fdd5fde1b5819d01ba5fd603f94751ee229fc53e832b2fe7)) (q (ReplayFast.packedGroup 6 0x4343cf879b03c62064b9985f10976508c94d85d5016a185433190f70e9600fcb2fc8350d2204f4017825f05ca0a9287bc97319861da40949816816b188c3b694dd019601cc05a83432ad2003283bcc1b018a0434249851f0a3612e4400880f21ee2a14549907703de2adc35a9790a0ef3b9c25c8a850a36147c24992952cbe1bc438a85df0c8241dab2fc51b0a3e4a5425b879f2fba1d940c98465005e0a9412f82631dba5ca287bd11d12e61d8c38c8715150a3b9c32085df0de241de69d860700fe019c41a98010d1a1a44b724c1b818a04343cd81e321ee0f5c60d880110063b241d686710e5a5ccc2fe85f115263dc4b2f8cc33116188c3a587490cc60dbcc41907708dd597e1d6891d123615b40718a9514fe5f6453e4c1ba1ee0314086879b18365ccc25d965f0de260a4c238a94b11704dc7de83daacbf17c434b97ff3056597ac41c91b123a15b483f885b152162064a08b21223e2ba2b80cb2d1ad62aaa60dc3d7018a43dc08684930a3e146c25c9701252a51d454289130c82177c66d860718362404a11982b0d2e1bc47cc8d3d20f618cc0a7803f054e61a4c2187b1128161a6590877b238160ae0968db098371e6c48185f92602306cbf851d3b04a2c3456a91d3165960967938ac316562b5c08c8aaca1ef04343cd90f710022444b0b84bd2ceb17c47a550f787ae0314086879f03c643dcb80881906c6585c25e98251d9e59d2c12d7ff198620dc0b38295207a0d0ab80c3ad0972203c54281ef15264a1455b50f787ae04343cf90f71032585c25e85f128464a6cb3ad7f12baf0d8c01f81f7242a0bac04a95d6a5371c64bff8696a1ef0f5c08684b9150a3b9c28f851b252a078c249929b284619042ef860700ce43daa11c5510e2a1a5287bc5df03c6147c28d92952536203cbf8800724d620d4a1180fd0d2e43dc032542383c6508c348914b2fba116c1a154238d2e019469bc6f11a6d4a6e2fc93011836240447e9423253661a294ac7192529447659896752d9e3d7c1f38ac1156e353c5594f5f958e2b549548aca818b04343cd81e3018a32a4499893b1a324ba4c4098251ebe60acc43812d1b62240c4a5869513ca161448694752602010407183ad09261f54c41911d1a8a3d84b80987395622aec6358abeae0317a4c39511da8ea447458e8bef1645447659e9475151261ac88e988b2e01447658d8ae31f9a4472c45c8f51ec21df4c3958878d2e1a6c38f89e4b057243c4818313062a5c6c980869ab04b6204086879b018a24ec1d6893325d2346465481e309261f545b2982b0e42252cb878903300220dcc128303049e003418a9883310e2afcb8b8384b10f2cf4c43582bb10204343cd80c512761a5c34a812d0ae260aac44cb3d1522621e5418a891b222a32c41c80f26356206086879b018a4ba449d8ca903c623f42f885f93102256c378871f2e1e1114c41986eb10b34d452b5883901e2cc498d85dd1a6e61a601f98690019620647e81e330ff1c844ad586f9bca12f2919c8cd050e231a062c1e3018a1c84c379232b0fb0e2c1c382b304b161ee07c802eb0c36174549523383c603143908f5f24661a5c2b897fead732ca45868b1f1b222b9a7afc72100762794c37869498c31c8401d81e312b623f491986970ae25ffc4f240c5821a078cc3085f1097612e40628717198631845b2982c9bff00fc07e97f498c31c5c630987912b5351654d8aa9154a31ac5534c618e2e258c4ac40c5821a618425c84bb0be21e7c3cd81e31ebe2d94c3d8c6111fe243441a88191a8a37fc01f983530a60bac41b802f0c463c5c07e80c49bff61847af85f116ca5fc26a2c5f116ca25e4bf8803f306a614c41b8959207a188c4fd8691018b19bc6a280c500c93186c3d98610be23d7c5b2810d097212ec3cf879b03c6124c3ea867112060c0c4aa897912b62cf4b879801106a20dcc128691049e20646ff831b0082015c01f8f170c4660d415f866f005e0da4088818f048604f400783ad2d72318458f8bed15cd318659e986b30fa2ac46308ab6b0fb180448d891d07160e142b683f51312418ac35ca9b154216dcc35587bb0c217c47af8b652da604343cf879b300220dcc3d987d1986252c474960105ea0bbc137587db002539cc1d8f52b0f73d7c0868837049e61842f8880d0ffe1e6c0f1890312aa0c0c4b28f4b2d0a29f453f90f3aeee5fcc1c24f5f821a618425c85f10f36078cb0296650c463d7c8799879921a5932755c12d1d5561c61178466a1e759943cd890312b636c4030871f025a04a4337970f230e43ccb0d844510320da406b823f08cd461e4bc89549ebf0434c3084b9101a007c3cd85f12c0a5994311879f03c63d7c38f866f2da6461c487894b2c3623a4c3c97d730e161e67a9987785d200fac38c12930af0dac06b5187901a007cb3289031b62018409490f32c36035caf4836a9ebf12e440687ff0f3617c4b0296650c4618ec071879f09261f5434a895b13ca614447f890f007a16144b2820b30ae3d4c0848007008209dcac383ad230e2b0456a8f5f1555461e48d891d230e23bc47985e930e23d84c398ab114ca471c55d5873870e0e2c1f983f504aa2d4ac38ca9b14c62a5c5528a99070e13443de83e51fcd461ec3898730e5e61d48c38ab119a22aeac3aca9b19a22a92c39cab7230e2a82c38d86b230e2ac488e8abaa30f) (q (ReplayFast.packedGroup 6 0x246c232d4b91521118e249874f2f1e12f42bb802b2e7620644889355005a2444232911d007e0becb0b8ee70e2a4a641a3866d08c61d923a7c49312e659e459e874f16522bd49548b0aacf312f42bb802b2e762064488911d26ab452c34c87152e1e42e401f511d9222119401f87151dce1d8c3b4834701aa19b2232ca171222080c0068315069908be062807d016a04343cf84930a3e146c25c8801101e12dc1178a8515264ef435a8a95066e250437884651f3307bc55b44658a36142c28f81e31f325f7434c87650b4e61b4094846308c2119401f805b005e0d0c16282a49f33146c28f89e5007a168cbee876503260654231846108ca00bc1528277000e06d404d8342845f25cc88e87630de26044117407d816a0314086879f0faa00ec4f2807d10161ffc40696791f3140ee81d8ac299d72c9c590877719d53e6601d89e50072124c25e802d0aee09cc7cc820b2daa003408186990de21c6459e968326aa35ac4a09843114a2a9ab6ac1bb120243027ccd6d51f325e3ac12c8fd21815e3e59e81ef2f1e5fee5608ab70d6a2acab41d1172d053e664b78f98adab3b9c01c802d04e659b438c8699020600340dd8a9503ae5c9cb65d2bd1a1a5a7e55d83e7159d01f605a803b13ca031408681e300fa59e62f890c0a52b5d548e9c3371a8a2d84786d873157937860b3969e98370fb4557474f9e1a08be5618b2d15ae5cbc9d2407d8076279401c879f092601f43a78803101e12f4016857704e6474c11790c11bc20cdc2ee96791a8a0fdc60d422f8e32063494a869901c6040c0af800d218218ec2ee8901037619b4119822f046a035c2338067075a5d546a286071c0a2acab4fc15f0d311d3e03e803b13ca124c3a784bd0aee474cb4f974112e200e401682fb2d961a64378815d128a3cd423697df156e0eb473756cb92e200e401682fb02ae585c236569f827e1f5494a90c10c76177454a8a8515265a4482a9891157a2ac45328abf10860b428e9c9731f325d048e996391e1b3c8c44a8f0c8e9f01f401d89e509261f5428f851b10021d3c94a90c10f8717745989683066e3394b9b474f8a3600ec4f284930e9d01f601d89e500721e7c03e880f2d3e00342fc90c080fb3b9c01c879f0f865b2c40c84bd2d3e2444015800d1bb617e4081809900fa0192b65c51f0a364a545428a9303de2af455b8f5fa6e62afa3e1c03b13ca00e43cf84930f865a7c00681030d321bc438c8b312e823d7c7918c6d2cbf34b455f47c392e6124c40096d522391d3e4b98f99223902d6062810d0f3e1e6c0f180b50f8617c425d8ecf2cbe5fec41b9801304a330cb65896f0e9d5feeb2f810d0f863b3c06280b50f3e1e6cbfd96d330a5597e08687c30976031405a880d2cbd614e4ba90768e9f614c8b9829505ea1d3c236585384de5fb4177970d0c456096a7397e71ea55fee2f88ecf300220dc01f800d30a60afc12f86232e1a3d4c07e8cc2a0ef580441b4f0daff6362460dcce5156d1f0e08680b510165cca05ac0c5021a1e7c3cd8c1b016a3c3440088031d9e5ccc25d85d520ee6094c4987c30e526004c418cc2b1273b3c40088ff106e00fc162984d89ca1f4a3e1cecf0baa41dc2f889030f866004c418cc3007e6134c4798530e9604f40175883a9ce00bcc47803eb04b04340628f0d10062004b9984bb2cbf3b2487bc7192ffe330a83bca931d9241dc87b4f998e321a640ab87689e1b031405a8c1b021a1e7c3cd81e31e1a2064b9985f109763b3c7cc98832cbe25c495f8913120660943948cc2b04b04a46d852bfa57e08f4236565f8be23b3c7cc9883304a597c66158258be23b3c489890300c26092c48cb6114f9620e2f8803925365ffc4b88913198620dc481815d037209bc178846cb0bf01dc3114f999f32617cc4191d2b0bf17c4a1185d521ee597e4898903304a015c01f86230e96597ac12d8010635575e03b95a0a1ef25cc87b86630ec53e662f8929b2ffe330c37891d29e1b3b3c0f1810d018a306c05a880f2bae3e644b884b71e1a6094394985eb11f097cc46c2e7054961a61828fc386ae3f0ac2fc10d101e148428f80c50f36078c34b961b2cca244c4818db11d56617c1b75825aafe59d676798009e1b00e4bff8f0d08da06140ae802f0d2e4094abf4f99abae043425c851b0a3e031405a879b09264a54b3a9423304a1bc44898903060600fc54282a71f32611ec2389409f33177c3208cdb1f32181c69e863320f6053cc345825821a12e4062879b0d2e61b44898061120559d6aeb851b0a3e4a5408684b90bf255fcc0085510e2a61b434c55d7821a12e40628493223a031408680b5101e5a144b997dd20ef1bc4c1240b598360314086879f03c641dcb3a88192e6602d41b185f10976575c4b892bf08d20bac178802f1d560614c45d1db007d575e40c94232536575c00683132ad25ca6ab981baaceb41dc086879b2ce902d605a907718360314086879b03c61f5440c97330be212ecb94861531165b2c773815d02ce058c032813d2ff9622eb9985f119861a542a897ff0cde0d9c01f81f70686016cbf85883952a5904b1c96cf11365fecc40c3e72fb31bf455b57298be2188cb948cc30de25f62c14c3e714fd5f6659e9881152a5b3c81483e72e7140a68148ad2ae535ffcb3240b5a0ee04343cd80b52ceb2444b3a9732816b03144b990771836) (ReplayFast.packedGroup 6 0x78c3ea850b0a36203c40584610bf2003459889010926550cb418a8d31424d4c3e193550d32169c08298b6b143124c5989683120214cc34983a507563d941d6824f066e4244b1ac7771061550e48088fd2a861a3434783a5315e0eaaaa1c8fd1b7d11862fc800d101612dc480807d03c6633c23087150e326282230c51b120201f40f187650ec658d423081932a85633e47e871712b54e6e7ba939b1cda305458e539b96462b449cd8a74b19b09b41d5568995462b341f69688aa87550c0175693ad262cb2c65c7150e9262eac64c8f12389631e01f81f12d99631635a8af2b1872cc478d8771252963060829825075662fe0da87d2b17b59fc4a053558de24d52c5dc03f2d9a0b0447458b999ca2c22c5bc03f03fa5b32c5acb31162e5974bb558b3a7d62682c58c1050e321a62c57c39904ce256cb2396e0b15b2cb45908b2b14f62b5c593972f2f4962aeb8798a6b153240c3e2800d2d9b5b3401f58a791fa1112c52c64b15c16036c52980d03ae5e22c06cd0d159e603455258a595a2603455358a398c2202c25e85770f3e1e6c03e936f03c6628c48186950e3e252c00688e92c0200fc16081bab14723f45c6895b0e3e62863478bc3007d59a638b96689bc3378404d4727807a1c9ac4ec20306895c76b8e8af8b13317c4be7960513ca624e01d9664b11328fc53e586f959e0f84552512b821a2bc272acb290d6a2c2a086ce55163d0316480869b218236c203ec10d00fa03143678caf101e44ac36486cf30bb1a7c2499790a257043403e80c50d9e32bc40788010d921e6c2498b3122554c6644f899ea25732a4367869f30ba3dd489596bd28ea4ef45788a6b153a5b5c5ce512b8d3e17743018a84818b4c6408680c50ffe01f44008caf0d8a200c34f81ef2e462ac455b912b157d4c660f1807d018a04344008caf26321ffc362869f2f2e24345948b0d15ce354c378895aa6332434778895a818b031403e810d2632202c4068caf0d3e54943628b3d04f207bcb918ab115822adc55d891d19ca30a437e88b120bf417c2d5531980fa043424987d5263232bc3629888a6331a7c24984b9263161769de8ab2af734ef4563577d95ba2c1c6aa8b08818b078c03e810d018a423ca9285f10d3e1e6cbbe880d2f725f164b2917312b2167cb6957b9adaa5af4b42577d80fa0434062908f0972124c3ea9888adab2474a0cd77714fd423e2498b310d3e6174bad40c580fa423c086879f03c61b14657850b0a36203c40580c4a6bf025c01f40c58afa1b2c01786c50e2e1a7c24980c52eb64d7c3b58957121e50640c69797306a5ee2a0ccb3928314d7e34f86c52eb6259c9af891d123237644218abf18222b4a9afc69f306a0bfc152826324d63dd49af968528334ef4c2c535f921e386e77395e6818b1a7c05ac3ad123a2a4a03ec10d018a386c05a87ff100601f4b91910d83de2a44791ca8f1d762ada03ec10d016a200c3ff80c500fa1e6c499893b31320eb44b6935f30dd02d60628e1b021a01f43cd8933127662640f187d5221a02d425d8c0112ee2034c4940b5b1321e6c24987d52e7612f401596d51956506459e8f23016a5a9cbbe85df158d02d605a93772efa2ac455d86fd19a14dde567937715895df61f3977d18d950665908ae9161e2be4329911728324ef2b6ad755066e20648e989410de21a5434c88fd12025f12886c0c51c36043403e879b126624ecc4c879f0faa25a44b6986f0be2581488686950a66279401d982b152a0cdc4a18941257a5b54b4f4e1b9c36043440187ff018a01f43cd893b31323b2449d83ad126625b4b99935f8be22a54a5c8a91313a4d7c532589d950229841f38fd4a6bf2abc54b83ed1fa9386e08680c500fa1e6c49d98990faa62744069733097617c4499893b180225dc94d8ecf041e2a54c508ab115762afc01f864b1136134415390990e1e1c445b48e1b0f7e00dc3bc877b17624d7ac50c5f1126624ec6008977253617c46008ecf20521bc434b812d313f00fc017825f2a2140a66369029128162763cd8933127662643cf87d5103225a479088370aa25cec14a85f11ea604b409b8697221218ec0f78ab114ca2aec5618ab70de21ca409f8cd1224e443c26888ef0bd622bcc4dcfe70f79626640084b71016300454a98979522415cc4aca7f31073624540579f810e3f02ba3cb27164229ec5749747155902d65838ab72f3e2b2a03ec0c5021a01f405a9882b1272cf40f78abd15622adc55d8ac309a21bf44529098a6ef1bf49bb58838faa202c3ff9873952a2a3c54688a50eee61b65b48a82b0a71c543b140b9868a02e41a657e58c9e5f92bc7cab107ce2b12b6acd151a1a22943bb8beb03ae20c40a982b7049e06a40dd800d00824702b3cc11f0885597e34c96790211585e59e935592824a544528b1f15e24aa45835295964a2c249548af2a1234244592422f9282251495e88a52d3d01f603e80b5018a043411792950faa17f43388a95151e2a4475d8a93151e4d545485295ac2e4a54b0b84932f1e2a54b6a86f11e6b3cd4b2f8abcadab585cb9d869930da59e62fc8694a52b200c94a5617900212e4ba5446396562c9c5908a7b2d5a2ab2117c10d016a08bc23188032c99118e05a80c5021a078c3cd807d045e118c2f88819297324447a55355908639b466588951192231c09285652c51447602d800c8e9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59f2630cc61068211840f187d52f36124c9ebd50d152542464b296ec98c35b9c1a0c46105a201f424987d50f361e7c2608007062e240c848880d1016007c63093d7268624ec1e683cf1ea662bcb9d869b21820e640dd81d70e5200f41058b3d0cd20ce41a096b51b3a629cba753d788c21e6c3cf84c121222034630880b00fa0b4418b890303c61f54c5890110d364304b41826107460a6c1e38913316e167c38a93d6ad0703fc2498f53062e585cb6698bb1c89585e3788715167a585cb4158bb8de20c5c1cc81bb03ae244cc5b8ceb0e2a585ac58c317315e34dc0eb98b0b16b5c4c4a058b199d6629c54758ad927e1efac53cd0d1519318603e82d1062e240c63098a70e3e1c5c4a596d33175629e18b8695315e2794130803d2c85424603e879b05a2130418b89030f3e11840f198a7212259ac49d83cd315e1c5438c98b7122542463cd831712061e7c2499091101e62b4c5786f120221a6c86080ff005e12ecc5896cd0e2a585cbaa58b1aad2244ac57c6950d2e15c4a9858ad862e1f541308d370746075cab483c7152a0cdc4a1987f182a62a655383ed15a1424618b879f0faa206425c84b721221bc4808869b01fe00bc13083a3078e6044c56509190320c5c3ea869701fe00bc1308d370746075c1d683c712e662b4bee8337151a305484858a780fa1e6c16884c1062e240c3cf846103c6621c4878105314e1a5438f871712965b3401f91811c8a07c41d6881909725abc7378a88b14f621c07f879b062e1e7c2b889e5005e00f413096432caf203cb2644c185a201f4ba890112dfd118603e81e308c23b3c90684c12152595c18b826d2ec700fc08283aaa15320148545657898201f4b2b880921865bfab2bc461098201f490682d103c6206c28f97632cae23dc47f96ff106e15c41ec869104ca00bc31181370749595e0068319020e4dbcb7c890307b2059c30e984e8983118403e81e309823d9618b8f64aa471c6401f44c185a2118403e920d0f363b3c0f184c12dfe15c4348952311fe0e941d58295005e04dc01f81672dc9548e5c1890289835d8c03e446185a201f42309523100a201c26090c3097e58149b7802d03aa003418b98a7120e2d8c48183992cad629e23098538faa603624997b7951e2a2cbc4cf2510922a4a8dfc907237d548e23096e6a6ef0c5cb6681ff007d1186168807d0f361e7c23096050976041c07f802f29c6240c3e2c7c5001a34de13081ba88c3200403e82d10f361ffc3cf973b26de1a6c860869529c6240c3e2846112760e64bc44461a9c662a438a964885a323e403e82d108c24ddc69b8d192a464d0cb96ca95151258beb898ce4aa9f08a416553778be20b441ec85f900fa59dc0f1807d05a2118469b85f1098600b4260881103aa147c015833f07b258c424987d52afe553cc589376aa9f62d4a8ed68b15254dde48097b707ba25bcc2998ba9a6f0b4403e85f107b217e4b3b96e688c317c416884c3005a0cfc1ec9631098223e403e88051012075469b893b08c259acc5885f9001a629c38a954e9a6f0b442f884c3005a130440481d5100a156c19f83d92c6217e403e81e3092634dcb3b85f912020034c6098a70faa17c4a8e937715255476c6198b4a6ef161448087d50ce21c54aa783a3049e603269bc2d108c317c4261802d098220240ea83d90bf201f40f18d3700190b462fc800d05a211823e1d51d155111862fc800d00fa1e7c230851f0be258bcb9d866926ee139cc5884bd005a00ac48081e30f86632cb9698ab92de3b62b96c5f10cd262c448083dd2e59628e54798a19aaa550ac3fcacf07da2a92aa1cae1158a33bc54d537789ce62c42fc88f926864dda230c5f9001a1184168d5430be2200425e85770ab65cec40187ff0f3e17e4480807d03c6124c3ea867126a634dc16898b13156161438a954f0746093c549980d951e2a4482a97419cda332c4218125119220ac41682850efa264a168c5f10bba1f5459892952e820b4444a8af52c8a180a168c9412c721c4437e8b0d15ba2bb45378ccb10861afc16856459caa2bd2aa7c9010d32169c1cc96449a6f240447e987f1a6e3914aa796ccaa8717e400688f900fa24ec2f88801097a15dcb9d87ff0f3e17e448081e31a6e59acc5898ab0e2a1a641cc81bb0f8e5d9a69bc90111fa62bc1d5868f12b511863cf85f908c234dcaa1800d00fa17c4b9d98b1097a15dc016802b09ce24040f187c32f6e0f744b78ed90e2a62eabdbd8b112025cb672297672d99550e2fc800d0be22cc469b84612e76177403e84930faa4d4c95495432d062a3494a9653914a557e672977caa8717c423084bd0aee5cec3cf890111fa01f40f18c613146256c4b2871f31754aa659892952d725cb430192a91caa04346358adc9a6f17c423084bd0aee139cb9d879f0bf223e403e8d37268662c49bbc8192ece00349aac901318d34de2fc800d0be22cc403e88f912760f2c2fc8461097a00ac03d85772e761e7c48088fd0bba078c24987d526a61f0c68c880d003e4d54378868f23aa0eac0da93771a6e03629bbc371068a2cc46ce97b715124ddc1f69874a6ab007c2f883ad0bf201ec27389010d32169c08283992d9a62dc0cd81d7014203647ba85f1166217e448085dd1b3a6034544974f26ee34340be8a568f8717c4b9d965300f911862f888f900fa12dcaaf879f00fa) (ReplayFast.packedGroup 6 0x1b3c34f8105007e0974c6582cb075a075c82957b792b223742d3574f8982078c3cd895b05a215f4ba186cf2a4a124c3ea807d26961a2cbe197b6ae870b4436286cf2a4a17c43cd869f03c6124c3ea84b9096601f459e97432d726374083800d062e0984c7255ad8d8a1b3ca9282652f861a2c9a595232b595d0e16886cf096612e436281e30982183c59e807d0f3e549430d86d10f3615f434f84930faa256c40688ff121e4d2c00f961b020e1a2c08297c32f8a066c06c800d04c206ec1d181d7075a5d3c48e8ae7163e5a0e26887770f795476c7198c289830b4436797430d8a1a7c24987d52a3a12ac5a584c0aa3b0b4436797430d8a078c24987d500fa631479696832a3a598ac6ec69d31c246b418c971ab18b549413298dc89833cb4b4989192d2e212458486fd098230a2c29d56504ca38e40e89852ae870b4436785f10d3e078c3ea84b9096601f4ba198dd2d26631447f98e599ae0e8ac6ed52510761a2cc72585385ea55941525743896654942f8857d04c26314b7e934aae3b1bf46b656d3852a20eaa91d565074d52665588ab31a862aea847cab114d22b8454d8a3f1589417e55b8c1115951e6e16898530f3663a434f84932e85367616298dc97770f345dd479b9b3a0b4484786c90daa2e24c2998e931ce1a142be81e30f353676168908f0d922e2438f872112ba5b4ca4c803e8f371bc43cd905f09891e6e59880090de2124c3ea879b095a20343ff8cab0cd24754b8e801f235a0c4403d836b01c23674c71974e8b5705142d5508f85a2614c847985331d20b4434f84932a465d0eb30849305a21a7cc2998e7095a5d0aa91c2d10afa1b2c01787410e865264a9158ed999e2a3ac75d6d51525614e16886cf31ce12ccc749852a0a7247482944c19e5a2cf4b4984c1123963a65a598e785a2078c03e857d0d0a4d2c34098e7318a130ac73c6852a4a6396c708b832359638618b8261075563165c28c60aa471c54a9158bb95421ad454e5871b18a2c22c30c3a3057e11a2ab3d565311a00ba199c2ef08d90b4616884870bee0ccc34a4cb786c661c465b4f29afa23ca4bdd524f95c629d46cf8a589dff559c3b2433385a2121c2fb80090926493c199869b218220d4980893912762d8c3cd8eff2c7a1bc44ae905f900a417ab8ec22f2e39585e54e8cf314a10cce199871705a2121c41a961730a5603666e973192f60c3466d4e299c522ae2b0bc493095a12cc59e986086670b44243924f106a078c199980d0de2124cb0b9672a173244485c5719900e3b22199c6f10666585c54a5659955a34d452f561795224aa66968a8e86730bac233823305950cce25984ad0016002424385f70d363cbc01482750252430498084930ffe585c01f83330de208bc54a4333901a1ffc17784670596082419c833318c1493e16884870bee1a6c07f92a931c220d40f18493249e58f4b18d7872aa5493e95482d1090e20d42fb869b01fe6384b7382d12cb200b424385f70d3603fc95498e12ab658c441a90c1090a002c0f19731100e493c1e598e52e320f2c54a86f10bee62ec49297c7128a2a041f68a7cb1cb4d0c4b488f7317623a416087d2a49f24ec47b88fb249e1f4ab2cc2d1090e17dc34d80ff2552556cc70883521821bc423981e3092600bc2628279079a13b449d88fb0746097401f85850e2a2cc4c7296592cc259ccc0887ad0bbe18cc26d8a892006282ac72c8052e61556e5b184af2ab5638e4a08945114a61fab98c2d1090e20d4b9858e18f3612c4aad893ab03f206cba2c90d303d4aa616885f7090e1a6c07f88352e8a1c5c860871f007e5b4c9549852b1bf2bdc2ef8edab0333cacc6652a9890a124c3cd879f095a12cc258802f04ba60649548b91121a0e5c3e998dd85820a92954cb3d0faa4a5495488192d725acc1728e6d075a0a92c0cc25d0f3e0ba447482a512960e5c630574585a2121c41a85f70d364304c0698190faa124c07f97450de23cb482a8940ae8b17dc249879b0f3e12cc25897c7005e2a5437898db2e8a0f1cc4658db928a630c69687c2ae8b1bc401f97450e2a4a546968af52c8a4ef2c46c25d31196066c0682d1090e20d437884930faa60641688487106a60342fb869b01fe43040f18493095a12cc25888192c2e00bc01f82e531960974165839703ee244c63058d9959a31cc55158d7a3d22932c6ac1f70595634e58898d195be633e5148aeeb19b2b8c5798b1b2dbe350ac65c25d2a9e0a92c5dc03f05f2631ac06c2d1090e1f5441a98bb3019631e2cf88e8b1872b446398aa6b1771ffcb98ca950de262d2b8ed7312e3931863cd890286831ef4477950085a30d04168807d03c63184c5d834100fa078cc618e39862e38e2c61cc6100fa078cc61568fb1621a44c538b8307560994135802f026e0034b4796f8b183630441a58c3adfe63063488b83074962eec5885710d22629cc58869117060eacc5d826502ce0034017813700c962eec588691075609acb9a58b18d360e6441d58a7862e6332b47c16700c959f63908319020e49a4b7c4c6186820b4403e94c12b0511860f882ca86830d04378846118c2417ec5a8a9489831124b4b89410f163cac15d885f122e2b8c82f8b0886831184630807d09820c5c1a082d103c6124c3ea98af04c20e8c1e6829f152a5a0cb3e81d71a6d5a0ea8e98bcacfb112454a968f127e)) (q (ReplayFast.packedGroup 6 0x22da22ec45d101e1e6cb2658e78bee632634b869501fe151c01758c5964a355c59458b98d3e5e5ac58c69f314314cc34a585d820e2e9c8d683a50d3a5494a6d813b0ae61bba22ec79b08ba5a6e37898109d5b0eb4756445d8f364e6c03e845d020a59b43d58a4112620c5c1d5566d91f646b4b4d539b866e369a22ed39b00fa1e6c40c985d039e0c5c0038a410f3a0e8c1d5812d29aa00bc98583ad039e06bc52088192cda00fc165845f08ba626cc50530b8be2549498558a1866e6284c51d6551281628648e8e6f2c8a39b4584589ba9b66232b36c07d0faa59b2c2eca41066e0a6414f81cb2acd5ec610495d9859600faab3cda70746240418c831104120b2c01f8b5b96b600329cdc79b0f0201f43d58909273534de1e38e451a6d4e6e47d8819066e01f43ea8da727365a6c07f802f2ace0684b36803f2d9a62dc4a082a703ae3914b578f71075a250c0a9870f2bb234343dd8a75154e23c48e689a2acdb0cdc2df85430b06169ca6d84c7151a3454c5c5567866e369cb4d88f92cda559ab4dc8fb23360e92b36c2a709da0cdc08380ff001a00bc239855b0a8e1a54248869f29b6131cbcc8a8d094e27fc68a98111286420c584556791f659b41388c5ea7371f5419b8da711f6206403e802d0052617412e9567074625cc4a083ad05360b2c0eb969b10321f549cd97971cde05b434f97b1311b1da42918766b0bb23ec19b8da7235a041c47c966d04c206ec01f83a303ae0eb41e3897312825a6c9cd97971cde05b434f86950b361da4bd8d8652c7159b601f8b5d96ba0032498ca411262073a3cdd7b10f36202c406807d0de220dc1328a410f5623e447d890930ba1c6474e8b3d31be0eb49068ecf123a1a7cc5896230a960f242e9966cb0bb3b3cbe2d20d007d5ef60b2813900c95ed62ef8d7eaf631e6c9068ecf101a01f4a1587ab11f200fc08286970d3a152c549869f123a0eb46489534af23536cac1570792020eaa72bd6c91cad536e36394daa907520c0e7479b8f362a522d5c69f2a4a247439c82790b550cce20283328f371e6c378880b101a1f14484807d0faa1bc43e297892e0e2a32bc4c5f10c762cf4b93c6c50c3d5c1e4a0894518b222945718a75221e13446fc970719a15c6631f8cd08f8b2a343e28940aca7105401f479b952a1e6c405880d0faa2cf4546965315c629d45848c290dfa13448188df919a2443cb83c14f11de17acc4d56c1a35a54923cdc79b121217c403e86c5180e187c31386632169557e546965316121bf4c66546b8a9a0032a16c54d007d493e016946a8f371e6c40587d51e5b2a54b938a8d2abe24fc3e2c8a531991e6e3e2880b101a01f43cd98ab0b9e17247968dc701fe50b40174f2daaca3cb2854d173005d414e53a8aa703c2493a3cdc7c51016203403e879b018d41261dc904899d72fac5718a75154e2b44268835d31922e72063c7d52e4e0f7c06383112151031e82987d52e8e33ac0eb80c6a0a71f54b9296c1018e075c5468d0d319a24fc82940c7868a0d341b880c7017e3bfab60d7252a3a61fc49f98a28f3723dc47e88ff0f561a5c07f8a410f36535614f83dc8f8b1b1c365802f101a01f43e295651e5a50b60f182f512de5594b60846d06224a640c691ad07465c1c13082931b3a0d32796c8f711fe244c3d5840328591f1640587d52d261f5403e880d10161b1c365802f0f8a3cb485484c709ce13a4188800b0bee00f41038903192242a41a6807f254a2a12796c69f123a0eb4854831103c63cb2854ca8f2e8e5c4cb9298a130fd3cb6c6291ad020e1a2c24897b1074524c614f83a68f8b23dc47f87ab14820a7c3cdc3a303c70f7cb93407d83c613043cd982700f90b462fb803f020a1a7203ec4c105a201f4367857d1262131440486c90f8a6172498c2d100fa1b3c36484c10f8a1a7c24988032f211f16168807d0d9e2e24260857d0d3e124c3e283d9098a5f0c85447c585a201f45c486cf0d92130434f84930ffe2004b9d97c3166256b4be297bd1d762a2203ec4c105a21f14796807d169615f434f849329aa1b14b8c8930a9ab124c26290a9900a5982796c2d10f36078ca6a85f12a4a5ed4a6a82d10f8a549434f84931e5a5f0c4984f2da9aa17c43cd869d020a1304168857d0f8a456436281e30c32549434f84930faa42a440288071e5a5f2c59e800b2f8e0744c73956505ea623401f85a70b522374236816d0e7e2c14bc48b08b1cf639cbc48a8eb1cf598cc6c54d58f8a0b442be84c10f361a7c24983d9098a130c40285f728be5d6c365802f2f865bda3e2c79b05a2078ca6a85f12a4a12cc03e97b505a2535426084b300fa17c4a92879f0f361a7408394e30f8a3182c72c95711ee24d2260c4c129ab5354168550daa1a5d6a6cecd9d040d637679c903ab0af007cc2b578daf1a5d6ac62c9010d1246b2be2caf52d66180abdbcaed0b6e2b62bdac68b31b95d3e3ac846cae8729ac0f08a9cad8325bc17a956508da11a40ca836eac3b4ef457855ada77a2bca829cc152c39130616886cf0f3615f434f81e309261f54260974320a6204c255807d2b5a5ed2829c4c105a25d0c36786c52a4a1b442f8879b03c65d3c004800b090e12ac34e9053021200e45a582770892205c17984930faa5f141eb96c0a0a7078c3cd84c105a215f4ba191592e9e121cbdb95250956205c17985f10d3a) (q (ReplayFast.packedGroup 6 0x5a6a5e5c3a910662f2a6f0c45d08c6473c4398871018e378407f883f2cee5b348298a94ad9b55945e588330aa65a761d490c529c5414e07f897320a61bc4ac186992b82240441981331c2a626cb4dc3df2d9d59de34f956792322a4a6f0c0ff107e1f546f095652ace57045e588330aa2548c8fc972e97974dbc34d89010bee2f2c1d455c1ab061a64480959b90660ea2ab3c7d51e59378654a883f1e5a25cc07f9567106615442ea90530de2561407f9583120238541d483df0266250c3b48de1151a226cb2255678d321bc4829c94512821f0c44d987e9e5b1a7ca6d8a951bc3246458f8ae716522c3444d8d108f375954c08446388ba1e5c796879b0faa031c40784630622100c9cd888d0b0215d441f905326de100c18887d50d2a23f45c68de103ae39141d6891b2d3937861a6834506ca37829cdc3c70f3b0a5c1d14463907e118c9cd83370f3a22342ad85750b02559cb4d8694aacf5abc3388901066e250448d83ad0e1e0e8c1278a912e822a3a3cec02d078e0a7414b83a30f3a548a829d69b15293cb6063964c8f3711743cb80c72cae1e6a3e2c33712851e6e41f83730faa20643cd83370f8a223401585750b0215ec4a086f10d323cb44a096392caa231cbcb872f15113cb64b987630cce605a3e2c3730f364e6c14e829705460e8c18887c48f371e6c59647c588c64e6c19b83a707461e7608283172acd031e22e87950f2e1f54433880d101621f443d888911a2235446980ff018e55943ce87c51db30c44ae047c5aaca03fc0f18169080a1f14a92988a8f8b1bc43e297468f3b03fc5ab879d1db23cb20f1c46908da063c1b740c7818e1bc407f90530622566c0f183a4ab3720fc1d68ff9026e49343e2955f92362cb2829d51d1529031e0f180c696af549466140c781fe234c46887d5018e0c441d28ff90266330c3b48f2c818f03fc3ea8b570d2e330c47e80c72abe5d1a5abc6d10f3b536c7964681a0a62b9a2e1c4d119a21ef42ef97428417202c406845d2cee170c47b88f911f624243ce959b0836106420e820b171600fc340871f16ae06eaacdc07d0faa256c38f87212df2566c01f96cd1b9e099c72289650756630607f83dcab371c7c27487213182566cc64c9652f15566e1d687170de20f7407f83ab04e20b14c64834d00fe2cf469d86392b362bc2c64c6f12c4b58945468b3d2e86566c87a58c1874a041cbdec69109220032b7cc7170e3e13a437891ad020e1a44248800d04c206ec1d181d7075a5896c668a8d0eee1ef4acdd7bd123a1344829cad90d6a2b725c5d6f9174d1a06a35803e8b8701f43d581bd2cee202c406845d0faa290434081cf000e0c5c2e18b8b12ca535407f96250756253c20c841d19860dac050959b20a62a343bb8a7d2f832a0c8e38a609717073c5208b8b083610241c996c705f2591c2cd88e8971706bc18b83ab01fe0414a6a95d9171600faaecc2ef0595170e18b807d0b860e8c1d488dd129a03fc481802f0d26160a340c80d1482117414c829f039643148cf820928d65b1c498868102c65762a35d46b2de95e2e6e7803eacef1174b3b88f711f62424bc594db318225947728c912f816306a6d8dcf2f92630477284092dc2256ac60d7c92d8e5f02be4c71f12a55f061d2868512b55e2e927871712c6254ab3bc45d00fa1eacbc59676af7b13445735053a0a62c6abc5c96512c6203452097bd039e549418b8ee507520e8c344978aaf7b20345208963053e072c92797bd218a17c44a6894f083610740068903007e0e742a6869cacef01f43d5880d08ba2904b3b97c1039e549418b85c31dca10241d5868512b1170e18b83a9074603fc20d84092d8e00bc17c85c311d15f064068a4108ba0a6414f81cb249e4314bde841b083a003401f854d11d216747db57bd948224c43428680acef2034520871729b60a6414f86810836107460b803e8d030e8c47f895a88bb117434095b529822e2485583cf005e152c9b79676ad472034a154da7920a5a8c8c04ceb879a2e22340ca9508ba01f448287ab0d020cdc67581c9039a2e248c0966b12760f3c0178da7001a30345d34da78bee63242a3874d231133ae22e807d120a1eac34083371032290467581cb035e2e248c0966b127625b41e78301005e172c2c185431b4e29ea675c9050f5629040e7829f1276413c86286c912ee003452081cf053e43142fb8b5b19d65ec6203972f880a00fab29c4172ca55a3eb8f803e8d032a54406807d08ba24143d58a4126861a040e581af1712460449d88dd11be0f3c01785830a8629ec1ef9389af92251253dc31707560b2caef4681901a117403e89050f5632ac52081cf053e24ec8628a7b001a1bc48fc86810d0a3d1401f8931082a5472862c319271129ee03e845d120a1eac9a18cab101620343ea81cf053e413c46e800d039e0a7c5208a7b19d60f7cb924ceb839e0a7c14c8a41074624c418881052f6129ee2a685a7098e29ec18883a307be2514b208d152f8129ee53d8b1b2c82638a53dcd15315233aa22ec45d14f63b3c86296c92eb9431641a85530d221a34341854b314e5a3cc604a7b88ba29ec799d409171929ee22e8a7b281222da53dc319020e61745d3869d29825b242a58551005e5ef401f48b7a18a20d222ec45d15291e6e53d8b2716422cac44987772e5e332c7368f33105643fc3dd81250abe) (ReplayFast.packedGroup 6 0x1ee42ca98f4b21b031c545590b90d2641c13283cd16ea431400683171c723b3c90683a93213058401f59079712560ac82c8690d9225a42e893d3127262343b188f90266199c34b869502ae152c6008196b207152c2c153a385aa4e8abb5caef0c8263d435e976b320315ac48c53878d724e1ac7fc02716f2287c5a885bb25421cf2b93c5f10cc25c9a6a6c7d50926353426058fd96f216ec35d817b0e7527e65bc924920462d42200cd3d0c82336c2ef814f009618cc1918037238227e41858400b1f7194c66a86b51bea427ca9c891cb1f34f1495658f7985663d6388864116a22de4c5ac6bf3169638e3818d84b16b488c48e5883894621743c5574d931227cc66e8941128a22ac92c8fb507e20ef2b92c59124854e9e45296131a2a2fac677859507de054c01b89d903d618ac9d356cba7063cac6678cff1a2a4fac5f582890ad204948cc56a392de065464b40c381862a3ab44c3cb1271030e0618a8cab8b25a449c550d8cce0c3e0ab8129032d030e06380c308921f54187842f18162a1453088a51a2a58446d990e5128216545f58153232600dc82089f911ea100418691c0861f229406180c7102e1f544a086f1061e17c43678907084e1a5c468807d1e53187c231d24d0cca42d2187cd0d17d60adc45289411a2a16542248671151629845408a85232636cc87283e719f2272c4e9904111ea0c3c000853b105220c442691a881872a4c06180c7102e1f542318f29151d4ace0139315140e129279cc6c526753ca654685fd09da2294545968b2706333c67f8bd10ad20a24092919d004e281a231ca8f151a2294231844915162124b458ccf19fe2a141d6882b0bfe093c47a830306f229fc4c5c4030745030e5498a8f01861f540638817151a229468a8941098e1bc42f8898b2cc63ab666798b117a1262e2f88c070ba21984362933b1dfe23440ab812900fa065c29480c90c41030e5478a8d114a620c06387d5151e2a34338898b2e4a030c181831117de1d4c79485ff1565030e0638a8f151a22944a0972507be11240618ec92cc633fc4248eac8187031c3ea8a8f151a19c44c5972507be205c2e8950d1e72343468a81d7098e0d141a6837101864acaa86c8fd151a22944a086f12a1a1a7c34a853317a22a2aa86cccf15153ce606388170faa124c260950d316a234434f86f12fb9262eb9284492d12547479c98a930fe5d34b4593eb270624fc4248d0d1a2a333c67f84750ad20a240d18bd1105616544c58256a3a75714528865f15b1443655f8d8915a5117655d88a51579031e54a8de1018e117443789050f565a8cada910d0392073441a8b890a9642ac017812d20b225043789748a21b3784063845d10de398648287ab10de50aa65bcab31b122b1a22ed1d32d461174063910d2d9639844b6880f066e1f543e2981107be1bc4c71883f181e249c4948cb70a6663cc414877715c22c746888b06996f1a5434c88fd120232dac79cb2316123f3446358e39cc224146f098e312760f4cc7982290f5563ce96c914b0d2e23f44808de6b1c724145c481cd0f555b2e886845d2d461f1495e969f0eee203cbc783370faa2da2886d6a308ba031c3ea88192d9620fc88698e2b1e320a454758e3866e2a44464988314ca0b6c55756cb89da5b2c886ce6112da4432b65c3371eea638c5478a9112820eb43e2988302a65b2cb4f82b714ca2abc3bb87b905b6469c2ca88c90886159c4cf87332299638e482893b209e1b244bb4e719ce21a52c48caa914c63f5454c51d3ad461174c48880f23a5624619b9891179539c6299882888bb031c22e8c0f079e1b5407f96a310de0cdc4a087c50de20f7c7388696ad47031cc39887908ba20346f096a303de2aec55e971d156d5a8e43c89052d461eaac39c8790d9225a48c040c7818e2a52c0bc6bf0d7a3372ba3c09500195a9653b97a116394596bd7835714ee210c53a4bcb9576299455e96a5152d031e0638bcb2e8e203c53f81ef22522a145498a9130e619042ef83f907f6308c300899f22ca4d32ba3cbcb30e6031c5e58819302e638c18e87d52e8e63be82c8940ae8f083c49f8a8d2e8e2a0ac74c12f0d39638e10787d515622afc55d889b063a250c4a0815309a22da438787bf0ef60adc9b058179796206410787d5302e61cc1fb8aa9154a2a6cc45cd4b11365d1e3879746b0e741644a15817818e2f2c3ea8ab115762afc54b889b064e250ab97c2dd11990c9e32584d1064e3a4265bc129196d2f2e5e58a94a94303f434b45019352287c2804bcb818e2f2c433880b101a378453f94a12e5e2a32ba3c4d112862da43df83f907f65d063bd9360ae5f20dc52087ab12125be447d88f71506324454284d1069a01fc95256f9836a49aaaafc365148d52865468a611ee251d4a508b9d14f947363bd91cca2170d84523505383be442a280c5010a06158c2de4f2d82ee26826f0c79709812f2e3ea880b30e5118e5478a8d14fa36cc53040c78faa117441f80c708c621c48e7887301fe3784188969b1e5a203c8298bcb075a557c48d8b1f14f22b5459482db23d9414e07f869f0276536c1d283df152a24645468b292caa226c4a34f2d81fe5a6c188883f1e5a414c54a569baaca3b62829c9732d362c7c5738b291136192c26890990de2414ab4dc0ff107e388c5e5505381fe1a64ae088330aa204cc70a85d50ed2)))) (q (q (ReplayFast.packedGroup 6 0xeb4238836328ea649e546876f1ff91d663ac96c4b2470da40ca8470b22b154c613591195ce2bdc25093bcb1fb2aec6088aceab832ac46088ac498c71bc406380b71022318c41f886d1d32030c07f95c130bb5e0458b55c1907e246448d869f075a5702bc0cb1f15ce332457b56cd81fe536cae0957f82661da2631c0b71022318cabf86f10186409437880c305e6099401685f131f2003408390c50d3a0f1c2a889752d3b174c474557f8be21bc43628c0728460414be24c638de25e04c7c96cd0de263e4b4e826d04d655fcc2e86ef0a96318ac2ec13901fe1a742a8800d29530c64c2e94a9007d5a7637898f92d3a1bbc2a58838ad3b03fc09d969cb1f3154c767920d05a15efec3f8942af031bc4a6094db273a5b365d394090019561634397c2a6c7173cc8a533da67a03fc47c8696916f0c64c2e440187de63e219ac8af09b21ee205bc0c7016e2a2a061d5252b0902de063881701861004c6c85f1016e1b3c6058869120e4f4c03e8b630c3e49344b48665216a04dc1b8930f0d2e476c017800700a61ca439383cd104e081c1a19780816f031c40b80c30802636445d8335016e21b446888d31d32549445b8a8d018e205c0f7952514fe4d8c07f96cc916f20fc2f886610eda04c431084932a4e2a3205bca8d018e205c0618401066a02dc0f788bb26c625141ef8a7f31b25594a998e39063222da9b1ca6109da250445788b1150225141f88b51133e286c5499253211a63f4544527da982549205bc07d0be2031c40b85d10cc21b1493e97272846188438c88fb0be24d8cc0088350a52154c348801b016e5efa19ac0c7102e030c20098d90de249f419a9640b1b321ac2a585cd096a1b342c14335818e205c06184010de249f419a886d2a4a56147644335818e205c06184010de249f419a9910b0a7494c96a93eb32390cd6063881701861004378927d32463b24ab286f1066a561417a8265204a5c0a19ad5652a4a6364c2982f50669648e54087d53236031c40b80c308021bc493e9655211a494cc8e8a88b1b364c4a92527d8be219843628c0726763bfca11939d11a225bc094815700fa065cc00862114e701cc0064401951a29cc06380c3102e1004434807d325e648c93e98d8ae6b55744348939127623e447d95351d9e3c8472b990b104e60042a99734b1b325141ef98d919563004a9a81ef157163661ef98d9324e5f42c91c86900fa64bc27688bb0faa49f4c918a6b14de194c537876f128231644a288b107be64b434f86b30d6e63fc0f7827914ca00bc1e795351275648e93e886900fa1f54c9159298b121ee2c91d92f10d2648cc948ac7195625ac60088fb127207bc5c48ab332630994be1868b075164a66368ab3128a31cc1ef99271539648ec9784ed324625044589928b24725044589922b25f21a42a585cd0da6160ac94c94507be31643b78869117664a4329992d0d3e2a04825c96b209564b639c87372542267c50d85bb0946159c3c55929959632ac60095351f31648e4a283df18b221a42768c6d18e60fc45449923325264ae2a585cd0b0564a653f8a7d324f0c44b19d5331d2e58cac91c653133e26341ae869f17121ce46a08279087200546c281bf044149f643486c912d2174449c961d180223a441b82bf05360be2200c0c7151629cc93e8a7914d61dbc2008a6b128222bc45892d52402251293ed27d150964664f38fb4a4fb49f43b78a730803250445788b1080126d67da86bf136949f693e8a73018e205c27688bb0faa646cc918af715da4b549298c59128a0fc45a8899f143663f293ec0c3018e205c2e8961d14e61f54c8d991924fa31644a2992915ee2b1c929908d12de64940888fb516f22acc5a880ff07fe5a6c54e59259d3242a293ecc6d3236648c57b8ab324a64234818894518e60f7c1f88a9d16a20c445bc81111d3200bc132927d2359648ec939922b233031c06188170ba25874539992532566464563592b8faa64a6c8d876f18b210062008944b24b1f54636991b0ba25874c928af71566494c8468c59128a31cc1ef83f1153a2d441888b7902223a640179025235a09940838b7500196496c929927a11a2a4ac92c7d53247646c62c89451526480692998f894e7031c0618817240229cac7bc3df2d3e63dcc3f59118dfa29bac82c3df07ce0fb45598a9d31ef0c4474b9906a4031bc4c8294849f2b15b49de4a73b21a031c0618817240229cc58f8f952c810ab68198943055a0adc10d4f958de263dc567835d1f2963de2e899192c3b21ac03e99149f2b1cb427687d525aa2bc49e2870f0e2219042ef961d16f263d44e18a0b059e0fbc220894303020ae410f80ab014e181c7ca92a4ac3b2bc425186bd2c394806c8680c70186205c27688bb0faa64445358a7931ee29bc38087030ca61ad49298cd527d6217c5a8899f323a648c5bc8a1b240163de53585d10ede1bc46a69915324a1f549f5925325aa63dac92d91914cd648e38087030ca61ad44cf9075123a286c08e99218b761cfac8fc6fd15d96476380870316a22de435d83bb12396446c88990cb237077c45893dcaeb72bdc251975b321f15b43c558f7b21e63dac8cc5d112de645c4369172b22f00bc0c9989ab22b21ac2a586c70b05644e1dd93cd1239494e42e92532a4d644654987d5150a4234c878c2b0ede620c9f598f4b21f1dbcc4193eb127e) (ReplayFast.packedGroup 6 0x350cbc74863928a0f7cb88939d10d2207434b86950a961544bff8d27156664146b588629a4f174c7e3894507be25044588c590ede245445d8d2718da35ac85289a713be2a2493e94031589349e7e38ab1007e334c69382ed05165bc47fd5711a73a2e9cb82cf65001943de434869f17121b247e390f715c22bc458384a10e6e180c4a285a90bba5dbcc7b50f7a1ee02ae3648fc7171209e434f881d122a22ec4a0894518b222c4a2b978f1ff631b48528acb158e269c4ef80aa9ff72adc5598aaf1ff64c8495656cb82fa01baa2bc6c917121b4c43494569dff031c26580b71dfe2a2aa2bd76f1d9e174a77fc6f12d26204477f9456ad2721a403e85f10d9e241c661869516c64e74926854b165e5ffc1e69664a8af1bc4a2b94bd2c81515e37894bd0faa2044a2b55858dfa2b72a2bd4572e222a0a87bcb8910d2561487b54bd90d21b244b48c6327a624e447c8697025a00bca4ec29517013bfe31d97e5167a1b244b48c631dfe1d8c0c8818b0b92627aa2bca830ede207448a88bb0b3222c45448703150a349c669828b133226a45a89003136228cc055527d8ede349c669828b200602aa431cac724fa2a72055c76f0942334c301860910c6179401185b127ce1414055806ea8072a6c93ecc0106c6323a87bc86931f2641c1e682f31ee70994c9990c5001916ae483861e89971f5406380b71022132c2d596932d2e11247b98ae11636342c7b78ccf19fe0494ba64f739ee6192c268971321313e4608f93fc9ee735b45714f6f90be1e3461cc28912352dee18994028b57031c54585ab257e132c05b88110faa25044a282bb16f62cf47b78b1f15762c1c6368e8313ce465c7ef89a120ea165c7c88c39014e18e27b7c94507be1f547b98f6f2f753dce62c894524a62a2468a8a7e9edf5f7c2688df9188e01fc0eb92d896f716ac26580b7128a0f7c4da8b7b1ede29fa4dacf7314fd16aea2b89b5099602dc2d58b1f0ede353493e85f1128a0f7c7b2800d020e0c6445b91ad074a1c9ca928b8b21ee059ca5e83dca4fb17c42a9993901fe1b4434d45aba8ae4afc4da84cb016e204459e8a8d128225141ef927d1eca0aec2d550f78be2204417b949d21ee19bc1b4956508ce54d4066924cac3b053c6fc45ab87be17c42d5810706324dbc6fc91ad0a9601fca5e802ea93b21ac2a594ff0b0620e41cc88dd30a949f6a92886d24f916ae2f88a89001a16ac2a991bd3271515e95f89b50996031c05b8a93102217c4362945718c625141ef90f70c76198c5468941128a0aec631872d11761f5462c83df041e291c2688df9188e37dc03f814f03ae29f401b850125b20c444f580a9014e2a04a9992d5075a4ff2a2bc4c1218646f474c536390222ac44a28d6b07be5e3c5bd8a9aa57f02dc4088a82a4035594a9950f78be2187c31088fb2a6a3854ab2945696f70d8c17b881118c625bc2378469032606340ca802f324a007414f85c9048607dc01f49b58996031c05b8811151a2decc688a8d15262a0c542876f18b2494c669894510be26d453f50639a1623bc9e14b7b90226344549876f102222ec3ea90631f8e4fac62c8b7b150a251462c92530ede349c669828b240263ec5444b7b96f62b62831c8110faa318c9f58c59128a2a0c54283df0ede349c669828b107e480454082f72aca25bcb62883708da1724135949c9a2b465cc8c4c638b9e58725bdc681325a2b72265c0c7016e204410787d50ce22dec2248c63162259fc56f8b13162e343468a8beb056e16548c984cb02a6268c4e589d313ae33c40d481eb07ee46a4428827f1235318e5bd80c7089202dc408820f0faa19c46318b1f164a2b9cb828cc99a1a34545f582b70b2a464c26581531346272c4e989d719e206a40f583f72352213413e878c98c72dec3ea8a8f2d962a325bdc0c7151643dc4358e9910da234c468883f18c61bc406380b71022083c3ea8cc90be254945ab8695273a04b407c80fd025604a48618551106649343b488fb20c62c7c006803f17c207c45bd5063923629fcbbb8987257d332608886f1098a47c48319853123624641da868126c62c1c6648aeca6c71c0438186b50d7262cc57851f1a9b664da87bc0c7151643dc03e8c630de202dc408820f0faa64f4c7a906395ee2b9c58f876f1a4e1954bc0828b09422b0440e88bb0ce24d8c58687010e06418c7c196911fe9418e47985e523e2068c0d293dd127e22c41c683851332045c831536395ee2b9c58f876f1a4e0a2c40e88bb26c66444017856d02223fd2c9ed5b50be254945ab86950a9600bc07c80fd327759d400658f5816e20443ea8a8d150663d4542585395622accbfd8abb1992247442e8fc715622acc55b8abb0942614c30481212a7164de3b18769032219b2c98cc112f7257042508ac6b1eb12843b7925327d61c3c3c79527051663d287bc0c71516318c378993121ee64dcb2a59398aa63d32c9bc6f118c664c4c9b8cc33272330c9ce8029005a5ffc08459378de2318cc9890f704f21f5434f891d1232217454487010e0629fc1db98b3151943de014802d0d8a301c9ce90f7326e0422c98c6f13262493c9ce9025001a17e434b9939820664dec1a8edcb26b51d47fe5931b2621bc4c9a86f1273a5fbac9ac5f90d2e508c081983ab267071c13182a4b263318c05b8a930d3e5b54179875905e61a7cb6a896f123a)) (q (ReplayFast.packedGroup 6 0x380c71a4c578156627c4bb992d2fce315c0638813102a006429289331d9e20d42a5955d151a380c87c94fd07aa04cc0968137233639240b38728a9fb0a7c14d82429c07226c1b38e03155e2adc54b86fd29f9627ec96991d018e02ac4098667325a5f9c62b88150032149403e989f2aba2a3444d993907aa064409b993701c164f64839726b273226c14d829f1c16075c121993786ce638ac96c0ab15215f9e62b852501565f9c4bb8939107e2d9c0888a91151a031c0558815041e1f543b7889b0f1a549c46488c71c160a0c2b1990ba7a25fdac82c1bd32093ac647c80ff1d62534abf3cc570a4a031c0558813102a2a44c8597e7323b20fc5469919818e02ac4098667102a0064c7f590d80ee455ac7fc89b0faa231c2d48c3b8faa1dbc44d8d4d18755f9ebf381910056199c00c893b11f256d4a11929b31fe64341b38a8d1136638ac86c0df01c200fcc0a8269106d63fea5e803eafcf2d9c49d88f92b6a508c41a854b005e4a6cc7f97e70549642e06387d5037a370c41b883f320b2f8454658e39c0629fa62bc525018e02ac40988150faa1b3c5c486c904f2638cc8283cd05362a44c85836720b2315ac85c01904862a4482c90f9159e362455d5905b1c602ac29286c912ee2e2443b82790daa1b3c0638813102a00643ea901331f62a4482c98ff32660a94c82824306ce315e7018abb156e2abc5598a9727ba0fb471f94fd03d2315ac82c0ab0a4a2e2443b95b511f623dc36480c7102a1f540eb800d058a083404a938b07be4f74b208946b1ff27eca8858fb971263de43b94c0b1c7149436a80c71b86544262bcc5731c562ce4518bf0b14362848c158a38a86151c275589f8b96640a9d3c337163a2b4c59193a712815d3631b84d716aa0cb2b97cc27018514962928a94ac5716e446353bf92364f1447a83b9132e069c4e681c29317246c48c82890d7e48d4ba68cdc8a4b02ac063852513162c54588889b232b598c4a04c03806e3d8c4f5972e9317149405580c7102613b43ea8c031315452e3238b069807300c8ca8a8c9807628c58f498b96522c7458596390ede191c9298df51ede0cd49f598fe8a4b643454680ab2c5662cc055962b165214940638813102a1bc4c4f93bf0cc21b142f8876f1a9a382cb93862103ae23ec601812b165e42d41788369032a006412180df1b860a7cb0d898b2295627e055989f2c562ca444d876f018e20541078a211c1616542ef871109ae634cc7a4a25804e2894361531f8bee17e498f58f5928623d415b81ab26c1634e9478b54ac5702aca4d53bf8cc21b142f884b50b965c9c31087652c56300a956c26d0375149605580c70faa14949568b1516222b3444d894111362c1458b93bf12860fbc6bc991ca55b1f54c698b1d163e2b3c58398f510a64b5448c8941243e251435c86bb11464ab2c7acb07163e214c96a89190e5e1ae446388a33239634ea4d8b293147226cc5158d1963a2c4458f976b95e204346ac4525815625cc0638813102a5dac29286f1151a63446a58b14b1a3526cc59cd4b1651149633086c50be21f54bee988d31661d8cb9386210b52171429288fb180604c402a807902ae2cbc08480cb151a2a2ca4d8b29007e226c1729613118e075c41f96bf04860a7c72b576b951a02ac06398d10faa5daac68c0ab29362a4ac67ca4b149a304452e576b962a2c5c566889b15de177c3208c23277e25044a183ef2ed562ce36385cb0ec5627e57a919515ed619e6e08932b0ab23a48498838b0a7179403757df914e2ec2973c76f11ea0c2c18698830d7e3374508974d12f63cac97357bb91525202bc0c2890d7e48d2ba6c49b0bfe23d4186830b12f55cd666e8b79133e28740ba9920ae230e141c583e501e502ae0558a94ac430694a40557f9d3259d2a6bc317075146a6469957f18993fde7fb91a8a97b23eca6980ff292b0b1c1d25457a9ae1a5aa01c2ef29294d8e12e83a2a58f1b3c4838cc127a624cc6268dc1025a581492652bf8bbe2a7293ec88107a224e28d4d3d318c621a447c802f127204b434b4ffb8ba262343b181570cce065a7fbc8811f7a24e277fc24f1061332674c8f6a93bf5594202846c90c70c6448140b7934a46a2055c0ab016e204406387d52d2e2a3405587d5018e02dc224820f257e218c33888a5199235b2431c0ab151d16ae2f885aa899735b454740ab9dfe132c05b8811018e218c0558b1115be277c55c98cf18163fda4efc869072a349cb9a439597121a0cbe140ab90221f5405589df072a2aec4348ffa93bf1f5440880ab10d201f44ef890716c624cc92688dd026e640c825cfbd005d277e40894030faa02ac96389df1a4f00acb1049df90d2277c5598c6d20962b1a4efc869103a3b3c7e38941116231644a289151176349c2e9813f16a2269c4ef8a8924fa5e3c17b96f0a58f2044a0187d5015621a44b48c630e2a1c649e98939180223dc47d8945007e3c9c9b183df03ee4b1a9b1cdf926c5500e3ea80ab072b21a44a283df072a58cc74b90f78056588a1cac8fb106e0e5449d4f33aaba24e2055c86917121b3c34197c3128a515c055969e90c73bfc26580b71022031cb4998d32d2621a440887d521ee218c7998abb1ff731b4567896b05ee24e4b7888350ade3002799c8691e66642a431c7d510225a4ca5e8fc721ee25141ef971110c623e42ee8cab30ce) (q (ReplayFast.packedGroup 6 0x54d44ad93a7083a59d2a9ac6831e414e9e055895b2d8e15445c6869ca5cf23fc76788352d8e15cca995119815600a488c895d2536254c41a8683293a24e294dc02911ee544414a8d1ca23302ac40b9119298240940e883d7249e4a6c75897c912a62554390968e9d6300b441a8ecf106e60d42a98e711d6200fa94dc0ab102e446492794c107ae40940e8802d2b0e097c94d8b9525c34e74bac895aa53723f44a58ecf273a1a5cbff803ea233258c2e88f0b11d143e620895d8a15f2b9c34095c0a11755cca7b4fff883a3dcebe4803e9d83104c758c72112b1312e2fb8c4a9d1f3f1c91686070d021284720d65d162d247eb428b31123e5fecc5d8e57060a429a48fd68516625e34c7e963f123e1e243b7885f1c8139c647e8951121e389434b4e578bbe597408692e72ff539062ef98fd2c7e417c7158bf531063044912973525c2299271bd24f2c4538d6ae08ae69c572a6455790af14cd3896bff839f084534e64f48d05935a070a638c0771c69300e44f93dd055623225e2c49b30192dd644f88bd22322d42055c0ab152928860a18180818f5f3c92640ab818e02ac545476196ce1b545c38eb1126d14962a597ce81572a343ea80ab0a4a1d845ba8c0314420cdc5e24c579ada2bca61dc35507d636025e2c76f1789288606380ab102a204c2928b75107e083c5b381110ede1f54548905914422a243c688c9202a382c141990a944313b43ea872d14422a14330993d0a4263fa510c76f0f1a549c46488c71442128c1418589226d300e41f86710d3e1b3c5c486c910ee2a3419b8a9115122a3c78a8a851cea33e48c188c9144260445f5921f2486451c4e9919296eb031c05587d516ea11246018a8d066e2f165488a8f10821e340de8d05120217dc2fc8bd51c1600341278bc4980702ac5ba80c70892149440a86d317121b2469c8337041e30ec6018a9098770cdcaae8a91151e39c46948935037a25dc1788c7096eb2a3487c80c701562054107852516ea30ec3b78c01127225b462b8a911136300e5108c031c15315eb558ecf180254d42038c56987743e461d89771c4a24e261dcc3b1c4b55747124c3b98763896548889b312930ee49d88f92b6a4a6c7678c3a98af3004b558c3b91f6395c01f4b758ede149406380ab102a083c3698b890d92315c6008a911136382c5108b75180730ec4a04b7584ca2dd46014c578ede1b24c7d8a911136382c51089b5187716545448a7f0e062d8431598f498070bc47b94761818e02ac40a88130a4a1d8462b8c03187634e6b2098109a0b460c69685331a0931c671582a49877315c5838b1d06d210bc05184ed18e218ec29186650a3e2bc4b2085df0c6a30ec03f8d3916ce063c72480670c0e126c90f96cf12824d3c0a798b29a730da4c818c012d5623dc47d8ecf1a72610c1a48ddb187a4e2a69cc8fb2a6a395c203803e98e3315c5838b1d06d210bc00c80a32c82452c61d8c71098235345b388ef031e34e2638c5ab15e234ec2ef807f0c66037c263816d1d1d30ee34f86cf17122bc413c93a69807031c05588150ec20da440980190faa64b4601883f1c6d300e601992d11361dbc06380ab102a204c292876118ae0da400c87d5187619947058a211c82075c712884116121bf481b833509ae251c03f8bb107be4b645534c3b8156031c40a88130a4a1d84c968c0300fa315c1b480191d8216ac598908b31fe210461d8b090b521bf463890369d83300cc9680c70156205440985250ec2315c00c8fff113610bc10787d50d3e1b3c3698b8904f2422c3298e0b187616a42eb88cd0e6e16141558ec0a1172bccc8f8d6c9fff2c2442098fe980764b406380ab102a204c292876118ae0da400c87d51ffe18ec29186650a3e382c0eb8e25107e300c60086d33205300e44d960d1805389644d8e2517c1300ec81893b11f23b3c47d89390faa382c0eb889b06d210bc1078a892fce00bc088908b106e370cab98243027e03e41668697119a232437885af10ae251c15b8c02a117074c12182eb08a658cc84557e786d20bc41218dc3106d583621780a30d3e2e2413c8e4115124e9e37e9037245a1ce408d90daa1f3152c41a4fffb25a031c0558815102600647ff883f31fd3ffec9680c70156205440985250ec2315c00c807d106a51847ff852898af0da400c86c912da0654333988d0e2a1c649b5960d007d1d860558761018e205462b8449041e1f54a0593a68ec31f5405580c7102a083c40984ed18ae11249d383370ce21cb43b08b1b108243e23b0c0c70156204c33387610faa20541078c5708924e9c19b80190a4a64644208ad1187636242e5955d15791d8606380ab102a1f541078c5708924e9c3b0940b9512466e75d8a8e9ce323ec6488a8f1c560e8a3b0c7d50156031c40a820f102613b462b8449274e0cdc338872d0ec220fc7388b1b21f32e3c46389410ac6162c2dc8829143628449214e71907e031c05587d5102a083c62b844932324e9a701c1f304851d8629286c90156315c19b80c70892205410787d512722d8c49d88f9274e1d8458d884112821bc473847618faa02ac0638815041e204c62b8449274e199c29286c9003230ec2e585c50ec21d346e38e4701c203641b3961a98af1494bf3992d313e315c41f8b871c062a3271ac5f12815380e06380ab102620543ea9905113600643ea88c91c16) (ReplayFast.packedGroup 6 0x243c71b96dd807600f42118958a3af254c47b88fd084d3fee2e88717311a59a433391d711fa1a5c0948ffaa3af5f248eb802b0252371ab68c305070d5b364878952ad272b349d28ab8ad1f02ac4ae966f9526078cb19c39511ab235454555c1963e2bdc32985df17ea2c5c67c8ae730ba3b6c2688b690942213437f87bd05725a444d0558395a22c2452c9219154d553e54994578ea65fecb2e981311ab212454748d38d3e09063a98a9283c7090446888d510d23a640f188d29fff1c5c3658ee583261da20f1c0ab1d8220fc772871f1ffe00fc208895511fa243c0f19453875a4a6e48d8a9283c711a423681e3025208cc34d88330595493e2f880ab12aa4bdc47b924d0c46147c3378817031e43de1b4846e9fff04d409d944b08d93b96760923d12b21044bd3966e91a709044368e9911a623440558fff1dca1c5cb664ee5815609044688fff1d3203fc88c886d10d243dc5ca8ee4a23349a447f8dce9dcb48f44a995830d3a23fc772959aa1ef090474c8fff01fe02ac43685f10da2030c5b2869b0e4259f42a9803f209b106cb824fff848221a47fbc83f1a4d3ac601f8e71921e514a693ca93072b604c53f4241872a4464055839512ca3b0412085f100fa349c5b28db90e2e39c401f896521221044291895511ee187a738c0ab12ca205c60b82f711d136e62f889530d2e23dcb3286269a4f02ac4b28d271d821b143689525324a305c2e396dd123f3b04a258958872b090448f92c7072a02ac120891f1ce236e439087170e3e349c03e8fff102200fcb3a81d107ae56d42f8800d1d623fdcb114eb187ae3ac4b8f89549fff205c2e988e91d1f0bb401f4e718156247c69382412d26254c4ac890f2d9220d441b85531ce21a7c3629525052223a460b8811274d247e120807d015625744b188dd072a0f5c48f88171ffe1c7c390894f2cea36e4ada9903007e17c40068e8f005e03f403a924d0c4204f447d866f01820192747c8df1d1e097caa74fff91ba09042f8807d015641349ce8b650d2e640c7ff506f8d3e5b52826c69f072a02ac4ae98ea923f02ac4ae839507ae258c120807d1022247c38f87212cea07446dc95b5007e63642f8800d1d1e00bc7fbc0fd00ea188409e866503393a3e12f95869b731c8438f982e923f0904c6c85f10156247c9ce8b652099318ea738108923f20441ca80ab12ba1a7c48f95c112b5247e1209525015625741ca83d7102240940e8958704be1a7c767803f08424e9a1cac2410be202aca6095252b0659f4ada8b650e425fc2120c0ab123e2044120896505ee23a41ca8c17906a3b3c837439592ca1c5c60b8d7d12b109061ca891f102202ac6dc824118c63894be4895312aa1c84b3a8e37127220dc14a94f69c6f2e2436982f32d39389647b929b17123462631c0ab0e2e1b247fb4241815636e41ca891f1022318c120871f0e4200fc17688e930aa174c12f90f684832044334895312b2243c41a88372d92152c2a98e710d3e38dc09c824098c7247c40880ab1b720e5438b8c63247a254c4ac88ff121e20d441b96c90aa6389421194711ce253b434f9025249e00326dcc395123e204405587d50ce225744b18fc7215e36e474786f125c25b54bfd965d2eee246c42f8e579cae2a12970cb1f1a862bda927c06500ce48b45778af732622aca747c95b11fa23fc76788350a96154c747904d8d2e3ffebff982c9d1f154c2a5869f0d161bbc09c81351d1e01fc032816b32753a3eb6a8b1f2f6a2bda6dcc91f102202ac4b1839512ba0f5c46e807d129a253c6dc9903273a3ffcb3a90252ffe056cb118697027a17740338e8f15093ffe055894f072a25744b1894d1b725b249704db99216493c6dc9632872b02ac826895d1ffe25641ca979a9fff257420d8fff11fa4a6c4a89906a09b02ac485904d28ae5a3c4ac545788361074b68504da09a20dc1358b951eca63e44ad800d11fa22da826c41d129a253cb3a98f9001a17e4431491f8156205c48f89652232515c8268ca511ee20d43418952a8af259476094572dc25f2497356e192ca588cada8ec12cea23f447f890f106e53dc13794e712b24244177800d0de21c5c2d492f700ca2cc403f986328ea3dc4a9a98bb1a7a0cb4ba18af0aa6b1cdc544545792ca3b048b985c730754b9ea258954a23302ac20493fb298223fc41a96230a960f24a99491f81564464973891f17125e6c68c88f9106e209cb3a94f6923f1f5488c92e71eea205c276807d015622ec3389535325600bca2b96e12f92254c4aa87210e2e0f7c01f841f2d0a5b54bfd98bb151a5ddc618891f2e855b86055881725ce54d488c807d325600bca2b95b512c65b8400696750e4220dc4ad824f07be1084b4294752daa5fecbbb8384adc3242c7ba85f912060c0c18a96852dc25b52a2bc8fd2eb21c5c4b185d128ad5d667ba890f28ea5a14ae096e1acba62ec546876f19b63bf4535553592164b9c88c80ab0d3e57046dc95352c6625526dcc837106a06e46dc553581564b9c34f91192b8258cca9a895aac6753dc41b55c1921e4e9eb6a9684a5cf446440b807d01564b9c4ae992f17123cca973d11901564b9cb1180ff2b8202acb1993a72d1f1c8438f97c4ac6759d420e98a6ac1b09ac01f55c191fa3b3c90696e10d2d4b9e05594db1dca4b9cae095d9af925b1c4aa55c1a1ee02ac973802f01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2accba18c3115395d6e6d68a75154e23c45ce575999b657663bb8a8ca0df219c9bd42d581560a3c05b880b101a378448495512f121b14368952511124dec16a8b1f164a29e457384d10eee5b348e28aaa85ab02ac05b8de1101a1a7c48e83ad123222249bd827915125b542178c9905ea5dcc2d495350e7e1bfc0b6811d08e20dbc051817f13862de44278a8e851f0f7c05b880b101a378405587d511a2258c4b2906f1f8e42bcaec9759163e2b545608b2515ee29e458696850eee0d74b088421083e00fc2c292e109a2489437f914316a22de416a8251272249cc1d7828eaeb341bcb97c0ab12c65704b82ca852d831ad454455d9817a4dea837d06f1525570605589652da941be05580b71bc22424aa8896520dd5546661924d02c25992a98ccc32cca49329bdd6c925cf20dc97d87aaa23348344688e9901fe446296ec5511b0a63a45b252058aa25cba712c8691c493fee43496c89dfb25744348e2512a5361674c8ece83c70ecc9d28385107e3fa205bca8b015602dc6c2871703c61024adb41e3815602dc6c28ffb03c611244b28717193264d26d6caf3157a34945534d85815602dc4b292dd08123614bfc8caa9b0b02dc05592dd08123fec3ea8b3103c611243388dad25ce56dc3789205163e2bdc5868a790bbe34eca98961117ea493c5558357011e3bf41838d84a40b49147958ccf0606481454252e7881225944088a852eb204343408e8d1a8536b63ea8965089222ec58d8af3164a2c24bc692951b5a620c2ef8605094220445fa8a75211a2564378873926f61cda96ec0ab016e4b7465588f712ca5f249df872125cd4efe4b28952a5bb3fec3ea8b3103c6112433892dd15261f549c18ccf19fe0a2472b52dd95e62c94584978d252a2af4c4185df1232126c4f3920710be4a4e185980c9ff73fec5454efb86ae07841828efaa49f243c9494ffb815602dc4b285f11ff61c5c3628f390d2a430c927926188122562927c0ab12ca49827fdc0b701564b747fd8965258e078c2248d4d152602ac2048965199e33fc34f83ad249e256296ec0ab016e25949638a93015602dc4b281e3089235347fd8ccf19fe4b7434f83ad249f1c7c390803f0156259420882ef12aa493c234846d11ee3d54065924ca5bb333c34f92619d8236e28ebc6910b053fee0f18a8e9d5b190457b4e418ad20a24092923520fe17fc9df411b860e0c2408d4e378832193648789548237023c8e040b7815602dc32681e30faa55447568e3710222a2c224871716621bc454791d70e421c7c08d869f2aa623dcbc5411b951a3dd45428cf90bbe34ec91693bd17ea41ec24d8a890e72046c0a192dd14c138de3ea80ab016e5544756871716621c7c378864d03c6205c7208e372aa623dcaec4ead815602dc32681e31d5a4984ae08ffb2cdf1a7cb4755c18c9a02dc930955103c64aca930d33d01553ab6aa880ab016e19340f184490faa19c4756872d151e4984ae0929d2fcd49863649260ab832a0cbac95c115ee6174bad86550942177c4269691144957066858f2b19fe4e0c25081252b5b0a2483f4ead815602dc3268ead267b49845c48881079a2e6468e5261a67a554c62688f711f224e4930895a9b5b2c4c58d8b0915e62b8cc6684d1094236b439795ac9d5b1f54aa881e308922a3cae080b70c9a078c22480ab151648f47565551815602dc963864d03c611243ea9551151e2a4c54587210e3e19c401f841b1b9e23fc9225551816e4b1c0f18a8f152617c432681e308922a2c756c7d5199e3cac2b48eacaa63213451c5245999e3cac67f8849270615a41d6812505120e8c66e824f142220ac922882ea9031a14b6040b7815625744b181e3016e4ace54791d7952660bc5454e41ad1e1a04b8292e13032128454240b7815639044a5894f0e421c7c378895d11a2237c46e89630c9a078c3ea85fd016e13b45458a8f2cde2a4cb458cff0ad204947808cff27060a24959968a816f17c422480ab0faa205c59e9481151e2a3405b8adf15462da4268910f1bf2229c5d887bc816f1f54549807d06e6475c05b869f0a66160c34d95512a6158865aa87bcaaa3205c67f83ad319600faa40c5f10622608c8d683a5075600fca9283dd058a1a6c01595510012155a756cccf0d3e33fc3ea93830512049442483731d5a1a54299882f034a0ad4a404e41815619344ae896303c61f5454796212cde390405581e30c9a25743ea9621151e258c549982f950a54545445621951e0dcc2f88a8b2cde2a4c34f86950a661124b458a8d19fe21249c18ead0ad20494417828911525882ae0d5c116195f9e5888adf15de2a8c26885df2f6a5f163de832511e95e36c388b24816f475c5468a8315262a045448d0b19fe212435d84d1077220bc66e80b70f794a76487929caeb3333cc88571f95aa2c34555921914b95a3e547966f9516475e6678a928c9b02acb47966f0c9a1c5c36491d68c9b02acb47966f258e078c224864d10225d6438f87212e3e29fc5468a61150200fc51f92d7083e29f2bacc0ab2d1e59bc96381e308925c7c055968f12a55b865da890f2db91936055968f2cde4b1c59881e30892205cb7086f10e3e38dc54197050c9a5c7e48799348c9b19344aa57059622350c577464d9506193441f8cd3150919363268d189c6f2e244408e36adc302acb4788172cde475c5c4888112a6) (ReplayFast.packedGroup 6 0x1b1cb434d638d8a301cbee988d02ae3dca6a6ca93016e35343ea80ab166250c4b41890f0ce2395a6a6c0ab016e5a0c47b890f2d3a02f44ac8d7d2146358c22496f71a9a1a7caa84d63a146358c0b08cc30d3e58926b1c03f1c56358cb64569d807638ac34f86cd2dee5a1e2a88ef8ad0702f44a980aaa9f7135c5d840bd817a2a4a5d9c30529f502f60558bb312ce02dc05e9677963a2c4456795f5157508ce9728712817b02ac5d989670e5a08cc05b8815041e19c405e890f1317262c851cb1515722b3408c8aa293171dbc4c59624817b02ac5d98967046602f405b8815041e428ab23c15b02ca037a851c95b0e5a428c58a8ab9159a0464551911babca446a851c6710ede5894b3b803f083e262eb2394b710a6428ca9393a50ad2262c5635647ac8e5892b3bd6250d3e1dbc338816108421a5c2ee88f52c8e52dc1828853274a2a62b23c76f157e51a4851891b1c82549ab12c919123a51a442983b315a5579ea3a8beeab831dbc88c4bb3816e25e411980bd01562ecc58f8b171afa1dbc4ad95b9921e44625d9c0b7046602f405587d50ce22ecc4878b311cae50c658e976b1621395e72b876f162a59747834e57a86252dc72b8aa31a4a2bba72bc6011cae3562a5bd6b3169a2aa2a18cab9157e2adc91b8ab29737152c5cd4bb3974602aa119c0b7102602ac119888700fa2ecc6038f732e4e2f760b09830976702dc11984490be2204ca188b29163e2c5c592889331422c345928b1716525afc2fe84ed0faa19c434f8bb31052231c80a8587233a2f749215431816e25e4119888700fa5afc2f88813015650c4209895b11ee246434f8f299e52330aa18c0b704665afc05e80ab1ac238ac47b8ba39746256a119c0b7102602ac1198661180e1b14a18816102ae256c3b288f70a365c9aa18c6c51c56503647b92f59922256a119ca93015602dc40a8813017a25e45d1823289830bc4233423392b623fc2609849273a330cc128157020603e42a5800d005e5ffc131984105e20a8c11984669c23384446744c192b623dc2608e2ba86254c2260c69f2a4a309c2a984eb1c5633342604e2b8d9a175ca9282f10d3e24741d6983b052e00fc19c82cb25ea08d4a064ba39afa25e205ec0ab016e204c05e85c512ce38acb5f84490faa2e8cb4394b72a6b171401d85a72c8e597c28981290ec92e8e5948b1f162e2c9444991831aae14cc5d154b78a663c6c48d8acf07662aeaa4cc63b296e5da278dc91b1bb220a44498abf274a2b4a05ec0bd016e38acb5f844901561f5478d9499296636b488c891912365914bfd965d317644ac2b483b5024a34a45bb95b9298552ce487895aa9332cc422496bf0ce25a6488c891912365fec1da8e56a2332b0457b8d25155543ce48c81bd2ccd02f605b8e2b110e01f4409881501561f5405e895b00763dcc22488f72a621a7c8798b1d1622356458f50f392f210bc2fe96bf09da083c34f9525176609e448c8b29162e2b045928893105623248c1825305ba28148ce40bd80763dcc4bc844908a6112c54690f3017a5542879d6bf110e1a7ca92891916522c5c5928d29112606f4a59882a9ee717c43628c070cc259943104e2b8aa202dc01d8ecf1df2369e01585812cbd305e1a78348851f10444ac420b921e107c4ad40b7816e203440580ab0faa0a3c60b8da70de21c7c39087171ee643cc715820b111203fc71b803f08362e5c1d69624a1e7446401f4f7381561c5c60b880b101a37842f889091ee6082c43e88892a4a3c44926907780ee19ba715c0ab1c56305e43c8c169b4f02ac05b828f1b4e38ac91e820b107e222407f96770d2d38ae468820a9b4f219c90698f9106e3b3c136803f1a87107400688b78bf222da60bc95d1b4d170e43e888901fe2d5a147c0b7101602ac147871f0e2e170c482887912ba34647158d1c8b8702ac1478717016e202c59e87210e3e1bc44068de10faa43cca4c98df182e350c59e98cd2a6a493c34085c32255305e4338c17106e600483b9173212209baa4cca9312121c5c59e87210e3e1bc4a4c85f1289654d434f924d0c3e19bc06880cd00ee11bc23582f507b554d648c9535007e20fc2d49090a9331c5c7b989090e3e4c6c99f94989ee7219c7b98836a1e702ac1478717016e202c3788965152643cc6a150af95e20434c7e45c38eee170a6a1d0af167a5b548958d43150943ce05b80ab101a259498d80ab051e1c5c05b880b0faa24246f0880d11a225944a7894b21e652662f896d50d3e493430f866f017603441a181d7151e2a34b418a82a1e71c5c59e87210e3e1bc441b88353002093cb7c85531ee642bca4c92e12daa29043d588fb2bce51d487998ba9ee7242477a428f816e202c055828f120a21e4c39895d1952346468e96e11c572e24369829b2d390a3e055828f12b202ac4b280b7101a0a3c4ad8e2b121e5cbcb424e2b816e02ac147895b12ca243c40696850156243c4b28e2b14fe5fcc53e4e2b8156243c05b8965101a57047b8869f1986038cb688e2b14fe0b56c448a60851f02ac05b828f05aa3dcabf3c7771df55b465678abb154a0eccb68575b82a24ed27b9cde12fce0f7c4068f73193251d47b8975aafcf2e648374f73817a20347ba8de107be41bc7b994752eb72a34b74d75b2dd25d0a7b9c90f0842107c7b94bcf81fa2f3abc4c543005d5dce2b9869cae87)) (q (ReplayFast.packedGroup 6 0x10f421f82a902822782693d475167229fc5988c63a54e3bda5e2c0bd01562f145ccc96117323e4a5e2c0bd01562f1447b88f912a6256c491892121e21a5c9ce8b65104e152c6ff980118c52f1605580bd1a4e02dc40987d523e223f44ad868716620f7c98f947516724a4c868883f16ce2f1454050d1927620dc1d690d0a66b15a4c87531f8d0e0f7c2fc85f7083e108499a883f16ce21dc94f8a7f15022f141a7931f15162a3400c876f27712f1608885dd289623c41858a8915162a143c6878b1f0649cc5e2544b8bba23d4a18ca8b0ede2a329dcca8b001a1e340f996eea66b24ec41b8ecf2ae60a54137468797121a1c61351f1817a349c8f89475324e2a2a970ca8b151a070c5f052a7a5265b5c97083e11c524a9c56752e1954a4a9c551529395722aec9538ab2a3e302ac05e80b71026349c487895312b6107c2108b3123e22d9499f51f187be1a7c5c486d5124e5d7cbc2819b14fe3bdc540834f06be2a140068a47245a006404a93b89def2a0413c8a8b151a2a24542876f0bbe34bc9128cdb1f06126c9494d278be2241c36786971c564e7434a874f81f2152c11ccb672ffd02f605b80ab0faa08e43968d271dee206427680bd16522c7c5608a79164a5abc449877721062b541ae82db234e23246ab96110ace211c2c485b9143628744cf8b7907ca48aa05ec0bd047202dc77b88192252349c05587d523e21d3c841974a8e9f5ddc3a751f197962aec55f8a65157a420c44988431a662aba841c9671931406e41f98129def02f44078d27016e59326d6c6c52aa1349e6d68d269d87270c0c04db592ce4cd2693c0ab047202f405b8d2710323bdc6f08db51d86420c47e890f20365a14438887312ce645a841c95312b6446c4b396849b6b378401c92e70f32473c43986cb01f245949ce869911fa24042fc88332bca36d40064ec3815608e405e80b71a4e206477b8de11d8623f480d883f239e21cc36586970252626c4b38394a0371eac41a88370a96154c149982d29b61a5a761c0ab047202f46f0895312b6259c7614ef78aa2358ca6d95349a4f349c6d6d40d0155349e05e880f016e08e46d68de1015619c44c594db1a4e406c5948b1f15ce2bdc75684d10bbe4a9476d81511dee420a8b2d4db29da1a5277bd4db273a23f434a86970a9653b401780fd1ded420e560872d127a1f54b12895b22362b541ef937b155620fc1aa8c3103d24e849da501ba10623f40558239017a37844c594db1a4e589480d512b83221d92841c0ab047202f46f0898b101e536c9ce80b71b5a349c34a86970a9653b42ea802f23e203f44b38ef720373b0c4ad4ef791fe00fc00681c92ae66072761d37b107e0e52693cde1007a508c973923d107e259c6934dad9bc244a45ce88189a3f016c68f869d0ae61a5a5d1c69f2f452e762f88909131654945ab924d0d2a152c597498b839a406a11cc0bd016e02ac6a6823913162e7440796ae973b02dc11c9651131702f46f080b7131620645ce890917452e7611c80ab016e3534555898b14f20d5c58f81e115820c145868af7173a19041fa83f30bbe0cb404688f519871de43bd897f2382420c3194ba39ee650c4a98498b847202ac05b8d4d155602f46f087d5041e203c76185d909d22e8c484898a97472b9c58f84d116522c342db865915ee4a940478087011a5ae428192e1092a004c37d8b55131a1ef43bd897a93173dcc6618cb32a6108e605580b71a9a02f43ea898b0472203c5d18bcb2e6e44ac73789e72f32246477b83b50ad64594bd783752896332c58d8a751b5a47344cb544ba8962c72895d7372c8a44acbc686b52f053bde5e5891922ca5ebc18296e92d4a332c58d4bcb97962aec55f889315792e8e05e898b015602dc6a696771dee23dc5d189529def02f44c58239101e3784b828ef6ad0703e401f4ef7923220fc77b5677807600f42a8883d106a093c41f91cf2cee0f7c4ad88fd2f4e2d92b3bc9190d3e5fecc5d8699060a56e6071838c8473262c05b82392f2e5914340912b18d65e3211cc0bd016e02ac761823911ee1e544a9895b2d925396bd48978847302f46f080ab016e3b0c4c595b91afa02ac05e8de1016e3b0c4c595b92c4a23f411c803925ce20fc6b094e5239d08e66f080b7103202ac76184e91896589447e803f04721a5434b854b305a473c4198129025a0ce211cc81905d637845cd86ef026a04bc09d833908ce1a744198238ac4b35f44ad55b99a9a25e44ac937b107e2ce4c2c8cd530b53b0e01e85511ac620f441a826f10e2002c273c5db09ce3b0a4c5c0bd121202dc6f0898b2b7254c47b998b8ab7324242f88de1286262e4834846319853cc63bb8f30a8972c8c55497e714ed50c62f88f7320d2330c291851319653dce48486d12a4a473c80d8293106d262e7b980bd121202dc6f088190bb213a4a18869f13165492a18c909198654c4b268cb381f2473c65999032ffd3dce05e8de1121200eca9895250d3e02dcbcb8d638aa2309a6a6c90f2d32256a4c5c1cd123220fc3d540bd816e02ac40980bd1a9a358c4c58b1f162e1dbcadc89529caf0c14953498b815602dc40980bd1a9a358c3968815041e25644a9890f1cae262c7b99676931719c44c58f739d82512a72bc0ab017a254c487923d016e204c6a68d631cae1124b5f8dad0892246434f86950a6651944144e5796ca) (q (ReplayFast.packedGroup 6 0x63a647e869a99131ad46449436b1bf02344bd8fa6b1bb2e2434b58db849a0924160820c9ed71a0c5c489271ed562e652a8d35154562de5d88b76b16725bc177886711c962868c18cf90a755e1ebc38caab13f0d9cae74ffb9ff64b5ac4ec86f303a626e97d88369baf23ac6eb88e4b133219cb64588d8012002c18d58898af6175ac42c7b50c6d61ce17881cd289161c6333818b0ecd5f0625b802e919716642c588ca9d8b199c2e88ec4a6f7219c4b1895312b2238c41a88f726f61744b9d4c518b9a3142661c8ef19854d36300934c864f1f94193579b80325f02b67c93d2d9d37fe0818dfea42f485c0e9474592da1d12231c90708c546a646891a89b3f1ff46cf55e182d257825bec31716f95626434979a9a471784ac44cb59222348a517c90512da28bc65a8c0081cf41040735599acca56629a7c647269d0b5688582d49df71f9c77d583f927a636aa54c10729515f06332983ea237243c88d514391e25f026ffcecf1bfd18fe31f9142a42f370c90b44638d9e118a601c7d7180546a67fc91a8b0c31014c304d37862e34dac10c039304152e648394b8ae2b1b14b8a58638fee343aaf0c0392bc152c64b794b0aa370784a8d4b7d84da2df2a01c7d927d54c8e31e932298fb241463e41e58ef607923a8c75128054b7638f92dcadc32574b704b5b971a2d6a3eec7dd3235617630d9898b09f17d4c27575782d25d5ac2dc313316d57ee00595faac231ddcb0852218d424882a55c96f295554a64029528982724246094f5392123d4ac2ac66332193ffe4b38ffe98e31b446384cc9805233226dac71d1b6959f6b3e8ba6aedf2444c4e5631883658c2bafc8812edd5796baf939c972705a45c9559f921e5792937c90d24dd54fe2fa953e945f2414517551f921e567a9f9c90f27e54b2e2c0951e8c8b191496554458bea5112a7fc5f129fd545e47b9516b0930dccc6e527d92d649f2c21c965051d47c638b91f08b571b3c2d557258aba5c92654c905195160ee2d284e4a9df00f4a7752438aba490a999c90d266544ce4b69132a09f2414827582b872e60aa9a4c15726914c1624393049ff30a8c7fc544986d2512288ad115094d60be141828b19ea1ccc467502387ca408ac0ec86f2f4560664878b7b03e6107c17e57f38dfe5f9e0ba873883cb227c0f287baafbb227c94887baafab22745a857cd890618cc37d853eaf4f0fbc4588946af4724143d25799915207a460a578592ba5b84487933f25555c164829704af07219c767576b90de5ccc3d15749889223d295dc4c725755cdec428aa4ae5f2b1c528835315395c862ba888aae0b2f1443c8c7cadf315d43d14d078bd6341a512c56914495bbe07e8064a37314bc29891b92dd332944ad4d03920606cc3d24353860a0d4c68156d1898e16a429356bd9c8e035a3f4c7e914e1534654294d115155abe5458841151d5a965458a611c0e2a02b4ecaf3206e2c22b4ccb2911362cb2b3fcb1511362c62b3bc5811121597e5898ebb1609595e0d7800cac4b5f345595535ae262a529f8cae3114a2ba2970d67f16313dfe57988a515f1398601d802b0d8e150cb2f4de185320a7c2364dad860a3dfa631c5f10d9e241c2134bc591061b4c8c049d192a6256447b8dac904f4e74c19869684e727440e140bd815609cc47e895b07be48f405b80bd178a47c46318905195237843ea92e1104e398441f8a9114c22a3454788931a662a02730c9052a69209e2fc85f7120a2e2449387ab0396003216ac2db1cc109ce05e80ab016e2f148f88c6305aa4b849f889050d2a1a5c2138ca91bc2209c47f894d19b200ac014812d01f203f4180893b0f3258942ab803d28d609ccb21562580165f54a164cd9920a303c49d87ab053e0f52413c6970d2a2414654895b104e329448180611b620c6c0158cd8a7e302f416a80ab23e2318c4828695121e4fc4105942d1e9554d649d83ad152229847ea8a80a5c302ac05e80b7178a47c4b2b8c62a3d72c240be8a5897972aec55f8ab123d62af216ac0ab016e02f45e291f118c6595c970890519521f545e582d515a62b3c5338a992de62b42970c6d5120a243c9f8820b007e4ee47a54e138d9e54c2631c0b7102a2f1405e80ab0faa318c47c85f125c21124c9a8e132a6a1a62970c20f0d3e2e2413c966128ca112453f8a8f15222a2c5468a8527ba126c694884103464b84b9889c898c702aca068c62ab732b441aa8aa6a9d32adc5578a972432292a631c0b7178a112440980bd0156318ca74869708c664d4709c90f27e2384c98081091a4f37f449d4c63978a02f405586cf18c6249c4a9890f28ea349a7fecaf11b022a72693c4491ff9329601d972098c702f40558c6312c23292631c0bd0d9e2f1422480ab18c6082cc9a4c63817a1b3c0558d27007e4fc459c8b310d3e1b3c6318b88aa6b14cc5458a8f28ca460c548544b89b2355a9f8c90f263f10844ad4d27817a1b545c486cf0d3e4ee498f8d2698c729fca3a8c62a77300ec004854d02121a7298fd6bd015540e6545946527e22a42730c44120722a225e2c0bd016e2f1440a886f1bc23982953d0ab0d2e0a7c096802e85ab0b545464bc5817a02ac5e28de1120a21bc4c58ca90f562e24ada81c921560f540969748978b02f40558bc523e31b244af9229247a23dc21350d1a0ba421a231c4630b553bde12795b893c3) (ReplayFast.packedGroup 6 0x41c34e859b0b421f3410282f311ce0a8ccbd59b3921a66cacf8d78b33e266dc2f886c5180e1a54082803f341b2434aab4b838be22424a1a87a332c2240c96598e7170567c6bc599b7121a17c4cf886cf0d2e1a540829557007d67c6bc599f0b40b36ac33795d09b5706246d559f1921a36fabc5c90d0be21bc438f87210e2e5d8cd0099f12f1600fc4b2895d129e66c4d06924d0c3e68143378311040602e2d06c8fb3332666c1d583a301fe64fc7719a0b8ba6239ad02c5f1167a240c3e5999b26720c0c0eb9a09107e239c2d48b3915166814568884915a968265408b3915166814d038a93295a2a0c53e8a8f14c213e41948cff0862087ad03c7f10fe629a2d02ca9315121cf453e8a8f065210cc67f59b1aa4a1b34342825d05d2174ccd883a6b403243448499610f52073c5ca99fb83f257cacf8d9f133f66804483896118b96806cfd84090e2e3cf4486871f2ec6221cd0088fb33da2e54cdf99990b06680eab283a2b4031c5c2f887210e3e2434926861f0cde03440668073007e0034cdf890333361a6cc158466b3f71024a9286cd0d0a548c12e8b94b3e367c4cfd85aab3ff17c436789070c4d67ee38b866f33e2241c367890d0e3e1c84bb187170be2189c0398f3d121a00fc00699bf0f9665340fc883f19422a44cfd8a80b3fb2b7c5828fb914e167ee5448a6133f30b6ccfbcd0f150567d65848d5315c567ce56f8d53160967c6486871f0e421c5c4bc978ab3df137c29359ed8e3e6702cf5c057063567a60fc87cca9030c64a4059e792b60584a3999bf0d3918463088064b3af675c9b557e1883e5f82cf2c41f1d515c0e13b9702b3c36784a3659e394de354c53459e1a85a664400659dfa52e0d32ceec3112901676e6838cdcb3b31c7c90259d7833604c409a8622b3a317c4ce859d584be0b9416559d380e61892ce8d7cf0c45673e861883cb39b295455183531571672e52b8abb06a62a92ce4d30f074d621e2f898872499671e38f8d74b38b104475459c3a5ee01e2ce0c4e50f9166fe24587c8b37b17dc2a9946cb1af635c56353b98d3a1a5409793b8b377002c01f84e51ea15d8e18b96c72ec566e600684df0f9166de20d9826b36b03fc723819b01b166ce27187c8b3633fe447359af858a317acd6c039001a0c64c9559ab997200facd4c57d0989669e1488270b34b1a442a39522b3472b541f68aaab3434afc319599f8b4a1f22cbfd97f15e56676b598632b25764ac1d5599b85821f2acccc2c50f956606cc08af4b32f09944368836b32b2b9444a8ae2a04f409c58c5993801a154c77c4d65820e35945d34ee380563b8acc7d98f0d3166462d08cb4b31f0c5c3698b892aba663613083a8aee7138c2484d65aee63592cc5cc3d0f956626a4a94a8b30f22548c1597f96122c8ccbf8b1296b3138c5ac598595ba2b9475d8ae2b30700f401d85f7285a1a52cc0c89515e5410e8218b0eaec71f2c0ff81b52ec564be369955d17121b545b38265325d65fe6c78ae2b28b2bbc58c966321e95c6e26f84ad1895555e2d087c8a7db4fb4aab87a2abf757ecca28b8d174e1a5c34a80ff2e362dfab7cc4b72ab9541eb8495069b8f1a646e385712df14fc69f88ae0b1830c5c53d83a307560a6cc60597db27e0e8acbdc297218965e63bb882ab2ef151c2c15355807200f45c681c926a9635ec6b8a98b2eb64c4c9f4c5f8632317a5fecbfd1fb54fb63d48fdb14824fb264fc5c90e2a23ac17a845129b61da23f4cc9f0fd22b7acb9c24f059565c656f8b111546471c538596f9cca22223f4c7e9162165b647f9458b2d70be4148829b074565a69b1802eae0f64ecb838696b2cf23f49a58696b2cb219c906593b974e099c12e993a93bf0b9c4ef596384ca473c41d4bc5978a24da5bfd96116fe1e8acb0c7a905421e8ac82d905020a22dcc53800cb20b00e401d99048fc75afc3f18b14a9372a3454a8a9329362a2acafc02b005222427bfcf7f15e165762c0888cb2b70bb40fb824aa15f42bc58f5959956e2b2c5508a3f14dd5256a4a83a8b2af1b54626595585da092ac6dc1d331b5654e50f85ba98370cac7e08c1ab2a32c145858add19c62c22a39c69d28e61a5aa2ec311082a5172ca7c35114c1653649d85832ab9652eb578a90b2932a8c5538841155164dec9b987f326e35b4c5459478a8e5572ca2c6d51712303cca1c1cd0f49650614f81d4b27f0a8c1ee47618ec233aac97d92f2f8564f62a896faaf4b1a7407f86ee9ab7356c19447e396222b345388b130fc65e92c9dd8e7001964e61848982b26f0cdc4a34bbf912259dc5df593590f6385ac98c02b00522232c97c68b074d350e82692a31a8600fa63bc69f087a11041d6873518ee24eac96d31509b54d469a888b4b25746b41385283907e1a7c39a893b075a4a0ac93c3e905a61102c92c5b7262e2332c8fc83f10862c248268ecf321964761f491c0b2371c8420e8956b233413c5e2cbc52ab9645e0bc873888731cf44a38439119964462688d8eb21f0b4c4644ceb926633ac49a590d807e10746a1590bad8e350c934c03f209b413418c810724d1350e08298a700721c846a199058aa60b42826c26b209a154c41e58ff873e20e2c7ec7d70ede2da43dc901509ae1292890c99f22423372c7dcb1b007e63e620d945ab1eb25141ef8f649e6f2be45878b2d1e6e3352c07c08f301d)))) (q (q (ReplayFast.packedGroup 6 0x24344a9827712ca0902a40c90d12b65ba4cc5444b921a520213bc90d12b6254cbc589790826112c229803f2aae221c2f8946d000e09dc15281bd2f2e599acf0c8df06722434ce2c95b2e0717c434a95572e052d265a4800cb09b0bc4233822505495c0e2f8869702c2662aa40c03b33cd237e46f87ff290259c634f86cf2f2e2a4aa40c8df1c562434484833905a259c27e2cad506a62aaa715c79700f938462f88697121254c407c8cd891bf0ce4168890d0be23844650895b100e254c4b288df11a201f4715869f2a4a09e47e290f3007e108ccf0925b800e0f5cb8150f3921a00ec0b0842128e61a74005848b24b53f16486895312c625944ad83df100e082c7e28753164a2c5c5608a7915aa2aac3b8835d060a5f6c1954e2b99225542708c3391c561b3c362978b0faa0b4434f94812a4a09e440d820f121a254c4ad89790826112c229842f007e161487985332d7e613448c8b29161a2b9c59286ff0b6e226470850f38be21b3c44396bf2a4a1a7ca36800704ee43cc152578b921a609cb87c953082225e2715c81b06720b442f886972e1e38acbc589670be21a5c34a890d12b6058421181fb24ae00fa715c03d0072609c4c38e2ab28f257c631570f8be20ce434a90c30d2e206c168890d1c525c3cbc5897912b63534209844f08aa586cb328621007e19bc2d080d7046a1f4ac26d8f310521dc458a8adf1a222c12bc5c90d338e64244ab570f8be20ce434a90c305a224344839671aaa2256a714c90d0072609c71589530822241c4bc4339867238a43ff95869c530ce465087170e421c7c37882d1007e38a434f952504f23f12714c3390e421c7c714803f2bda1c5caef890d05a259becf6801f0be20024cdf87c90f965f3c34d848504061884084961b06d619bc09480d69c530ce465087170e3e1c8437882d11c521a7ca928279007e3f1659e82a72bda16c671a8753161a2b5439c87372fe605ec2d88fc4abdb2594ce24e298e3e1c8401f871f0e4257b4272833919420b44403890d21721f4ca3a8f7103ae30f4162895512ca38a2af6c33919421c8416880092bda59b603e960523920422af6c71706720024403890d0e3e1c84cdd82d10be257b4ce299e512aa3c7416487d309165f3c34d8621021219bc0949856abdb201c6508721121a17c44b288df129e3dd496390b90fa651d40eb82c51c534cb43a983952bda245c1948a8f19fe38a2963c00909161f1c34d82cb021200a413a4ca192ba4b1a19cc7170de20ce4ac38ca10d3e1b3ca4055df921a4cdaac3c90d0e3e1c84cdd9a01096667b2aa9caa11baa2b2a650c3390e2e2cf4168890d0be267b43e48b95337e131c24297cf0f9667fc0fc8a9119425afc5448a8315162a3c5308d0f0b6e34a410c850286731bc438b83390d3e1b3ca71d79717255206b5f891917272ca45868d5315cd0ce638f8721007e243438f872133760b442f883391212240c5c984e5290211125c9c9090be212cc5c9924d2172122cbe7433985a2538c38b890d0e3e1c84cdd85f11036221cba2807d09ca122c00497cf0d36189c0849301005204a413a8c9112aa0ce44bc54e3921a1c7c39099bb05a217c448392cd11ba42e45c9800d2903015c03098869727002418d48dd8be260ec242848b2f9e67fa168c2d1209a2e54902965b304d0b46486967105a21ffc46e99b712b636944a9841d2cde2e4a752d8ed15152d665ac803e972717c434a8697174e03fc1c9839f285a00fc2d085430fa600bcb2b958691bb59c4168890d0be21c7c39099bb11ba54943418b93007e34ae20d948100192e4e5c98b951d52097417488d1059601f43e3849091bb2434390871f33760b4446e803f178e373c00689650632041c9b794951dc6155a46ec2d1178e59c43ff890d0be22e4c5ca8ea911be234446e807d1a5623ec752869109160eac16287d29d4b01f4248869b0b061f1c07f8ea5005d34ae2f8890307421a4424587d3058a0e9c1d68a8f152633fc54543a189221a6c3e383a105952f1e483955285a324342f88bc705a22424a1a8d2b0d9e1b146df4d2b921a17c44818319336e1a5ca3595de85a32f1cb3885f105a201f48618d2b110d0b46b38881b178e66dc2f882d10d8a301c34a8ba7020a50b4486800d337607d492b42d1ace2206c5e3890d05a2538c3678dbea9c72f1c48685f1174e36fc48394e317210b465e399b7121a17c40048b5905a200fc2a3991b083a0414b36869716ae1b3c4bc956505e268125e3c71f0e4200fc486970f0be2242448183192ce2200c38b87210e3e66ec79e841b1d520034bc584b3249a187c33780d100ee0334c2689793196073c5e387aab1970f1c1738466978f20fcc6586910a8e2f1ca9158cb8faa17c4248869b0f8e0e84cf8584d981e24ecca3994cae1f1c7cb38881b309a5c3cba28b94b09b1c8438f803f2ce2206c486871f03f2632cc26537da6fa187ac65c7170be2106c754978b2ce2206c0fc8f3d0faa2434ba2848b0d3603fcc658907259a65341d0883f33e30b2ccbdc2cd151267dc54858cb910e25e42c1956505d6632c017578baa4a1b34367868504ba548c4bc5671921a17c4b38997b2f161c7cb8487c8b2f72424259976caf1766dcbe590c333660b42b38c90d0be25e2ccdb929d33e2256c20e803f336659c4d068694ace300fc2f8952532f60c5cb38597b801a) (ReplayFast.packedGroup 6 0x2c42411c277016e5a3c2f1c90932c1033e13b88df016e17c42d886970d2a033c2f189651932586c411985d21862794c288909193a188c22682f708a219bc00f80d6904725942f885b10d2e56dc0b08db88bc7033cac385f10b621a54861890913ca121c46f8ca104ee1a5c07185e312b63d2c65245e3921e51d45498a8d150629fc54787e50bc6604c4118d54ab0f237c6508277016e033cac391c6ac6758ccb4240cf84ee237c05b85f10b621a5c34a80ff2f76033ac43c8f716fd5eee2f890c32ea262bc48488892903072c3d240cf8be216c434a869701fe09dc46f80b7019e1fa64848b7e819f237c65085f10b621a54a408697020a03fc5d3837304ee02dc299929d019e0e7401f85430b3651ac01781a104f21fa417988eb129a3244bdd58778fb21f9456f57bb8be2240a3f4c4490fd265c4549968f266a2a345478cff10922f4441781252f75033e2f885b10d2a1a5c08280ff174e09dc05b895b11ee23fc926861f216a0344067803f0a86166ca35802f04c2504c1d199412c85607e35d89a0afbf303c017893b053e1e92a40c5b1290210442f88695007a279401c97df306254c2befc5f10b621a5401e89e529021044c21869704ee359407f993b2fbe2424926861f16fe42d440c80d1019a0bacc6598e708c20032befc5b12902318cc2197df11ee36fabefc5b12902610c2f88695007a279413b8c632ca21a5c6b284110072493430f90b501a20334c6598e7001a5c2c8074c6392c2318aa40c8df04ee02dc65085f10b621a5401e89e500721a5ca4097bda81a54c2a40c03d083603fcc9d895b11fe0e8cc9f83dd1dc60ba4d05479d82ea4c5a2d8c8df04ee02dc38b871f0e42340c46f8277016e1c5c38f879d0d9a174ca9282790da21a7c6508b3d0de22e5415382e92902239c44485b0a9031c5c38f841b33613c8648790d28f3b237c13b80b70e2e1c8438f879d1a073c8401f479d91be09dc05b879d19421c5c2f894811212561cb0284b309761c8438f803f0e2e1c7c2e98ff711c6239c4a582e9005e03f4681800cab0f24242f8924d0c3e5f3c337807716fd52063ce88df1942471eb198a92a2b721241ca4f2192ca0bbc6eb4e8f921e0d323cec8df04ee02dc38b87210e3e1e744a58dd71e425f5c7474f21929623fc47b88df0e2e1c7c7eb88e3111203fc78cd481310d3a3e46f871f0e2e09dc05b879d1296375c4a8890f11fe328459e87210de219c478c84931d1e456a78cc79d121e23dc46f8277016e328438b8b3d0e421c7c37885f10ce2493430f866f01a202ec03b80cf1e423c623cec8df0e421c7cc6485f10f3a4044b02936f2b0e242425994350019456e3f4844932e2471c922915b1eb1561e07f849311be09dc05b8ca10e2e1c8438f95870ba600bc5ca82e911ce5c0e41f8a8d2cdf549c5455587895e3b8c60cd00f00191e7646f8277016e1c5c2f8879d1212493430f866f00ee22243d1479d8f3a3062a72cee323ad1e7647d871711be09dc05b8ca10e3e13a439094e50ba6554401498770f395546017888f01fe239c471894f07560afc5ca54e58e421c7c2f88ee3007e475e38f8721201e23ec20d9495020e475aa40c0ff026e52545ca479d9bae239c4a7993f0f39475e47d97bd0749471e2248b1f15ce2c9458b8aab09a21f946fc8b69221e5f7c6234c198e2e17c446f8277016e328459e87210e3e1bc4338924d0c3e19bc05d807701a2033c78c8c191e4329f48eb85d3005e3c84a09953c9e4309e48eb85d3167a1124a0996c732e2456c790924519fe21249c19335060604948e39a08a8270bcc12682a111cd475e59e8449005a156c771900f31b65b1c3f499711e42456c9228cff10924e0c181812534120a248e3c1a333b623d28adcb1b15c6471c53a500f862e00fc13396c707453c8622498ed32e13c6658f8ae7164a2c5c01f87d909a237e420d90991bba229c0eb910f06862ec45554e29959e046458f4e11926624dc6fe915a9b6325848074d85a3ae0e925a4c907237e24da46fc2772c991f3e0eb833b88921e2c5888b1516ee2c4a168d453292909de2f8827705a21b1438b8c0716ca4e74c13816109ca30f497842d184ee243419d87cf05a21b447b988dd1b0a5c2446f42d184ee0b443e798272bca242448685f116ca554427288df9c561f223e7c2770be224245c8890d0e3e1c8477895871e3213942228e2b00ae493219dc27705a224342f8833b304e254caf287cf25ba139497887c9187a0b2440388d102c2108441b8b5704c608123e7d827121a23743e7970291bb24344a998272a4a1b3c6b1978b29c91f3ec1385f116ca1a5c7149908867709dc168890d0e3e1c845ca8ef1067657b499c966f0897112c2a984e525e230f41628ea911a220da225c83d1e420b1c754433b921a1c7c39099bb04ee3bc45ca82d10be20ce427288dd0012154ccc9869b00563cba19cc90d303e1f2213bc2d1121a17c419c88df04ee2424481833b0f9e1b14ca399c50d290cee486895312b6112c3e58965067652023e7ce11121a09dc2f889091206237c19c82d12f16671434a869d0da254940308db132c200ec25997091dce2d24a0987ceb38b555c4f287a332622dfa708c27711be0ce4168890d0be21b3c65486951c22555c4f2427791be0ce448682770d8a6712b33c7f715bd09decf086cf2a4a1a7c46f833905a2)) (q (ReplayFast.packedGroup 6 0x1a542a5827712c63bbc4a988f7018638a4433982c84ef32cc48480cf042a0134362939d180e09dc2f88b9d017a38d48b2810310e6561a71ac04d0be208543628695173a301cb328eb70cc632cc4849947019e2d942a585d5273a38d42ea982d107e473c7ff83949c6b2b0452e982d239e3ffc07e8ad5001a0d4c7908aaa9967085402685f1019e1b145b286950a9617546038cb302ae1d94331939d02c25f2cc18874e9967085402685f10d8a2e74067939d2f965ef2026c0cf009a09dc05b8cb31d6208542f88e3500763bbc36895250d9a3a642e99093106d3bbe9ce86950d2e152c07c8e992ffd3ac648488672f063f5c3d2883711ce4bec1768a409c6b033c02685f125ba0854026940d1966033c10a8e290da2549474c803f306a033a714c5f1273a5f2ca984e1385e6239a659c0cf042a030eccb80c2973b08540678b9381864134cec82e7321927460438359231e4ffa3a7c5f12249139e3ed8b04809b27442738b930e9e09dc10a804d019e3534546803f0826256c47b8a9315062cf4b34947509d2176453f8a91151216dc7d384d109fa124c5ce869f1ee63c1a5cecc4b0be21a5c7778cb3001a50c40d08d0711e9139e10a80cf04ee17c45b2855127721b342734b9393a21d3c4bc804d042a033c13b85f11a9a2564a3a83df0846058434b869f1c6a5b546818b9d1725340e58e8abb1c522a923a7c277042a02f406785f10d9e241c34b939d0d2a1d3c681423981f208e24e8c04d042a033c06182e713a21024c8299d9007d2746067821501860b9c0268979019e08544ac841d240a00fa173c6cf120e21dc1e6893a809b033c82682a7042a2744631804d05ce2b945738add15621bfc37d8d91933e3e9a173c215019e2744208895b11ee318c59e827730a259a482682e715220854067841112b623dc6c8869f2a4a60d44398f069b232cf4067904d00720854a9884931b222a22173c0392d72134424995312a4a3dcc173825f162e5ff4165404d9506274459e9851042a318cb3480cf0822256c47b904d007209dc02695310d3e5fbc54449d184ee614410a80cf209a02f401c803d11be340c4bc8d4d2ca22564a3a83df2d9220fc4e88395173b2cf4b348ad5161a5ae4b428aab0df6124c5ce94f9092e2c5a4e8c0cf042a00e48268277017a237c681897912b25b2441f803d167a59446a6985113a2124c6dc83950d3e2e4a681c5f10d9e384c9ce97cb09764a9cc0e48df91ee241cace42159d621c5c13b87210e3e085405b8d028a0725847ce4215b0a259a4390871f007e2a0c3788717167a3ac42179851019e16c46d882a7224e09dc208804d042a1a7c7b98f04809b124c78484d11bf23344026807f11de237c3de890f03ae51ea10ac0cf04ee1c7c2748c4b0de21c5c59e98511d6216c42178db1054e449c53f8f3d0e4217c42688df919a201fc47787bd042a20fcc009903001a3bbc47d9835305a5fb403242159512246c7ef89e715220ed42db8d0f0a06085472d5127961a2b9c594912709a237e486c85b7113a140c39e8143014e42fa87ed0d921f9614613b8a8caffb075c623508b872a2c7a758c0cf0e3e1c5c758827719421c84934908aa6fb20e4849c29111cd422e05b8a93072a20fc01f8835106e424c15f88e69ddf17c49be924c9d631c5c77789790e421c7c37880cf0b625944758908b0d3e2e4c82f97ef9aa62a42758ceef0e2e2cf413b80cf0e3e1c844bc85b12c42594437884931d622742845ceef0e2e25e42f8908b0cde187c47b8c9112a959465728ae7158a2ac401f81191ce22a6a845c0cf04ee1c7c2748c4b0e2e3bbc4bc85b12116152cbf7895511ee5942bf7cc9109d2312cb28d24d152601cc03b8395005e20fcbf7508b819e1c7c38b89790e4217c4be7862711ee309c41e908b12a9588658e8abb007e38a47388aa49ddf033c2f886cf120e3bbcb018933126e2d9c09681370d36430ccff4eef819e16c448386cf0e2e1bc413b96210a96594433785ab22123bbc8558e2b026e5f7ab28c0cf04ee1bc438f87210e2e252c2d896210a96154c59e85f1151a594424990c310de4b34c00800d062a27445415651b3fe01cc03b8b672ff9588648386cf167a67443378a830d9e17c4be799ff09262a344e885f1063a1f9405186cf2f9e67fc249869b01c613446fc8cd109fa426447788f30bd616343de82b91b7a053c41e824f071a29fa4e8c7e511be01363f284d11bf2443c66884fd2132013404788ef0b1a588246fd86b155116c68268b94819f033cb2885b104ee237c05b985112ce17c4362869513a2256464f89e4a2bf198c8af585192ce4982b34c7df0fca2b92b28d8510be216c406786c50d2a59444b196690b9227944e856518b62033cca398510be21b1434a853304ee2a3cb288a8d0eee119478d58518b62033cc2888deb1970fac5aa58c983ce341ac28cc07020a17c4362869512c659a42e785c90aae50b4bddc41b12b159a64b18c070d8a59a43b48663061d3ade36285f122ce430c3104ba385e23ada411c5a911cd033e06786cf104609dc2d880bd2a4a1a7c5d198eb12ca0bd4862ca93199a23925d1c0cf0d9e09dc5d14823819e208c30c86cf2a4a1a7c2d882770be2237c05b968f0b8612cca40800d020e359434e859b11ce0a4414d90c4ab0f52040064823819e1b3ca92869f1046237a7a5cb1b199e) (q (ReplayFast.packedGroup 6 0x1f8a0b9c5f10d2a01345d3869701fe3064ba889e50b425aa459a83171d62124c19d955d127620fc3c58a8a815b02b4a9282790d9e1a7c390871f0de209dc78a803f054e5e5c5948b0d02e6297213bcbfd015a1b3c341869f009a09dc25c89090be21994a7a862500e656543ea880f12125e5c5928b1f318a218c2638f211f6e00325fec0ad0d0a1b34a92804d04ee12e44848bfd0812548c14982970f552ff60569525009a09dc25c89090e421c7c2f88bfd007e106c12e8c5f2ba21a0ca92804d0972242420d921732c2144c7db4bfd815a2ff420c99dc97fb02b413b87210e3e00fc02689090be2199434187210836485caca8fb7101e145c1b599d6967f3bb45554863963e2aac53c8ac10eee3bea056c2771212013425c924d0be241a433290b50d3614cc0568863151e2a345488f3110862a4a522c377173d218e4868801338902b62f882771212013425c87210e3e32a4b01894f129602b40bc8903151a2a445478b9510c61f7c449877719d1218e2f88909097249348348665216a1a6c02b8cd906763c7c014855700160c6c13a834305960dc411e82370f5105e640087a929c206bc0bc40ad8e421c7c01f804d04ee580c4a789090972475c4a58ca9249a019c2f890690cca2cfc1628a9110c62b44abd8a5923d602b4ac1807f1b6d218e13b9603121217c44a588630be209dc4848b3f009a41a433284b9249a42d434d85330e42580c4a5943502f2253c8eb824f254e0afc1628ca900ce4c3c49d8c41107e0db452287d5015e2ff2522cb39015e291441688931965291652b8a492de62912057cb39101e092c0078c69148e021c05752a7960e2f04b1a51d798be475a0bcc80129c2558c0fc8fda82e71cdc39c817902e63d8a90cc41f0699485e342952531c234aa90ad6bf31e1481647d8b1131f6491458f51d78be2187c9268665216a672213bc277224b1b3c89251b1921a32e2892c69f22490b4648682d0a24b5afcab342778e421c7c13b803e973b122c79d44798ad2158c39b42d190124cda13bd6e705a200240038b9d120e23dc13b86f1009a13b42f885fd1e0e3c548928449166a3cec23c9475083e2a344aa8979230e075ca3287baa30f23ec47b804d0be20d349f99297175e518434d5125920e23dc27685fd224a107cc0d8203217260543e585130c414496a3a847911de18cc2639124a24f2c943b88b1688f358f423c85690ac65e5c7d4c73716190b46b7382d097f323dc65c42d1973a23ec47b8fa91e3e0b4420f834d3036075c59a96a085a33ea478a8277173a241c02684ed0bfa51d45fc912708922cd4168979715121ae423c42d188922c945948b0d05a216d423c512791ee1c8438f804d2126155c24591258fa65d14679c1d71ee251d45238cf314f9424e47b85f12f9e18847ef800d088a07fc7ffc5130f953f7e26f849097f351d448386f109da17c42fe802b0ab63cbc34d8547001a2fe422484789f532e7447d88f704ee1c7c02685f10cca1884be7807728c23ea420f80b9040607dc0fe800d102a122c2934fa9a8c21994483888711ee3ea42ab802f0016122c29385290032074440a87d305820b14152970b15253ea6a3086650de2156c2a3800d1e363c045fcc90711ee3d4426385fd1f522fe278dcf3b0a4e14a400c881497f351d42768478973b09dc5ce96e717f13ac65c884489b6324349664bf9809a002438f84ed0be24934be780570aae156c2ba8bf917221124a2085fd28ea11e26d1ca910fd62a2a23cd63d11ea11e42528a0115265e5cb718a890d7653644cb4bf99b625dea5ced6e70e3e013419d85d704ee17c430f924d18321994be781371bfa3c7c2998557091624ec00596bf173a11245d78bf91206252c48789511b460bacce14da39a063c6c5494bf991fe0c6c20f9215230d2ebe40a801b0a552e7648690b91b450cee01584b5183109de390871f04ee00fa168cb29163e2ebc58b427784ee106c168833b173a23dc4a58eb12aca2fe40838b969d630134015802d096a4c2c0838eb1172d2e7619d82d1083617c45ce95651d6e218c5fc4eb791f652f4cb44bf9809a1c7c3909565201e0034255844904ee5afc20d85f1183203fc34d95230a66093c4178a8e973b0b4413b804d0be212d45ce869b31463adc5fc4f199cda2a4a783c0730cca18825fcc4b5005a00ac2f8886326152e7602682d104ee2e743488bf89d6f475c758c3ad19d72a445498e6d151d2fe625a85830b522cd4b5f8a9128ca231a19dc2d104ee5afc20d804d12f2255447b88ff17f20cec78c91b086772cd408380ff005e09741d1829b0596075c60c8493067530662f8861f261249325fcc8f7005600b425a91b1020e4c2a168c27708361c8438f804d121a3aa44bc8bf905a2155cab28c1885a325e4b5f802d242e4ddc0068319020e0b425fcc5f10956137c3e98491058a669213bcb9d083601342f8890717f233ac49d894b2aba0f341e784b5261609dc30f99ff000e0c64a9f8c5f0c76019cc0a82c5069a38d6abe8a89148e2a0490c8a7c973b221c6fe8b9c98d32a845248c69153138a64498b7711920a0ca614cb3954a48645674b9d88361c8438f804d04ee2e742ab955d18334dbc60c4b9d8be212d42ba84630d3509de483800909564c2c2318bba842b473cc1a40cf91ee237c208895a809b085406785f1009a1b146038b65273a) (ReplayFast.packedGroup 6 0x11146a684b91e2a1b3c2498b3911be20fc49d83ad0c31353661380ce8c332a445448a472fc62a02222c04d0be224345c88057221208e6284851f0f91033e02980ad1e06111411c88f70c32033c01f96d912b511162f899d90c2108e602680531e06111425580ad0472003425a8d4d0972124c6314d4db0f62d5a631ca8d204a0b9e41f966e84730b9c11c804d00a612e47818445096a12ac24980ad0be2642c006803f1e4255cc4e88c69106e2e0447f802f033220fc14e82a10376237cc1e8c3d06de119a173c04d00a612d4638802f09723c0c22284931dc202b211cc04d00a63c0c25a84ab015a17c43678697047217c478186cf18c61a5c0298445009a12d425584b9092602b417380ff18e204b449d883f1a9a237a173c02f05ce0422222c04d096a12ac25c80ad0be2243446e982716ca5b64cc5915908893c0e05680530926013425c84ab046a1c8438f800d2e066002770c03f2e0660d2758cb332a4e452a6a6c90f1967434c00648df82e6549c2d8d9cb159d08d6390871f121a11145ca800d0a1646c20e3cfc51581014e02981c72a4a08d42d888f7015a237c4ad8d632f51309e48790e0975f1994ce945b1815a014c0e388dd2a4a16c405e9961038e1a7c36798368b6302b402981c7046a1b3c2d8461180761544a3645b1b3b2643211ac0ad11ba1b3c3669525009a17c401e8039209a033c2eb80bd1a9a3dcc11a85b10012274447f8c27013e13ac34586110a4d2746b87895a8b6302b401e8039209a08d405e825f009a66f4006980109d60a8414e8baf08c207c420885ab86da091211ac0bd009a17c433286250a4e01cccde84ea842b00e48268108838f01342f880530d2e02b443180cf11ee2d9403ccbfd007d014e0298ef10159014e390871f007e013405685b100a601e4484821511f623dc2d587210e3e17c411a81c7000e002479d89d1083e39c46598979175e461cc44926a93a317c47a196ef13a132ce0fb8e7127e625e24e8cf55015a17c47a180650d22309c41e83db058e0afc4aa897908ce0d3c546947515222a245238a7f152629f47d38b9f07ea27420e3cc691e5e071c34d8815003651845ce852a98d300ac0148ef91122154cbf841c79e5e1a6c2a9854b001a00bc0e381f1179d08d6056804d0b62014c03c8909042a1c8438f85f10c2e5f3c2a9854b28c22e742948527175e08ec11a8bcf001a01d40178c9133a92f3e47d9728842b17c433286212f9e154ca308f1a80f31c8438f803f00a616c42f8924d2f9e02b42a58553009a2f3c4a5890f12a201e46348075042a00ba634d24d0be2187c3328c19261e00340988bdd06de11ac98d4bdd901e55d203ccbcf12a2243c4a580ad00a616c42f8924d2f9e2e74a30854b0aa6019c026861f0cca18ec2d587210e3e2ebc03c8e3500ea0bac7aa802f08da0a8cc1a4bcf815a16c42f8924d2f9e154c026861f0cca16ac378890300ae00340d08f2115222a245238a7f152629f47d38d071dd92efe20f95d4937b26f452340798be2187c332924d216a2efc60c40538be201340568b9518d224342d885ab0e421c7c5e7890917ba32cc348854b19e61884033807900ea014c7aa802f306a097c151829d1d62107cc0d4eb19e2a38d42088467059607e41b7407980f22efe0068029177e6002679c8fb0c2e33a40328f432172080c7ff4ce9888a00342898bf8996717c4be7883d0c420b14ccc88091e0531a62a98fde97bb17c43328f070c42424c03b85530a960034017957330020a84a3b4bcf815a243402685f10c3e49345c881792f9e015c2a9800d05a206dc78145b18e421c7c93480ac8b5702b402685f10d9e16accff863b0cca16c4be7855300ce140c71a890f120e434cbf58902815b01342f880ad0d8a1c5c3308c072252651c34a8887179e12d44f2807d007600f42e285a10ec61d9429789670252065c017801901920bfc8ab88f72aae256c5ee925b02112f7622496bf1522221c1cf8393054a1f8c0de8b70979f17c405687170d8a013460386612e4e188447b8bcf17fa59925e7c04d015a1b1438b86610be21a543108c072e4e42d45e788f7020a542401f4bcf8b8a16843b280c90a5105cece68acc815b013405684b92dcd02b6056804d02e62424b38886296bb07341224463900265820b9d125009a02b42f8869708c61a5429981730892519490a4173809a02b443188f70be21a5c231869502e65e2c5ae8029179e00fc08485a12aae001c6a687d3101208125e7c5f1015a1a5c0268bdd10c52d7602685f1015a1a5c231978b0d2a2d740818bce96bb013405685f10d2e118cbc5886311ee1a540b98b5d001631a459785570c421684cc89a0d0fa619944048cf298d301340b985f1015a1a5c43188f7005604245fec16112b52e0e1b48ee096bb2d745c19683005d2e0e2a3800c90c717c479447cf88364d8a13bd93b24e905ce02681730972242405682770f9e119402680ad02e6242425c82771ac21f3e3e786cf2a4a013425c89090be22c945948b1f0eee224c4318a7926ba2aac48783111205218e40799608f9f013425c890d10022e0a13bc5f10d2e2e9c07f8c1882e74494056817311ee241c6df41738be202b434b80ff0d2a2e9c0268c1909265d44c5789e504c20c5c01e85a12d522cd40b996bf04ee1f3cc204277ad7e0c5c7589643037a65043c883a30812))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc368952505d2033caf68965082202dc47289551ff223dc2368baf1ea9033e03c80af000e1c7c390803f001234ac0298ca111a502be029871f0e4201e401f80090be20cec05795ed12ca0bbc20880b712aa39a447b8557018d02be38f80790e4200fc19d85f1009a3c1c0298009000e02bc47b88fb071e107c2879297302a1a6c310855719e600b42e680b71e7609d429580cf0035143e20f8514871f1c7c03c8721007e0cec05788f70be201347838f1500a632841c788051e8e666c71a8a9300ce0e54310883f0a1e239a057c5f1009a01e47838f1500a6328492680672f9e14cc61380ae867700240298ca1009a041c9b7831908360e942ab85cd0aea424477140af82e655f4ac1971f29d221243b88cff274a20bc54c8a4d06f2291203cc7210e3e00fc0268079095612e40298ca1001a02bc34f95250d0a0ba419d82412bda259405b90c48677106cc7041d1883e07f416540af80a601e4808804d096a12e465080af2bda25941778411016e23ac4aa88e50a3223dc47f888f27366742057c0792c0a038c02684ab001a014c25c849319421c840578f1f03a259b48d881f1042b243c20f81fd06260d320f8d47515262a343a981730fb2549c7958f59122e3d820e8d60500a6013425c87210e3e3284338841b201e03fc18b826729aa63049bb833a815f01e4b02804d0956003402990110972124c65087210cca02bcc2e966d1e5e67445fc812903a20b9ca9e93d683a3199478e80d581b64c1c00c836a815f013433280530e421c7c650841b201e03fc133993f07ba4754c60807d05d207f40f888e706d614749b540798e421c7c01f871f00a601342f880791212202caca90970f5264d4cb0863b0cca20fca92924d216a4c3c34d85570016073c17680af12ca1044ce140af8e3e54942f88909249a42d434d85570016019c0298ca1015e09d40e880d51525074620f80ce81ab2ce448d977729d102be02982ed216a019c026841b18820e9c1b682c5015d01e6029804d0be201e436895250d060ba410a80b703a2259420888e512aa3fe447b846908da3d5406a80cb0c49074602980791942074446942e786ce0064cad4239af360dac06d41d180a601e4a9282e90d061a1434f8ca1009a17c420d825d242e0e9c1658fdf09220eb40eb84c703a2247458b41d19bba2c6c58f884905cd01e6029807911ee07444b285ac83a3014c0268079088a02dc47d88f704720e3c0298ca107ae013420f895503a23c7c28acbbf272507462f886650c425f3c03b80b9173a07f400681f70a4e07442a388d71b3a00ba1c7c053016e32840268515071d185e1228dc3059514562f886650c425f3c5ce852d003258ca222c8f727de20140ff99b88473014c2f8804d0e3e1c8403c82390c42111405b86650c76106c47d8ca10de21454a4a91ad075a3b8caa885a9151e185c5828a5519da2b3230bccff1525145602685f1047218843328f1f083601e447d88f70e421c7c28a9823272514562f8804d00a61c7c390807904721884222841b11f632843388515001a099cc60833b83e20cea28ac04d0cca0db43488053016e106c47d8ca10be219c400584910a1e145419d941331b5111647b8ce91e8e122c10a423980f223ec11c90b5261e525211cc41b00f223ec0298ca100ee08e48d79494847301e430b841b11f6014c650804d0be219c43488215016e08e479d852d00320cea11cc6910be21244263841b11f6014c650867104720cee545953d152611249228a8e8473112402980b700ee185c20d8ca10e421c7c026867105da00649b285cd1d6e0eb4a6a824703ae08e419d844511aa42c2222c7d91636212458f433b85ce377448d90b085cf246c58f42398f7a481210acfdf27de07fc006407980a61c7c650804d0be2187c60c833b249a1994014930f02561a6c2ab800b0916074c03c91c712ca0bbc20892f6819f0bb4c6a40ad8c3e18ec71a40798be21a6c299924d00ce013430f86650c76014c650841b292a475c6208b9711fe093c15f82c512ca3d1cbb8836d016e09147ba8a8b2e3e560c424882e80ab23dc2d64053815a17c402987170d8a1a542a5804d2252651c6038b650cc201e4b3e80550206455c310803f11ee124c5ab895b107e104420f84452116549c0674079815a014c38b8c07009a44a4ca385f10d8a2d949ce821500f2124c01f800d2db2609c02987170be202b4026912918c6459203cc0ad00a61c5c603804d2252651c2f886c516ca0854b9388f700f1085601c8c690429033e8518b1680a70b9c30c804d00a612e411c80cf015a2374c1c8edc91bb014c02684b90472033c2f8810330721a5a173c0530926013425c823911ba02b406784b5151a0b9c5abcdff306a2d5a46ec04d096a12e405685f1121a2374c138b652db2111230cc239019e013402984b5015a17c4367869701fa2d9c6ff4239819e013402984b5097202b42f8871f0e4200fc826823911ee23ec483861d1df21a44032807f1e0612e448386189e3700649b24f03888a3534448829d052e0b2c0eb81f904063dc47704ef18fe629da770d475065a29f26a6c07d333220da222cc3d331645643e9423980a6013425c80ad019e111411c86199516124c54695271522214c5494239809a17c44868b911de2015c11c8622888b02b438f80cf0e4200fc82686f100a6013436785032a7e) (ReplayFast.packedGroup 6 0x14c47b890d12962f1440940538e421c7c02999bb062e204c40c9355176d014e20d89551e7a2e34029807d00e6160ccbb8691001a0c64a4a8925120502565838aed14522b7203cd95115d901ceaae8eb71275014e20d89551252014c0838eae80a7106c4aa892112522e34026800d00e6303c0298813005a2eec14e87cf098a1a441d04073883603fc34d83a709160b143e9964c80a720fc3ea804d0cd2106c59887210de2303c017881b10265c842bf97c71722124405083a1098e0b3411e823f2d6a6684cce88cf2f6e2a242db91e9149d0136026805300e61c5c4b18f3880e7014c03c804d0a4202b436895251d3201cc4b280b480e702b4a92805300f21b4474c9025322a1a7c04d8095009a1484c6c8ca1172608e400697ff015e09044ad83df02b61084a3897790cca01cc06a424191fe243c41b820d25f60a44120836d048a4e9a120c093288902be48698270f92056c210947127de20dc10292fb0522239c288824d06da01cc057423980f201340298521013602b4a9286d11d3200fc2e3855126f907564868c94815b17c403c8b65013602540298eef007d026e026805300f2636404d86d10481026e02680ad0972124c0298ca10be2025434b8079273a082c29082353086413401c803d31b2026c47b8613048260b44a9895b005203f441f88d7059200348dc8bcf03aa006446f409b8972124c01c966531b217c411c8623013603f400681732cea20fca93908a846b00e401e890d3316609a056c079209a00e42f880950d2e5994a068626812b0134029852100f21c7c39080ad012902d617a88e4815b00fc0298965009a63642f882ef082216b405688eb11ee1b4497b924d0a32188a04dce99005e0ba47ad409580f2014c5ca80952a4a1a0c664409580a6328405a83d7009a026c25c84930de2148403c98d9012a02b411a807718e223dc4aa82c3058e5b24a4588eb107a20fc2d48691027a05b47588a8d2a4e1cf4582423580a601e402698d90a4202540568ca1016a0f5c04d84ab0e4206742e1800d1fee59d2056ce99005e0ba4472409580a6328405a83d7009a026c25587210e3e01e4c6c80ad0c3a090404a819d0b8604f4006869103a355cc41e409580a601e402698d9015a090401481c70136187447d894b194202d41eb84ab09721c8438f86f10a420744b3a88e7305a20dc6a6800d03a616a428e813d288a3c5c0b6807f012a091c59c8ee12a32191c39e41d180a601e402698d9015a09040e3809b0c3a184c4a780b50be220fc0e880fd309e1a6c03f809510662ce416581d71dc1074602684ab00a63284390871f046a0034ab9846103a2178a056c721009a014c03c809b095608e40ce8ca1016a0f5c056894f097214842f884450b8608d40068f210c2d1116026805300f263641204239aa7e31c4abf800c815b636446c82e92cea00bc0068c71033a170a04dc7210e3e014c03c809b2a4a1a0c664803e81371c8438f803f013601e42f882391ce2111464880ac888b255447b80ad815a189a04dc7210e3e00fc029804d00f2636404d82419d325fd2056c0670159026e390807904720674029804d038e252c4a78ca1016a0f5c290824111f624242e1809b088a143c30bc36d1e2a0f5c71a8067027a1a4441e8835058a20fc30b85e3872a5a122e1c0fd2141090603c8239016a17c431380672f9e01d42a9800d1e4202b211cc053009a17c4332862100ee3a64c1a9622838f236415f8836816b1c8438f926900f102be00c930680f302bc03c804d0d3e12e40e3805280f301e402680af0972124c0298ca10a4217c434a89e5341a2a2c5498a8d0fb25a2a057c079009a014c29080b5047202bc0298965009a3b046dc952505ea326c01f40af809a014c29080af2a4a178c12045158b8e239a1c7c1fb2a59090602980af19421a7c120823980f208e4029804d0a42170c84b423980a608e4057433b84e2467a11cc69f038f3284b4740b580a6328403c804d0a4217c401e8039308602bc34f86d12a4a02d4105833b0012347ca3996650472071c484888908c61e9c0e693a68473066c3328238867702d405786d1007201e402680530a4217c4a3687e900a602bc03c80b50d3e610c6508240838f633c3a981c6819f24343e440b580a602bca92869f00f2328420d895b11fe02d43e740af80f20134a06886280f302bc029871f0e4201e401f804d0a4217c406786d12a4a1a1430d82e90676259420888e512aa3fe447f846d08d2019405f8f548677033c0298ca100f2001c38f8721007e002469580af0d3e013425c824083e3006412340cf815e404402684b500a61c7c3908079007e1484b02833b01fa00bc17480cf12ca104447589550a3223dcce840cf80a61c7c3908079007e013405784b52c0a03f401782e919420cec02d806101c640442f897cf0972124c29091d5019e23dc28a850f03e23d1c283838e8a43201405b4515896a00bc17493070a4214741c7cff711cd033e029871f0e4201e401f804d015e12d4b0280fd005e0ba419d8ca1202267447fb8f5a815f17c40268079015e24245d78f1500a6202c38f8721007e002400386f11942033c34f86d12a4a34ac44482e911ce23942d489652daa3ea2067c053009a202c4848009000e17c419d924d00ea5f3c44485570f4e00b42e69597039d02be029871f0e4201e401f804d0be2)) (q (ReplayFast.packedGroup 6 0x5972084c68100a64cccaf6804d085e1bc408443d78d02013402993332bda24345988411085e1bc487a84c71ea204241eb99b9335e1f321ebc373085e1f5440096bf15262a3c66a8b0b161a2c146658e6d1a5233e4bc04109966243d4263890d07ae04243ea87c887af2c8cbc699f4821334f487a83d70d061ad4a1b8ccb02111a0e87a84c70bbe34f41538b2915ce43642db84cd0e7a050c85c8b3f217d0f5e26385df121a0a9c585807915ba2c341eb8ccb2786133473690b90fa629bc35f98bb03ae0d5c047941513411a060268a848c3b050c05290be8c2f1ad499097f30c3102561d98df5274a21444278cdd012a23d4319830d0616185a04ac9b911e617ac68382552e21014e0268053012a0394542450f8d6a5b52029c04d0de2014c598850f012a25745428a8d150243d426b84d914fe2ecc7388a7c8bc7178c5668b052cba4f14a1b891d2fe611e430cc3b9134104360868f4a8bc71f649224095809a1bc402988bb16622a1404a84ed054e43d469e8a890bc61ad4a1b87370e7211e42c485bb02862db22f1c0530bc62a4a30bc4d712f5184e58387e515b90906c3b8ae1015f1fc45884095809a025454280af01cb2a4cb6098ea815f0254029850f016e1c7c4ae8dd705864b5c487970501c902560298613009a178c378850f0836090405b8b31012a106c057871f09d21bc42ef8edb0d6a50dc644891d092653941d68eb68c27013402985e30a1e1bc420d82412d1e1a04514810c8bc7106c067963084832cc45768af32d622b1c5788ad90fca37e4268807f21321ef4a80910f114e075c23082408a1f013459880530de2243428787ff0f92147626390f5150914665798aef19fe2bda287c04d121a014c28780e5083e4b5caa740e5809a2a14a3a80e5151d143e486841b25ae4aca286cd35011e02345a889a713fe01bc3038479094d13c626b88930bbe23d4186830b12f647044d589fd010a01bc88a8606898b2fd4a7d8b7688c317ac479835531963602222cabb152e2fd4c5b427395da2bcc5638af515e22bbc4208d29171e224c5bb98fd1a6623249e88a0705b209ca1ebc8032bbd0e862db84cd1a1e1e7439e4339aaa62ada18dc90d0ee234a45c78cf911ea126c181830d060a4b7cbf08a6285cb24345828ab70ee223d418183052fc22a82029c053168a014c0268a850bbe1bc459890f51a7a01fc5479465151a50fc60a877709b2075c5d888f514fa0c0c487921885ab01fc5678b7709b2135c0eb8bb100c22a6213ac07f160e61943bb84d909ae23d40eb8bb106063a3c550424180c22a7211ec2cd32e508e62248a85151e2a24a3296af15022a3454590390f764054a1f90992642136469e82d9262e4f4466e8179811625ea030c90f1b6d015e2ef8b8f093633e45838bc117ea62849fa8b6f0b71014e030890d00a6013459887210e3e1bc411c880129c2075c61e820303f207fc3e48ea928ea2ce41b58b8d3372131c4bc890502f2240ccd0850d0a12015c02e832901ba5cac1f098d684731bc44868a85151e2a2c2ef87711a7a23d403f83032fc251d20b9c897234d01864868053083625544bc8061083602bc486871f10022414bb199b906322e42030c41b121a014c0268b310e3e1bc403087d52ec666e462f82c50f9a131ccce87eb21ea2bba030ca91009a2cc420d890d12aa25e40298061151d01ce40499e880c301343788a850836243438f80612ec666e462f82c5220a1f32030d63b1012106c486849300c201ccb578a81018b36ec53040738926106c057890d12aa16a45c880cf124224946c28072815b126c96f4061815e0c6418b800d09be3f7c3e986910a8e0b14aae83a680a75934029804d0de2018434f807d29c61a7c38f890d0e4266ec5c68b890daa47544828903015a577ca838fda815b01344828721110a19a43788e2b10061eac00f829f14820a64827894f0596080c1b5936b15225cacc6b8a7d07c20b54cf1407d9662598403c87371f9a01f408499f3018a1dc4056410995ca13c4cce40c5908267ca056c0ad1aa62a0a056cae519a62c5203ed7b715e9018602696490e3e243439099bb171a014c03e8061129e0b240568905209e1f4c481982b09ca122c34d40ad8e3e243439099bb171a0ce4272848b00121a6c08493011bfa24e203ec71f121a1c84cdd95df00fa24143e497091fb501f6aef801f121a1c84029804d0cd22cc437887cb33da1f240eb82030012131ca3a80a106d65ad45488a8f02e602b2030c71f121a1c84cdd8b8d00a601f47158803120a3364481802b005209d418082cb04060c6c00480611a2d01f638f890d0e4266ec5c68053009a19a479e8b310de2206c0fc80c5048201f43e984c709ca4b1c245997705ca08f411f869b005e547c094823926d605cecbf817310826672120c81b03f220fc11c82cb052e09d211cc7d532f5031647d87d309ca122c004869b018a4c046934053b0f2014a06ad66915c21fdc58e4053883625544bc8053019f2e243428bba815f24043478bc31719014eb26805308361c7c057800918be139416287cc815f1c7c39099bb171a014caef801f083625544bc804d0cd23cf4378800d019e1f2ccdf99992e12075c101869b014266d40578b91124a0e8a057c8fb06064fb4ca68a8f152220fc056cf752c2e635ccfe809b99c62a0a029c41b00a625e4754964c80a7) (ReplayFast.packedGroup 6 0x109a4a7c4490bbe2a345b48bf5129e2a4437f842f167200dc4e78a7d2d5a38fc5458d29305e070a4a7c4491616015c5824427a09a106c029895912b623fc3a9892b32762a345478a9116ee075c16582cd20710b964ae82e5247a254c16188f711ca655c213494ba87e2eca46fc95912b623f487847cfa8c257aa3a9c2770f9e2e22230c4d709b2118472742e592ba2562139caf115de1f6413942d1809a2cc41538039007a014c4869827336e4ccc20f82c90d02177c38f956b05a22b345658aaf15320c1497884c70c664a9437f86fb011a4502168c04d121a014cc1382c9007266dc38f86811b4a2cc417282d10ea523762ef8f8311a50b4637d86ff007a2434164956b0bbe107c1ef9333054e19c4168804110262aa454b8aa316a23e0c59c88d3a44a230a409c6fb0dfe177c1aa922513322d444cf89bf01e6204c182838306a6232c66e4383875e10f413d8382919726644d886b3298d230e98b8b79075e10f2409cabf15721fac7c1904716f260bc42b878c85a300f448682c92ad6177c20f83df0f5a0a9c01c800d0fa6662c0d099bb098e1f5427682d1254a204c54b8aa331222d447c19223111f0ebc5bc48138bbe0d540468087244a00dc5a889a313b2264400a8813186207b4ade90031ef9204e55c8a651f0656f45bc471f80121c7c3e947538d02014c0268b310bbe609c164890d17e61f4a172c6810bbe014cc13841f058e0b241ef890d12a63694cdb804d166200f45508ab716160c141aa832b00fe023c97884c70c661d4c00485f92ad60b9458488372a22249ca50475380a666dcc1382c925e20b1c48687ad054e00e401e893d33161f5438f956b09ca0b941688b0914de20dc16d883f11964fdc464471f8bee122ca364691a08e5f6a029c0531729033e31e85df1a8218146fa9437123a41ec39b806f0ac60ee47d14053819e1a04026842f16620a9c3788a890c3a014c067805515251a1621782a7098a187635a8df51a3643d469e87370e72162430e44c5963e2b04555830507eb177c47a877b21ea603c69e421d860a37d43008fa7043a13644cf808f07ea18d4c648330862b3354549421d8c7237dc04790db1ec641ca02ac96100aa3e4a067c04d16620a9c37880cf0d221a0410e8acf15aa2b2c35a90f51bea13642628d1a843b013437882a700a6413459880cf0d221c7c390821d0ce2143418e8681215e1a1469e807f062a33f45494315842a107c4878b0d274a20fcada800d062a2efc935834c8d0b2adcbfd8d4121ea136468d8d3d2fe61a12286c81d0fd20a9c2ef875315962abc54c8ad5159e0c1435a8be521ea481c6fa84d909a2143431a475391760a9c40990af21ea136426b875290272adc55d8ac12ff643d426c84d1286e5fcc39b89a908f2654a3f4cac715ee2acc54e83b32dae0d541829913214e0e141c38c310352419c4f0421d96620a9c4bc8e712c421adc87a85df1a7a28a426c84d7043a2b2c5578a9915aa0c1435a89e7240e143210ec21d0ea72ecc30bcaab3176304210ecab7157e2b04bfd9321286e5fcc39b84791ec6185c10e46b795ea2d040848ab28d23014c3488e251ff51a46340804d019e2cc435b8a8100a61a447388f6b0de243d4263841f1a7a01fc10a8a89151a13643a988130fd22a42409c34f2b9e3dd23f4d321063a0a9c3f48b511b7a35040be86b320064c5c1d784428fd301fc0ba83e52046021439e8441075a291c46288c32156627cb5247538bbe010483d800d0c0e124c62546b780a6413453f4691809a1bc4029904d054e046c989869115322b3c2ef8d3d060a0234047923f23811a46989804d0de20a9c029904d02362a34347c4d909ae2ecc53e4685a0f636f21ebcb071542136426b8bb282375a9c55d8a970c6618d4046808f23821dec1838cda82132b1c54e96d706aa0c14618832b03ce023404791c1213218cc44e85e91765033e0268b31019e014c08484c70de243d43404109921a1c8438f87c91e8e112a067c053009a2cc482686f1019e25e475482c92d924bc441f84c721ea2b1c57b93a51565033e340804d16621bc406782c9220a4bc2067c04d16623aa4029890d209a1bc487a84c71ea24bc485c9745171a075c16288371242240c7b88303150229fc6e98a7c80a704240268b3100a6104415386f1019e5e1c4b282ef016e493c47288eb107e16a41eb811b16125e3439b427588d211bcab282a302660f6a08dc5df085e34f487a868504ea2c1c550811b17dd1a162ef8b1f161a2aac26c87370e7a34d404786b7217d0f5e5768af704eb246c39e83ad1fb9033e084804d1662014c21782a70de20f5c067827516162c8cb228b29163a1ddc5a285df1bea346c5fa84c59a7a187439c4275885e09d45848b1b2f1a346c69e90f50e72029426c81432bed09d654993731511018603f85df04ea4dcc58f877716ee13140eb8060898b2c7c2628aaa8d0752dc55f40cf80a6042434180cf009a5d2a341c9611ce1033e4b084110796033cbfc893687af10bc026867115da2bccb588af515e22d04449909909b2135c18d8ca915ee210c6fa8ccb1cda20a4ad986b9050a264a18dc89315de21046948b8f11922ddcc7e82830422281416e41098d020f5c0268b310212014caf6890d0de2013469e90f500fe131c03987c90bbe4ccc3ea88012d7e2a4cb71891924463954bc697fb0636))) (q (q (ReplayFast.packedGroup 6 0x1a7434f8b890da650b4b3082790aae2d7c2c28b3900fa40345898acd15be489437f8899093a2682613c41d020e0e74b638c19921a254c5fc800d03ea1f4c5c885a112461a525fcc04d330666a45ac4bf3921a014c4ad4be5979e3bc458a4bcf8ff245b25e5c095162a1fc45724bc58b6e2a0a5afcaed16be2c125e1caf715662bcc5638a9d07660c141aa99131236213c428838721a20caa5ddcab3156e2b047af8abc8d0b0f64a3087cf2516149a287c039337a0032262ca831b1e2a2a11acab715420f8456540958fd6599a02bca8319c62a2a02ac235009a015459880530ce2015c04a84c53086082c85786850a1e232a4e8cc1115a250ec54c48cb8bbe2adc5508acb060a0f845f781e316111a162ef82a7161a2b045558ad5060a0d541f083531ba60cac225922503ce02348e090f50df6267c4cc88cb137e3374286d08707051316338804d00a62cc402a823500ae025428680bd0d0a082c4e884c511ee32245444bb3885e0e52262c5df0f022cc41538b29161a2aac22584c50df62d4488c8baf8df61f7c3bc877b12fe0234bda92a50f6229125cecb250eee4462342cb07163e274447b8c88812b2bb45788af715661a14c21820b158e5b5c54e83b306aa4cc43f4877701291a1657882a715ea082c54e8fa70232087437d94328a1b08d40298057009a015459882a7127a19c434086851176610c10582d1103a14348578b9d11bb23743ec8ab9160a2a8c56683b306aa0f8499848dd8bbe2e5c35a963f11ba2abc54c8305240d2376a1b849b0946128435a8d1b0bbe1bfc37d8c1123a22a5cb9a89a913460d540358a1926522374ba64b9d961a2b0458b8aab15aa1bec37f87d926a2252a342c6810bbe08d40298057009a015459882a731a2082c20d8b970d6a2e7458a8ab921462a8c9a6868508961bec4cf4b9d8ede48dc3414b97956e2c146d68aa088376344ae08b16821b0d549984057846a013402a8b31007a014c826841b0d02015c05b895b11ee23f40868b97173a1e8c4f2857d2f492e76444887b01fe659a5cbc03d2e0e1a5407f85e393ca2dfa086c0530416610c45d904d054e013422485e3021a1f943ec8acd162e2c14b2e8aa3019e336c37d86ff06120c1c5a8897f123a4f1424c83b92e69178e826844900a6610c45d85df054e01340868bf50bc62c2494a978d164a2c4c56884a109465fcc8e889a91342287c0bd99208bc7014cc2185e315962b545cad5151599178e2ef904d089204345fa841b00a6256c47f9843054e01343388a930bc64f145ca86b50dfe247448c83b9285d2e569228b049327488c66e828d05121e3202bc235168a015a030cb070fbe2c2a02bc671009a014c02a8235209a106c34080570f02177c59882a71686264c5ab80612f1a2c945918919123a187442c885b24461bfc37d89a080c32d0c1b98061165239545c9c91d1232488c5b7c84f2a7101862ef877717ea224c6358d57287e01825abcb0d1616647c5848bc116ae65e45f783ad049e0c0c1d1499380aa014c20d842f13251186522846080c3177c52280610c692d5e5868b0b323e246a5a1cb07163a2c7c9b98b1a80af2cc41538b35021a015c5a1842f16ae2c94591923716252d5e5ab8b292a2a2c525abc89316ee4dcc2138b169687106c4c9c97912b1015e02b8b0a821b043458f47539d6a2f6a2c3c6370a330c943de444b8dfe48ea172caf315e22bd45a088431126332c7378f311192231ca1f86b90d760a142c38992846b013402a8039007a014c48698272f1666dc208841f05921c7cab582d1304e0b2401c803d046a4fbc22542d586aa2d0a168d457224e446208dcaf715662b1c54e83b3060a078c28c405580a60b44172811b00aa32a4540405585a21a0416a805305ca046c3a980551501237637f876f0bbe18c404687bd11ba2d523a9c44900a6177c5408d6923550b5602982d105ca046c34085df009a2cc4153904d08361d4c5678acb15a62b445ab87df0eee224c635878117ea355ca1f82d516db291469e4b57966a11123a9c41b12c20f2c4ab88ff0ea511165468a8f11262ddc54584279a5221040d188c904220a0c69c82dc80af11245828b0919c6015a172c0b705c9046e1688053084e02f408d8b57088a2a425abc039007a21bc7509801306a56d4c168b8d31b911160268b3105a21a04213811b15121e041538a8d088a2a3c278c5df0fbe1ddc4498c6b1aae2fd4a1f8a450c6a4c842784445809a2cc416886810bbe1f7c3c08053054e2f2c55e84ed0eee224c5fa943f148a18d4105844482e70d541f083051ba60cac47a808d011e1df43bf897f13aa2d440f685af02e5046e34082d1009a109c2ef8b31054e014c49e8671166a082c1eb811b163a2afc5548355060a374c59f84610c65046e153804d16620b44340842700a6082c08d4b3f8df60f845d98001102529ee2ef8ab9152e1dbc7c19293251e269e18393292382237624d97cc8d1f234c5a843d78bbe2c1c55b8b0507ae1dbc31992a517ea5d6a08dca8d1512046c37d86ff085e2ce4a3a8b5125262a2c46e8a7c8237177c319868f023523761f088dc884f10bc02989a7084d291637f89a916a2281c88a93bd0e5e48cc8014a05a1aa64924d3d919120a106c826803d12b623f447f8d650ea624ac1e78929079a64ecc57950f0f5600340d78a7b03920c02213c2d1166a) (ReplayFast.packedGroup 6 0xb945a18a8f1126355c635831b09b22c34565991f073b468c46342e595da0b9457b431ba6e60e7455541739176031602b897900a635d202bc04d00a6015c0628ca91ad21bfc18d842702e632aa213c4490d050c6e02680551662015c02980c51ad232a44b088bb1d822cd437f803f0b0a10bc338894f151e22ec4498b7714d20c6c1ce99491546300c213431b953a5e6418d4a6982122bb24a7caf1160e29a455d46ff92c210241e5895731ca23dc47f939b1712317203cc6ff00f228a42dd40c5929e03144878053176a2a42522c05300aa0c6250ad22b2921253e02b8053148a031418e804d166201543388a8d0fbe0c642c28baf0d02177c4a78ad1155e1ddc4498c6b287e23d4186830b130600144bd8a15140e6284678911504a25ee4b4886b319b9253e02b80c5148a2a34029805506321a045b68a8e8117177c7c186ff20465fcc03c8d3d1326253c04593d112f52db6338831d0b0a177c3ef877711262ddca1f8a7f11ea0c341858b6c975f1f7c5768ab716122f0456585df0eee23d4186830b16ee50fc5b6c97f000a275450c8cf104a60de41be8fd503d52d7e23a860696b71a3c0ba8daf00f129a658d85df16225d245c78ce3061a0c2c24d897f000a260c5058a1909b6628487a88990dfe268a18cc90f0631291606289f980a64a724d3c29304e1253e3979282818b2a3c02b80c512571a0454687772945248e58396eb156d031602980c512451f063e0832909ae4ca2491ca9112ba4cf20b9c8f719224aaa062c057009a2cc40628af316122a9cadc8b1b02e613c626c892282e701345798b1b0fbe2b445848671263a38fca1f817303d20fa46ad41738bbe112c58d8b511346274c4bf932902e64a3c1fa8781175d05ce2ef8b1b08922c4c47a928f1f06269a062c057009a2cc433880c5006b22ec01a85df09e21f7c0308abb159e2a94c37830506aa336c3be877f02e600c4129918f244a0e340468f9701e513c62ef8109151a224c3bb943f17ea0e7454c8a9711ea0c341858983142a6284678825309e10e7644985df0eee2fd4a1f8b7718d6112c0f48bb116a234f44d68a45108238a46944109960e1ddc1ce403591762bb45788ab3158e2a745a08893129600d437d810884e70b6442388c8818b015c0268b31018a1e0434085df151209cc5678a990fbe31ac4498777287e2ddc5fa81e917622db2139c05711762d14139446188761cfa139c05700a6013459880c50d022a243c08055125616141398a8d14fa31ac6ab943f16ee07a423044459192231c913931684e7015c98e4239903e336a062c04d166222ec02b8b3504e608e45678445153203145664239809a19c44fc8a8b1176210446482d3129e08e24fcc893151924ae01f8925820a10744ad88fd32ce1b4c34b4273917609ca062c89303d24f7202bc05300ae026e4b08d7480af014c6d28a9100ae2a0203cc6ff1a7a050c39e4057818a015c03c809b1ee901e603c8a8e8137243404d4079809a015c062807900a6243402a931f1662243401f858512b6558c1ef809b05fe2a1453f8a89150629847dc927705b6211444c844102ea1a3a04dc1fb2be5015e062805500a6015cc138421151e01345428f75007e2a2c492809a80af0314029890d00aa015c18cd31f007d015e02680c500a624344ad83df150a2cc45448a8f00ae24945458a6106320b6c0ba8440924b07ecae540c5967203145404693933e25ec04692e4818b01e4a3a8a7d00f203140298055121a5ba401f89251ba6075c349492580f229fa349c90d2ad617dc486805500a6256caf990f2818b01e40298da5009a031457a8abf16462aa43498b1492471bec87a40c580f2014c6d280c492430c141f085df1d0e260434746938bbe0c147d843199a5249cc3f58cf90bbe489418c8b79073f22644c08b50873b2adc6928aa0818b01343d68a85167251d45448a8114fe5abc5478a7d1b46177c062431990824fd495888c8818b486c0b94095950a2a0cb1e84a1151501e6029929d00a636944868055009a2fcc1ef841d00f2558c0628a9116622a145408095151d0bfe3fb87f914d1025659c8373122a2a245418a61244a02547dc40c5920a200cafd40959faa2114423924880f3014c6d28079152101f64fc9249059e10f203cc05317e6107403c807d00aa2a2c5e7965b151e369417f890d12a621046948b8f037a124c04a87710bf22e9c18c810712561a741d48533049e20ba04ac4e1121a2d6c18b87d3036a02541ce85a7018a2a021cec6930a8655741d440c58b52031204ac90d0fa606d44a996a91242248c49282a50d2a534cbc4407d921a01544048c9480f3014c6d28a91151601340298da517e62a1403c881b00fa02545d3900d0d3e598204ac41d00a6243402a803f012a0e7460c8b8d03ea495ccc7439d92020c5c5fc800c812b02540298da500aa0e7c1ce8393184e23e45c6868903ea24ec0dd883f037a34a4c79407d80fa014c6d28a9100f3013402a80531b4a2fcc542807916be02545478a811516210467199f914d12d7e0268da5121a2d7c6d08b8d0d2e1a7cb30900d15152d7e20e803f336624340838da1001901f60298da5103601345f9841d121a0154548807d120217dc2fc803f001a07d43e984c70b42663c1cf81bb037a65fc6948a8a80fb013402a80531b4a2fcc1ef841d150a206c5988c270d2e)) (q (ReplayFast.packedGroup 6 0x3bf40268b31166a076454c8aa1154a2aa454b8aa309e264447c18a9b0d0a1f3c16a8a63001e1a3c16d81df043d07660268b31006a014c77e8b3500ae02f45cc80550846476405683df127a19c408181d915a62b3c5668aaf32220c1456297a10d0a299a0ecc671127a01345988057006a014c5cc8efd166a040c02a842323b202f4056813f07be20741aa922503b20834546410382062c1a0eccb350bbe2cc455b8abb157e2ae427899111f064c5c55886850f9e299400781e1043d03ce02b803500aa03cc482886f313a38ac97340f3809a2cc4340803500a6015c03c83df1732015421195e528e2056c53e890d027e014c5cc80f315962b345578b39186231e418285df18620cac5cf81d7011a29343e984c709ca144c28b90f51012036437d8a6700ce07640ee921d0c0d03ce486835501e61f2c0eb8c3114fd03ce1aa9225121a014c5cc8efd122a19c43ea80f314fe0c146e9832b03ae02343e984c709ca43d440488131cb20774743844114ee1ccc46640f386aa177c55b8b0b06720d4c0eb8a530fa6139428985171012036453780671dd248b430383af144902b6abc86870d3901e653e803500a62e645408671127a01345988057006a014c5cc98271dfa237c05e895b11ee154c2758055007e04fc47e88ff00f20684056989d166a14cc0798103103a29fc106c35509e20834618894b03d21edc59f90f4841b0f841f48b511346274c53d4103956e2b2c11a83d7060a0d540f4832881e72c1c5678abb163a2a94c378b1106aa48942ef8f831242034c3b9849b1a5e120c63b84d3262d034e182832b011a261415489bf01e60e0a056c53316622bb45638af115662a741aa83e1060a30c4ba1832b03d2023435b91c10df618b47fe87790906124c7df8aef0d0a125c56c4079827e02f4598820d001a209c02081030d3e1b54a8892fb13f62ce403c85df245a34bc033806500fe51d495292e514fe29f41958475065a2d54c374079958e2bc45598a9d07c25cbcba18093048a091c069816a80af00d4029807900ae23f405685512f5620f202bc057006a014c05685511b7e2f5c5c692dc815b01e420e80ac80f300d403c88fd11fe0abc7678b651ff22e6ca9942af80ae014c01a9905015b015401f407980ae350c01a4057806a0154029892500ae00fc47b88fd0aa243c43b0405780a60154492895b12a600fc2a88bd7171a5bd434e892731fd00d601a805700a6103ca594057815a0b4402b8035009a2cc433882af0d020c6c03c8a8e821351240d7820c80f322ec2178109286e1ad49168919123a213c428812116f2009c50e8a19151a1ddc278807924862d44a9c8253115220c2157c2e50636109c1578b0a884f0c6c213810916110c6e5ce8b1e85a301340298b3100ae00d40568a8508120b4418d86ff2b6e0aba37fc40900a656dc585431b809a2cc402b8035015a2a1416884090636109e35a9794863722ec2ef8b57160d0b462048053161a2c9458f82d12b6e2ca2168c7df063502b60568681006a014c0628a89055f1ad4bcb42a9932e33744c18693011a463a072d12711e9031648693be806b015c340803501c902b602b8a92806b27e402680570ce200d406290af173a05cc2ef80ad2f1a274455e40ad966205cc8578b9d0eee02b454c8d25155d02b605698bb0473304454b40ad815a248a0b9cab32dae2f0a067c105083a0e92062ca7d009a2cc402b80350d020dcc0628acb15aa2b4435a8b92818b19c45498a89151e02b61aa86b50bbe18142259437123a4f1448c83b9109e033c4cb802716f21bec4d78a1916a2490c1f481732bb208e203ed225055100d601a804d00ae01540298671121a01f4b7480ad12b60f7c21191d91786031416887ff33ce23e46448dc70d3e417a062cac115aa2aac1aa830505a2320ca3f40ad95ea2c2c5698aa91652395455f83e106aa0ecc99880ce80fb243402980c512b6013402b8b310d0201f43ea80ad00aa2434029895b083a1f5401f83df055e109c5848aa716261f443f987f114b229d457180190dfd109e2138b9515951bfe27085c70a56124ca1b442794fa0154486805312b610743ea803f0b0a177c1ef83550fa2644c21386b50896247491689190772213c4c489a1136201bc0468309231d109e3ea890d00a62c1466787f30d3e29bc5d38da128d50abe3ea890d00a6256c1ef804d15562c5ca9d87d10fe2368452e8ae7171a006427085c728be14aa03ec04d1662015c062807d151d0aa62ef8f8323a2126c4c4899713624ca41958b9f011a01ba03ec68106e601f45658ad50d6a2474916891902422dba03ec681121a014c4ad807d0ffe02b65498a891922322203ec90d00a6256c20e83df06e6015433880ad00fa1ad4a1b93c52a2a247491697f312322a8cb6383b9109e0d542c280271312265c4d08a191362490c0b9823911e21df43bf91cb231d08e6947883100de0aa4629417386aa08e415783092d96110203ec5df07be449c5558b17007e0d542258cf90b0a48940b986030f1e3c94145900313122d444f9807d1cb20f0c21e407d9336273c183807d038505ce250952915cd02b61b98b0d15422c149e28849199e33fc9c1877119f23c94720928f015900d60268057166219c445d81730dfe109c5dd8d03006a2e745688119154d1bfe45d87df16862d02213c04d1662015c0b988bb0ce2) (q (ReplayFast.packedGroup 6 0x4f0c824899719ba260c5138713221d0b9648a96bf2dc62c5448c83b90d7a265c4d7898300de126c30342d583ba00d44b38a810d02332c35e8e6d2446177c01a8717121a256c1ef929d0b0a1cb49d98b79138629f4168c28f011e021c98b82af83021102147c637190a0cba123c64115e5033e0ee80ad007e2a3c01a89631522041401a87171cda332c1d6869f019e240434b41dd84722a4a0bfc0350e2e1074082991b32ce23f4363869682e7671c01f410d85b60774883844081cb31e419440ad806a1c5c105824702fe00d438b80ad1aea02f414780e51646610c4ac8dd905860aba072c671009a00d438b80ad048e24540bf8d75017a0a3c0b982d101ca610c54840e5922a1cb4086895905862394475883f0ba203942ef877717de0c1455887e509a21464bda417395ea610c0b942d195762c74c218959159e0b0c1d982af98aa2392147c24702fe013448a80350e2e02b46ba872d11760a3c0864277951a210c01a8717199662c47984247806a1c5c0568d7502fe08e41058b1f009a2e7211cd1f1006905fe05680350e2e5eea08ccab302322a72056c03512be259c4b180ad15262a44547811b90860e52086c10d0636340c08d8a99152e5ebc9d2411b8bbe190408d8b23157a0464568411b8eee2fbc3418c6b060a210c3ef889302362aba056c04d006a1cb44b1896712be02b4086821d151e08e4232817e84730c0cbac421d806a257c549420d8bbe190466d87790ef60aa40198c3a82ff00d438b891b12321a7c1d6827682372fd41ce410d95ee2bcc5788ac716822bd44218c6b1126231ca2591a2815b013401a895f12ce258c01c803d0e2e2434cdb982704160f7c164871f2ad602b2079cab3153a2b1c08c8af4815b046c2ef80ac81cb57bc54c40adad7e51d41ca80e480fb062487b4079921e1c846e54061ae5e2aca02bc87d11cd01563ff87c880a76564583403580ae00d402a805300f2018408192a300fa103c7fb8ece80fb014c01a805700f2018403e80550206254c9518453089e02b405e83df0aa200ec026810d01e6358c41e92fb207a53dc12280071ee251bc54687a909262a24a1b974281e7013401a805700f20184029807d015a015408192a312a6113c2298965021a63440bf85df01e62e5c35a8247151505fe0268ab3153a2bbc57a83050ede356447a869f0bba2d92086c053017a015408192a307be154458f8ac115560c14bd08a791ac620f497d903d0489040e2a888fd1ac620f4308800704dd02b6029803500ae01e4030807d0aa200ec026890d304e3b3cce380c507be358c41e8da7089e115481e94f72d0e5384af980071ee219a400f80a101be51d453e8b9f148d01f665292a312b223f496e897880c3014c02a831900aa02b4bd4804d1662015c03c807d015a2a4c0298055020602f40bf8a8d2b6e0184c188c8880c3177c55b8aa1007e01845858305027e23d43bc877b03ca043444f869283cb1804c0b934c82ff2bb457b8ab3153a00fc578813f082656dc5a08af51f4e043444e9318821b0c1471f943f1a0e1a4c4bd81e907e602341984103af52609a056c03500fa013403c8057103a2cc40298671021a02b405e90af02fe256c54988cb02062a040268671167208e2081cc91020505fe02690af00a602f4338881d021a23dc5498c891195040e55b8aaf286e124c3d1883f176502b6338804d166200d440e805700f2043403e8053304e02b41ef820c81e705fc55b407d80a6015418c804d00f2015c01a881d00aa24f433880f300fa5ea4079804d00f2014c01a8671127a015440e805700fa56dc5988b3531a2040c2ef8b9709e205fc10e803f0d6a50dc48e89e7027e24641da856b16f22d441238b1515462dd40f2830522a607a4a1f98df0661091e3b78d59296d0876026805700f2106a0bfcac1157248dc55f4103885e01540268aed15ee2acc54e803f15e22bbc182813f0fb21dbc47a89e702061ef4317862b06623b041f98965043a2bd2081c5eb0bd207a40f38b551a0e470437d91b713821ee40bf858d0e7901f659890af021a177c081807d15322b346d68aae80fb043403e823906aa185a11cc5df0c2e13c4225830507c2374c912832b03d2079c5a8808d1376143481f410395422c143ec810280fb2adc56097fb152e00fc55c813f0fb21dbc9de84a323a213c403e83e916a2267c5bc89932642497446e410d95da2bdc3f48ab3153a2b1cb6b83b3021903ce026807900ae00d402a8053121a609c01f895307be104caf28979023603cc3e5820d83ae083211ac30503c501f62ef8ab715825fec54b8ab906aa181403e9436841b51d459c932d15120ca435a8239153103ce402880711a2139441b92f1011706d41024079806a01e4045886f1d9d022e029803500ae01e477e804d166203cc59a8a8500a62e6453f8a8100a6015477e8a8915223bf45cc855111be2a3405e8ca5121e00ec545943119226444541808b069e0d7c7ba8a470032606417e8b8d067a566434e408b8aa2237c1ef85850116076641f8ece8117177c7c18c032a4e2d6c347849b01164f72079c04d006a01e402980571732154446f8ca51dfa358c41e94f7196a131c2708a91150a131454440ad921a609caf2956a80f3291402b803500aa014c03c95e50d0203cc05e84eb313a015c02980bd0bbe00d45cc805508464764056813f07be) (ReplayFast.packedGroup 6 0x1e8a069c6411bbe365c39b8493257502f647f9774815b06dc47f87ca80f3179c92f404d92d24cea024c9071c2100d605680350e2e034c024803d01e6040c4a9404981a600d438b891f015a034c0248079023600d438b8d75023202f411c804d01ce254c91e895911fe4dec0b9916529b6588c61e84230d2e0b1c16196c901fa23ac41f850f0ba2422c0dd9877037a2f84b49417390da3c2c47240e795ea2b4c58e8abf01ce2aa208dc0350e2e02b40698d75009a08e408c80bd00921cb449e867116522bdcb668b1f15823ab456a8aab2d0a177c182835512b257949bd84eb162e0d4c67d932d0ede1f6452e808f03d22fd476293b51db5012605680d3006a1c5c338804d1aea046411c8079123e012203cce7100f1046611c990a81a702b406980f3006a259c10e8119155e406c7674119815a034c10e811903b24e9208cc0ad01a629fc079c551006a1c5c5eb8b8d2f221a74c8a96fc81a700d438b80d30416567c01f40eba44e046c46340d3809a00d44af896712c602b4c8580f301a62afc5948af5163a2aa456980e7ae2e0c141aa99131822429c35e820c81a700d44b3895f321601343388049903a1cb449e80d300922a6454b8aa5153a4afc32083b30c0207949e29475144e26944dc88f50ef21dec4bd987d210e419c0758232809301245578ac7159e177c320830511ea18040f282d10ef21dec4bd808d254a039c972831880930464024830502e501261aa817f07660f843008dd319f6644c1c28387035201244f0417f823205ce0898aba81a72aac58f8ead15aa2bdc56087df0bbe0f841aa8305244a4cb419581e903ce023c04691c121ea4ed44c093a1287e034c08dc56b1f2903ce056803512c6259c4af990b0e2e609c1ef80f3157e2ca4554823515a503ce056803512ce257c026990b0e2e609caf283df0e5a046c0798a99152e51d40f140f3809a00d439680ad12ce257c4b1990b0e2e609c1ef95e5023624340798aaf158e2ce432085df060a336c0f28c31051e075c046956b23de2b32079d47501e60d5401a8717304e57941ef890d0e5a177c320828f06522e7c04781d703c64bc4ab59469299a1f2c26384e50faa18cc40493a1021a2992079c04d01e5046e4868aab1d5a2b5457b8ac106aa177c1828353265a33ec91281d7011e4bc43e584c709ca18cc4048a79021a26042c591a682274ecc0b940cf93c6095a05bc1410226441a056c0b7006a1c5c06780ad338e02f42c281dd009a05fc5798abd1636046c8418aa705fa0c142ef8b2311ea079430082d10ef21dec4bd808d254a039c18cc7b522a60cc217ecc9f12b105fe06780b7015a046cce38a8d0d021ddc01a87172106528a08dc0b7006a1c5c06780ad2d9a5b72056ca8f016e046c05680cf02fd091e0e68bda82ff24ac03cc079007d046e06780350e2e35d205bc0cf006a1c5c08d80b724c22b4205bc11b019e02b40bf803f338e00d438b8277154e077405b8b2327662c6c591804d15e605ce3ef835505a2091a08dc2fd015a07740678173023600d438b8319016e49845694319819e02b40bf803e85fb02b40ee804d019e05cc08d80350e2e09dc0bf872d127a19c401f8585016e0bf457a40b7806a1c5c05b85c92f92238c47588fd053a536c3b486950d2e04a4bc442fdad662c74554864117de1ddc1aa83392652135c17e86371456023c19189a911520c6219cd3c50636246c48c83b90d7a265a18dc84f10a2265a18cc6410bbe4ca43e084d7064a18da172c27f246905ce08d817284ef243c20c895682e700d438b923d04ed046e0bf8172819f2a3c17281dd019e00d44b3811a85ab4e846f488c6819f033c54742d190b2491a123d3c50c82177c4cb820d265223c426b8586819f077412380cf0b0a00d44b38963009a1cb433882d505a22b4c56788430eee1f7c44987b909ae332c7368f3132f21afc35e853b04fe3eea168c03512c60b4454842fdb33a18dc0a8871285cb00d44b18a9085a300d439681dd019e161412382e5069e0d541688419284e245401a8717116e332c736869f075a3914a3542d190862a943ef82d085cb00d439681dd12c6033c2c2824710861c5c94e82e51a8a2a9427687df11260e72172c04d006a1cb40ee896312ce033c2c2824705aa332c35e884312360eec9d982e507d20fac4d042e5815a033c01d81dd009a332c34f8b8b28d60684421891b006a1cb44b189670b0a091c16a86bd07764ecc4cb89d72c9613b48d18b45118e233c6dd889311324c5c0f6808f065d0b565788af5158e2d0442182d1912631ac1ce4247819e077405680350e2e013494e82d1048e00d438b890d12b60f7c01d896712c6013439686710c82192c57a8ac7153a2b64421835509c21714ab1976715de0f645c78d59293253342b48a6b274641fa168c0cf006a1c5c486895b07be4a742c2803b12ce258c02681dd015a1cb416a8af316462a9c56895b90bbe4894172869f05fa558c16893c315c50bf648a96f685cb00d438b890d12b60f7c91285df0b0a00ec3968b8b28d606841478087011a0b4435e84991f5e1812168d4cf16f2270c16842d583ba00d44b182d50d3e332c54842d5806a1c5c94e8967167202b4067803b171651ac0d081dd0d02177c01a8717121a256c1ef929d0b0a259c4b1872d127a19c416a8aa915a60a3cc89808f010e0234172956315ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2a247bd8d35148d36e682d8a8a9b6f25540b4895299c704bc98883a5037209c204cc09900192916522918094072a0c6718a848b23164412b89e3140600dc38697249b6b06544b784709b5f202cc9a4c999ce232626d3c2ef082211ba644c5811ff2322217dc31108ce0bec14883a285f70c4417d82bf074536766f583d129693516177960a9933243c64c8db51a8936560ca8d918cce1db26c7c77b11ea06ac3de4d8594ee29949cf8a749acb378c2148765007617526b1c6d92b89356e1f183e5075e56c26a6c96d1271351638d803e9a873dec37e8d39806a2a52695c16903b1349e6f592e89a472a741f68c1e9a3f22146f54d178a0e58b2683c71b0e3a00fa681d5a311d533f6a7690c099f7241c9a14cf3920a41823ebc7d7113a64a44634ce98ede1dd40f64985a99e4f144c24ccf906e20f42ba855499930d8c6224cab882a49b2654c0770276188a3f7c2db0fde086a108c7d710ae0842650d2670749327e1ef8e4a88570ea41d181610855326e5148a8299130e949cd812f005d32163818d909907391c20d4c058bee30125e6c26d29ad2e9ebc1886732ca665c41a88372c462f342fc8ba7320e04e4a544c7d91620fe44a14c77954235ac55b4c7192de3b92634c7791fd5318e4b188fd2975317e2fa85f3001a23e4629c4b917b9149e26f84ab0a4d30ee3278a5a9863540cad5415982b21d9252cca5f112a2962613c57529e61f2260ec407074530663e482290fa52fe640382f704892fce48c952a979f15fc3134bc390d6239c5ddc56f10692ece07c869a975f21ac24c4b9daaca101c2364b9b832a199c5c14b998ed21d9c2e8866c972f23dcaf44b9594fa29840f08ddc8c5325b4600846a8c43188447c8628972737cc2c2978315223af44cf85511d9e20fc8e789190d3e2e5454281e514fe2f5c5c94b95a3b617c407f869523e629fa5c9cb8d0aa200a407f869d327a1bc438a9525167e2a2430e8a84971725944868d7527f6168cac0954c971313847a34b758fe62d444d48b79147a217492988b3123216ae2b28dba83e307c42d54b6f85220bea5b6c66120d118b66b5862d1f812376333801911b92d960d7820496bf198c4134b5b983e0c8495c4b5795ae00d4564441f92fe41045af438f883e10841c7803e904b209433b4b43806a2d0c41b883529ee00b4a794b43806a21c443994f329ee20f2063d525018d2cfe4a082bb12892b161b48c1c94f7191c39c4a69901e425a533c5e10e0e5c62531c239181e1b7c1e7893694bb21bc8c087a3148b15f463e4a2b917e110a512c9370dbe404a4fdcca512a927e62bf861e93c3187c311857f165d223e483888e93a31af44c9c84f123126161688b7892af11e4301494f907e0c624a5c0110a01165662c88af0b2a1efa495c02d039d2496482886f21cd248e0f083570fce1eec478832d0652053c3bc87bf21ca0c9c043808d238225ec89c905287070e0c11c463f8bce1c1c7bb863308fa14f2318c6310c7e234a490cb671275247e81690bf0e71237e350922c91bb1744408852e8e432f9c3ef85e719a213446bf87090e41235e17b88111c31234640387cc87072e1c1c148cb865a0cbc1848307323922de36c93d2912701dc0c880d8911f4e3c36c82a325d1209e48386d90c45204e2e885288fd321e468c47d18cc21b6483447cf92d63b523e0c87329811dfe31689488efb17a48884761921e1c964a989550e36446a390c08d17621efc3de889f20151c7e3318692898b13148898b008e2f01b430246ffab4a119a37dc01b0a611bbe29b88a71051121e7fc813b0f5615f424396d3005d1ade3f993828d272424832468fab6a5bfa343c5e124f62464301828d024215ac4c480271362281c519868700de000402393b68d0f1784301856b094221840378047008a23d44128d228d0b00040228d2322f2164429e46838dfa1bcc5568035153d1a065528d95155918be3838d4a8c570ec44474617aa5e00fa308ca5d161a2aac03c8b008b0f177c576453ba22e00d422a451995324d6c555451787be0e8c286450f89ca568c01e95ba8a1b40ecc24980489d730c4bc9832e898b2b9c2508b168933173c47144558bbe3872227cad50d562b1a213d99b11d5106e8d694550749066e36c8b4882af04cc0ab819a87e7246448e8561022e54e21f4d55d170a0e921ebc31733190e7642a93d8870724dc43b8dea867306bc3e543318d4e645a108cbe111924f4414182112fed0c6647b893a85fb518c5808b0d0d422bda147c517003d08e649a8933079a37aa11ac48b0467555c2ab421d887a10fc1678f2c841b40f441e41e782ce07620f1c9a9141e177c69d86331b7a000426d41ddb0e65f020e9c4df095a14aa049c905005e303c70b407d80320da40bf82f72c1251240fa803f0312077403e802905420a4c14f81cd309a11c4b238165082625ac4b7866501ae01ec00486ef07be20dcbab8f371eda251203ec01905ee0da4b04944903ea07740c48cbf02fe00bc0e980932cae137c256852b03c601f42388165026e035a0f1c8d72bfa23dc073409386d201c404941dd805600b42e681d31112239a084c3690032042412541d98e4a00d439441b7831e3ae2055c035015505fe0fc82eb0495046e27085bf0a55034e35086f301a5046601e803905d6092c61e846681e7002405040938126062472440e79002) (ReplayFast.packedGroup 6 0x2bfc57e8afb15b6226c9b841ff928240a4b9c41d1826604a45e64187832645420a8d9a31659041e6ff8a7c81fb2b242f08ac6818f4db404e40adae6e61d431a8cd1010e293a03ad61915e101960328a8900ea02b448485f110e6041c06380fd006a29fc081ca9518fe29f207ec91121c232ca075d337192902b64378065107e2a4c5448cd5150901d601a886f10ce01940838a91151a2a545498a8914fe352c38091491909019643994db01d621bc43391cf020e01940638a91006a20fc056800d01fa01d460391670de21d2c2e183ad151a246c6a58b2c815b21cca6d80eb0be2508c0a8803f10ce473c083806522522424c2a8a91015600d408181b30159040e43994db01d617c4a118151007e24240818902815b007418980ad19160db41759592815b0c4c1818a8d152a226c0568a7d124629920a8d4db19f903ae01a806510de219c39681070ce2473c088883f03fe03ac5598af715f2074457840eb907e219c43791cf022200d40838065030e07fc39686710bbe19040758ac3165a2c84168860103ca1f7c5bc8a27143a0a3c9d0871302a218dcbda820c851f43d451484d9041b1edcb1540eb8c82177c61180eb15762c7c8a482d10c020832075c6410bbe308c3ef889b17fe352c07588c71192054c15b899f1346286c66e89d70b720b5c19384d11b1e07aa0c3c03500ca21bc4338107239e044441f818703ff2ca45958af5163a2afc48d8919076a1af466e8c7d1d563ed46f8899e830f01940c38af100ca21bc58f81071576473c08882d10c0200d4590914903fe2284106c9a11f6a37c20ffc035164225044a1870f1f69061e032886f10ce00d439681070ce2473c088883f030e2acc57b8af903a32d0444d88c712321804b134187806a21bc08391cf022220fc0c38ac115861f7c44d894112360b4446487bf12860a148a39198830f00d454a889b128600d441f886710de1cb40c391cf02220fe444d87df12820b4430091990f7d061e59696990fbe231c4a093a10f7e250c8a483fb133e190491384d12299040e134803500ca21bc4338107107e244c0fe8a93006a040c205839482070b2c1668a8d15221f7c464889b152902b653e8a611f862a32032c873020e473c4388065015a040c2a88833030e00fc0ff800b000e00d4a6d956b11fa23fc48881bb01421e6454287cd0bbe190426384e51d6218dc3788697165e04a453e8087148e199c3b2851101b1061e0818551015a0194005887329b6041c01a91cf10e221bc433883f01f2061c38c94ed29e223f4ab581d703ea06bcac8820103a22f643d487c90a0e14243b241d1900217543b4876512e619b454994751ee2246c1d68a7d027a0ca40688d6e820702b4032886f10ce00d443994db020e473c43881d1107a40f4106803b0e2a1a640818b2f02521f4c3e595f32ac6131c2ce828f15262a14b9f87690eca25cc33692a5085e01fc06b836514fa2e4c54a420d801600fcc12956a83a309a441e40ad80ca21cca6d91cf0be2508c0568bb303a102b643994db0be2508c48491cf30aa44a4032800b29da20cc01f81ff015a1d3cc1d956b0f9a23fc3cc81ba815b38ac3d080ad0375019643994db020e473c10689090be244a4c2a9423018e003407e80750d36301c92694ed307638ac01f90b933823d0c47f8064818f17c448485530966031a106c87329b6041c2fc800d273a154cb8d86f1041a5cfc28e8c4b1c561f325a7d85915ed1e566b5972a8bf300d443994db020e473c2fc80fd0d2e508c3788719007e2d3c47b87950f9252347584b4f90e6536c2fc9423239e03f434b8719007e00244378107107e2d3c40084e5217200d437880fd15262a1453e85df1236479c1d68eaf03223b1a757cf4130152d3e07e94db0bf21a5c38c803f006a1bc475788ff12223ac43e681f91fb62a1424985df0c822d3c69e4eb1898e458457c8dcb12893abe3e484c70e5345845424107806a2a540838729239e03fc43994db1d621bc47574eb197ae5bea394cead020e473c41f891b01fe0eb45e68035107e3ac40b48d61327a1ca2758c3ad107e0e9c1d288331202358434d4eaf8aa620cc5c28c2507553ab64378a92820f473c07f8107179a21bc602c3ad107e4a6a083d1cf01fe30145c2887310de5d84083800d1ff204e42fc9988820f5d845c685510d3a04bc083802f26ae0032755c5df0c82308a747c4ad33dd39c60ca86670ec939be47992f880b7100c9188a1307966184234846b1d562dbc148802f1cde23dc6228b7b00b60034138934910ea56d2737c3cb18ba39bc49a45ff91de24642ff878a9cdf16042358469026a0a740174e418e5a1bcc72096389cd3570cafe4a099412136a72cc06723e93956323861d967e1872727c3571246546c8e2808f11de23c48e689811c973a1c4d14dc5823a049453d4bb195ca371458e872d0146191457f8035165658e43f286470e5a3344887863911de17ac62c87bd2d9e2cfc5d8814f1b7939266f688772049390601a8afe99cf339c0dd4e35926e1b8c8094e2982d2662a712cb07208a2c3a70ec17b0e79385e19b8ce49bff2a041f68a948d071a0c5504de9aab237b444293409bc71eb45408a9520b231ea6ecc8a32465375e42d91ec94072a445018a8a9ba747dcae992d6953f179c54f4dcbac4a2be26e3ccc10db2619c4134dbfa3ee4b5c73895d29a6b)) (q (ReplayFast.packedGroup 6 0x2e12832c909111221f4aeb50618926188282dc6612655414e005930d0c41413e06b80db0cce007a826c5c911d5412657f927b15e941164b3890d0b5941064b385ac9aab1f946aa503f92c625646be8f070b920bd422895030ed140ee24285a6a0731bc433f5029901a4d6280dc5a3260a1eaa714d99f1c513bf647b85ad8b5a3bf2809c80726b115764b68f9c88f711ec33b90f50aba12042c78fd1894e3f4426d500f86ce4a5a806c4912dc9091ea9286d1048d402e00e8ba2974b04145d24fff8b5e1bd439b4ffd880a20d42a592009ff711dc29e4695a182076434a4ff7900202aa3ccc4db1fa21292243c6f90f310f8e3ba9346857b24144378bf714ba33cc8c08487101e32ba129c2d325220f8c44c825305793f767ee95551c693fae3b8899b132e278c4c18477230620bc44c82569fbb24cc5c389369f9b26244cb89bf130611dc9284bb3971a04ec09b8bb30aa65b927e4c9112ede4d7c1a34fc5823a04840594fc3853e04dc0174fbf8b9612dc2984ddfa5f600f4982463d9bbe18f424987372da243d27ddd81d10de20d43d19305007a626a7dccba7106d3ede0e5802e9f5317cc311861f00ee2d9caad468f8d1e5f0ca924fa3892633ca164c3a308560b243e54f97aca60e8a042c08501022d4a7cac9ff094d3e4e4aa948b12a51fee3fd82d710b6343a0aac08502a92b2656486a515a93a2e5508b0f20862d825d4ce8b08cd1a5e5d494950d2e1a6c2d1803e975304145d44f7d983e2caa7bdc8fb1202187a65ec80919793dce85a841a96af1bcc37e8b569a3f241449b8d1f12693dae382870913453d864048dfa8fc31f84325911e974f6664a4b88e696eb2e145c848cb89661eaa197c65d0de6359c0528a7a81070cbc5438f5f065e2a1c0418a9314c214845468a4714fa232c5308a8d150228fc53f8b7512be373c47b9343070651925bac0791511232e4918a7c865f14845468a7d1502653c5308035020e29f40f09281148d020e5308521151a1f9c53e81e1148e2a04ca78a3f14fe232c5438035152a041c7ac8db31bc616549d4971332264e8c1978c7301061bc45ba8ba71515232e54081e10c9e021c2f386371e72232a290ca4714fa2a04ca785210c9e021c2f3863724824ae426386f1152a24347b083df12b53d86043832f03ae4bc27afca951eb7041c60f452194fa2a04ca78a61150e29f452380870c9e00d454a8f591502041c9319541065e23c4479830903ae0ae46118df30c6e2d444cf84c712fe1f3423a918d0faa2a0c290880115222a2c16d878b24560e727acc93d020e250a6f1c93d151a378c53e4f55913e5f527a8c6d91c213d2e0318902997732ec2ea4b4d969a2a6a7a0c4851fb53cf67e487ca9e7707846ea4f398bce1c2404286349e6f1aac3434f2f859a23a2796c05f00b20372794c7bd05721ee2790d61d12893c7e53980dc9e3b1bcc352891d051a191c2f386351b8a29ec47a86790286012c66e837b2bb923b64b782f711d93c5ea81933a91db17444764f0baa06457a783c5c91dd13c0e4b18dcf9b9e3bf668389528f071e0c29e4ef9900e07ec3e64ef192224782777cc3d0f9902bec3b80ae9dd325944744ee585ea540a76ac96f256e3b5276ec4132b6d3b5601f82ef11c935de1838d769d8f199c9954ec18e224f2275bc40b2efd3ad617a802e9d63341c4ac4eaf8dee35aa0afceaf02be001a757d11d02be042a729c7370e72159c67b48b792d222da715d2a1030537fe47b87cb02e640f26f8c80705ee4d64473896f29491c3638693e0958b06544b78ac49b7f16e44674d999b321f226dbc5a31a55365662f95949adf059471647ed835e073a328c7ed0b6e194437e8c2121ea10e439e83a1114605d44cf839c80d301a4303414182822b023dac8f10f6a0cb267ec19506ca11ba646c81119191c9648787248847322c67e86df1bd6108ca4e8a248847322c67e8deb10d223dc41b92d71b6e097c2114cfd90d24f4cac488f72d9236dc2114cb3a66a3e02655c6cf120e5aac4bb893285ab260416a41418bc21a84302891d0242180c48c856b051a33744dc8679008a03c40a087388b77129c72985ba993307346f54c8b921e36fa38bc6bf0e2d319635e9901277927469e289d119ba100492c89429897494ca0189a0980f0fc46f84bfd91460fbc4a14bd98e064a8439c4b93900637ea343c68724f12d6691195388e4b257c39249fb921a36944038ea913f638a25a3c9671b292d0604c800d2dc913ce33186230bea29ca1adc4ef09e6180a1a8c20100f6240a086c351021908761ad821c87eb19041fa4211804a0842390c64b0e412ca647891cc8faf1dbc3eb4b0182c62ff257ec7eb27e91d3e32a874e95f7002cafc46ef8eee1bba536c65918c913c631e84f0949f0404cd6404d8db201322fbc5f716b11a4e1888caa8beb17cc34940f5968e3b9a03dc5f300f5003607a800c80e301c4006406380c6003202ec05d0019016602c800c80f717d4006405f80be0032020c04100190026004807a82170024085409d80120272003c0070215043e003810e8143001c0504a2794da1aac535444f889e2b224b9ca93283249ea3ccc6a12fcd1d3e2f091308e27178435485630c0517e662f8b6c841700f401c81d90415170e4b38c988a3b01dc36d84b90c411446186897e8a0f023c69e428f96021bcc586420d9606) (q (ReplayFast.packedGroup 6 0x496e42d9415123540861b090209dd323dc7814a7b8de629ea223c4471ff23ba292bc8ff0b59494617a8b9c9e2f174433090911a0e3c5c3b582f5031a3c1c01f524d901612e433085d10df614c40e6801a9ac320fc6b090b512321a7c5b6807b123650941d68bcd3261358633084b91ac2188237dc80b097219842e8950320d21bea923c1e705ce00fa64cd55d21563264c0e46a98a6a1aa433b4ed386d23b4a922d75f1bd548fe17b992291b3119c46c846aa0db1f649c8927317c11bae4b7880d05ee65bc9ac46259ee6188c37586249757073483646eb8afa1bac0978baa93271ae44c9523d8bd62d5273ed5571cf9375e16c8dd6a477010c195521da55e4ae290cc837292e23a28dec18b012e037a3fac4a10fea3c928b5c16d01b50456022811501e142f6673873a8d0b17849e18603123a332c24a8121132e33744c18a110d0941ce1db8fb49c834e5c986482991ea20a4415830b0a7214d41288b729c77128c3548d2e9b271c3459f8b509b03496466e4ce7986e38ea0c1d0bd030532ae01a87cb0f92138426f8ccf01170b140454c6988323d925d8d16b08d52c0e01c841d3255249e7208b0a8d2f04b40af468f98d23602292c90109a2311c41b81d719cd139e56983551551117e56e84e7160d083622f8f9d041a140e6f6892729810836605855d0d1e117c1e5921d0a4a140c483966b107e08345d88ae51dae2c72292c9070be21b3c49080ff237a41cc34b445f8d1e1574605845f151241646c58a8688bf1a3c292801d0aba302c367845f16c620fc5818a9088bf3e74281855d0156459422f8ec89763302c2ae8b030d1d117e1e8845f08b64f52581ca891506416489c468f8a062a52292d2190a0615746058bb124762c3c5748b211b2619142498b0333fe17c4367807716ce1a3c2928caa97632ec4585523b981615745448a83151a41646a187e0a43b157459e521998161f548b28bcaa3af241c8eb41b780ee06da8b2c90710de60743d184bb180220dc85582931bd92d1e49489070db204dc151802f0af615fc30f807b22ca509409b8b471b9e0f5290bc20107be02e290ad0591d65481e7a2803e836f0da40db4f1f8d622de22e3c4e10b8e14ba0f3c01906ce079c0179447095616fc0f997471e3d16fe12482990495079e25a85bf0a6105767b481e703b2057406f511f900a447cadd5205b2da3ac2900c8a116a147e65209482a3ef47dc6ba4db792aa36dc41a51f79c523aa28fac03d007207628f9c90d006a56340ec85a52bfa17ecb5440d98316527c06c51f1980242aa19cc3390f4947bea1286269a9b30046a651ed8de21a647b64d6f82d25222189c3131add470e25c91c32b292b6e56d86f315b928160bd8175140947ae05c8620a3cf55745b151e18832677c62051db83ae37528ecc03d3381475e493985f16cd475654091d198ea29f269acd3514f94736488807b04021f2a8e5c8fd1b4201ea8e3c02900ae0a645ed51c595ce2c3432c8671051e3b6c6cb91b9898e01528a6c99f229946de405906c9e6312e453489249a1b1fdc536879d1a1d26d64da8a948abf01dc09e42ab8fbe0aac44d93a112810aae69687df05562ffc0a98b5111363cc4cbc891b1232049413f855f16f10aae44d88c9055634328d8c89b228e23228d7cb93066d319e01e83631d6e319a8cccc5f2879461e1889187007d295e3278a56a31f049483f5187882e64aa0a8c1512db508c606d80d904620daa5d9c105074a46b42a598a7176600ba860c00b007217c4a9282712182189c8fc85472aba04dcab283dc9c9719fc33d85ed0d4e265a34bc5f10d2d2ca64b0840921e50d5e478835712462ca4725516daf8a18da8b3c5e7150d398e7318af09fc71b846f68c011fc50fce33c86771ad60fca3d7c7af29861e3a8b2c8fd11ee540c4fc802ea2b355942344b5796ae2b2a8abc1690ecd3fbed038fef14e1454e47495bf05f1043e0b0810e9adf0d246b783449c9f192c2688e4ea2a3458455940eb901203aa8a5c0290331369e4b28da68dff00f421686fe96df0afc5b7514198fe2aca55aca0f09b5247e59f8df5123d050655a8ab302822ada57fcaff0d562bd25acc64116b1315e62b8af0822f0e141c68117210d3b1e0ca8ec6830b0614bf4800d027944e63fb8d10911f198c4af888f0db24e3c483861f195246fc1ea51319222376cad350dd920a4372894c4b31dcd29764828a5ca24f241cab85125860e64e288fc80511d60b0c75443239a7a02347558945167e0c8c8a0511b9a862a22080c26d04ca040407b8549005d446601c803b1f2e10aa88bc81126b144560c4949f1705444e22f824b049a07d4a904f818d7a3e02888c90d1e052eb63ef8baca21317247688762a20f172401f46d78dae45f2882c905268543de4af8905148a039a834cc5f20d12cde17b8369166d43ce1e588ff11ee3174878cc891269439e07d802ea1cb23f447b86632b4201dc618500f868a403c1a650e1852e278286ac80d189d4346a088ee6a18b3b9c2558f7aa1630c44aa550af8dee6042851c4ab0c3d3ff643388369fef0a546f542dda28e0b725d2d2890e711a3e7fb8ffd0d1e152c2a89565174a00fa347d3530d1d3fde5c283170aa61a3a032c0651fee425a34ad5250d29428685086b10d5e266a850c91d12320eec42e899aa1270bc4017508b805e540c61950738aa6) (ReplayFast.packedGroup 6 0x25bc922893918e23132080c26b04ca040401f854529de439a393c57b177518a64b68c010c5211a40c990928dff064c74c4695860a483a2fbd149133e07922acc76f066a312a290c6651022491a28bc2f71b69104e683897887d74f4418383288657214c90d88b927ee28dc51e83eb16f2276c19485ab27a207b218bc80f1b29091e4af890f1b9d08de0108180846b126c3c3912511e908c6047832b02a634f2113c6072d2201ba112cc23133e319466e422386d201c406b41b3862e4ab2030c801121a0194af987c933f6558c0fa84df02ca056c209822311f2016403080190365088e48699fb2ac61074209815b02ca20043e484df2be607d449e80650a7638a401a806100322ce41118225096e345c28482312c8e019c038822b0dda00bc3b2805705fa2cc43028b4e844b2434af988010f9267ecab1816502b601940308019098e089c11280df0cce2a1488d9160844f32443d442238032243426f81f51002241448197eb0367035c11882250a121ea2030c90d127a14ec714803500c248a4bb48d3480c3104c20e803500c22a4ca0c927b150d01964008909212e12e441f87a9252a06cc629822310de473c11397e9233201941ef928b121a2dd45a18c1880cb089c11a8801212e06cc11191cf0a42219c438886f09724a54aff89090f5220fc0328971046d089e40090970446219c11342378a2e314c48497e9233204d494582370a1a4d2cbb640659002425c1118867252a01940d98c531212243461399fb044e5db47a4423583664a54484891101ea240a111c1b318a612e440092952b2a19944848463212e20fc11192cb233242d411a82472fd22e14049855928a60e922acc801252a565425c81b31212118c84b82232596466462982472fd208d45bf95ff16ea2a5433290b523da3092123c223044d08d60d984b918a6200484b890908c6088c9659199048e4a54aca8665216a57fc41f8903121a244411397e90469089e0d98801121212e43d484df23de089c3e6424781ea67aa11bc46b046e11b211ac02f16fe024ca7f91ed0ab1088e0d98801252a57fc84b883f10f22224290822311fe24344888235048e3db428b83a50ab329fc78797008a2f04bc0959198848f08d440090970446243494a95ff2b2a244447f81b31112148425c8c530cca24243d48463048e218c8cc87272fd204c413884df0bee43042ac851711b208943e64559a8ea29f452389bd173d08d6400909710f2088c486891111fe222437481b318a612e494a95950cca242423187a9107e0f7c94591992fd2137c7ef82351dde15640b48862846b10b4a778f9e8447200484b81b31112148494a9595097221e43748c530cca57fc48484630f5220fc481933900aa0c0c07a956309c2137c11a97e9170a1a548cc869f026a51fc0eb8223044a1bfc1ef8e29236a3b745f951b596720ca453e46ff88ce2ce453e832d2f2637545404521826e3fe48cc41b390024a54aca86652bfe242425c87a9212e148437488890dfe06c40d781b327de3b247cfcf9f0c4e3fe48da4f9fa16a3f0c1d447ed8de23db4a9288628dff20047cf452190024a54aca86650036242425c84630f52425c8f787ed181e37b431397e9036636c4b5d8801252a565484b87ed181e12e448484631bda189c43788830cca006c8f795ff0f5214841b797e9036629040988fc3216a37b41d486ff2e46155c8f68f34a3df4a54aff84b91002425c0e98fdf0b3662223f6c801252a565433289090972118c3d490970fda3f6c520800b25364b2cc9891eea537200403287cd09c2333a94ac9090972118c40087a911fa317c3f694e0a527193c523528b8d3e1b445f9433d867a542a629c90918a54a260e48803291d4a0e483892082b3059c0ac528180f6187c31184b52fd9036653980d8a4ef2f6481689f6a4eb2f6448f48258d4a19dc29a8824815302a4280482991ea0c34414526d91322d42935c95d28ea2f1e5e38cc0904b1a9470f88251e3949a63528d529e531dbc7d94c478ede311c7949360a4cf2434a3f4d9f83ae367a8fbc90d23ed4986311861f00ee12ecbef509f9bea1cdc48c891d213e159ca9c525f91de4eea92ec88922e53b0e6008f8d0a8a20d25e3d555178d39ae735886911ee20dc1c889349cd721a46db89529a7f1ffc7ec4ba79b4a3aa477c85a5267d2bae48c891d278a0a342b59326945710f40a284428a273a6447191730a2600bc2a285a68b332e9c7fe458b86ba39ac3fc82db0b5618e42c5843d299e110448b8b791a6636ec4e18a1d0b1a16e47618143028e34f4542458b86ba0b6c31c87f90b5639ac2cc90ff234e34cc5bc89171386110c0a28181145628748c8858b056e40842dc4a2b86ba0b6c3fc86390b3234cc48b8443028a16ac87f8b79138639ac0c080a319ba469c22a97690c6618d42c480a7133e0adc69f4639877659e22ccc2bb0ff20d742d582db1cd61664019814f028a054c1f58443122e0ee46dd94bf19ba267451584f509f618e2515c35d05b61fe46fc8fd28b5721642d54599857628ac2cc899f276633722cccaeb0b32165c8b04a2b86ba1fe43558a2b0c32028c6dd885b19ba267c2cc859708aa5da43194ec385b61fe40c0861905724082515ce6b15d61abc358925d0c3236ec48b885b14562de47614619917a163430c891aa4bb0b6c87f8d3316f2245c4e181810885)))) (q (q (ReplayFast.packedGroup 6 0xd454382031e062e445494203a53a057c10a83110832243c1a682032d7e00d45438d0715fd0856487831108320d3401a858b042a243c1888419069a081c664822b082508560af8449121e0c4420c8347069a018c01a80391c6e08545df82c5253a0e8c1d5845b025a0dc4485810b14e647d478187430e925afc59a87e327d21882031c4190622243c01a80630072289c1a68215058a0e8c1d58f4b025a042a513c90f0622018c481815f121e00d401e8419111e4a748fa8f0304ce2a1c03d8a2680c700d4031807f150e4a743788d0725cd0cee224882b151d018e20c8311121e00d41a6806303e664ac5808f4b0676042a115c3110832057c487834719920d340f98c1304564e2c781929d2bc22c0c0ec4c13a3923a4ccbe4b9191aa4ac2031c90f0622018c4814affa5622a4a031c90f062210641a6803500c6081c2c5c1b51d362c041d540638622106401a8a173256018c57f8271074604b42c54aff8832285c18880350052162e2c5810a944f5afc34bca93089f4dd4542415f88320c44487815f069a113c722919f18820b1474989a7144e1a5c1038b910f561224031469782be0c4420c890f069a113c722919f058a09c40168029144e2bfc1888419121e0d3434b938b0ea52c0e2cf88e6944f24242278c4101c60c4420c890f02be0d348cf82c5152600d4543893d0a764a743788d0728c619e22c5cb032539113e1888419121e057c1a6844f036a0b141cc992a889f113c2c583110832243c0af834732ea116c326444f8b16057c227890f062210641a3834d040638dc22d8412889f057c2c583110832243c513938b075604b41d68347152600d458088191d36042c031864d253a116c4bc874316da113a513c58b06221064487815f144e2efc57fccc90825289e2c5831108320eac1d6890f02be0d1c01a8b011d3619348fc845b152600d43d28909089d162e18884190756057c549858b121e3c0c1888419069a289c34b91f52539289e487831108320eac01a8e9b02c6256a34bc90f040e015494e85a52bc200fa2c5c12d1112243c78183ad062210641a3834d006a0d9c66481f307ba162c03d890916fe19bc312458b806a56a20afc419062200d40af86970745057e98084190622243c01a9307253a057c78191f482bf243c188803508324c049838e37058a057c1d28de7075a509c94e86f104ba01fc549893d12f21d0c3a4858b06ce106c9928c130a765da431a458b806a0dc4ba385f5089f2474227904882bf00d4188841926024c1c94e91f5260200d40af812f223a038c1888419260e38dc94e86f11526243c543893d1e061d244b385f5304214ec33c8aff089f289c2c5844ea60f64ac138802902bd4c0620c8311006a4c1c1339300a60f587c74d5301a5f2341c94e52f9a53a01fc977c6f1006a2a1c973cf011ae13a6e1d18e9b07554b968fc87a6a48f491c41b52dd86221064a2c841392aa104c4ad52d79d52104cc1352cd9e02359a902c963240a3c0a965d527163d148600c881106ce00d42e886671a0e46f43b587630a6204d42be85210dd94b1e32b86030c0a01b48ee51c38cca470a5d8cbb108dd32163808c849f4b3e9433d4e4b806a2a1a3cec17b0f3919ee72586a30cf5269e0d889a6a03f407c12b51e5803e479295dc079148d27e656386a1159516062c089f8a56f20d45a585491e2200ba789c61f1e2616042b98834a56b027cb72433b805204b419d52b3b1ea6042958ce1f1511461e01d8039230d4abe583903715e14ab63858d92975737b45d54fdd920e3f72416c9a51422095c921882ca5572264c874e538e6e18cc2c48e52a477219c41b8fad106a5294b00509d808e48ea21dc3e7265e10ec4dd8b7904f64272398c3e70e6231b2953c7f904413e567ca8b50a5470f8c24d9730a537096408b52958c06182447785e500de26c44c48289051a1e42945c48b2bf92f1e4ae8bc68a07241c2818fdca48b24ec41b82651bd939ae4ae8869248a39ac4aa955d079e23dc5de8f4c8f6b1ed431b52819c7223ec1d283a3248f040441a524592ba347473597f88e4f25744ac88e9318e1c9c2e9521b942e293a8f7c2f7100e3b42838cf6320e146d6235846712d62dba88fd2ef022d439e4b5840916532ca44aa50d592c22414860c86f17ee428e6008bbd10693f8e48289611fc6424e48289612bb53e7e41a94a511cd30fe59f9276945b0ff461f49ef851a27bc50d8a2d077a008c090811d10c218242508ba49edb010c4bf4f0f90a230e2170c85105c13ba634f861f05f9118632c85b708c2618a74dc12d000d2c0e0b18b029c5324245c84db392ba3aa26cac9a3061a260a69ac8d52749328e774934298a72424be388032399309e44d8c2109a22da4ba087be9833267c95a850097e7197c6514bbb8056241c33180770c423ea425f4bab80f6428c9404b7f901e2eaa5a7cb490c4128f62e88963223d08f61f0823c8e9b23943a688e6847b0c141d98dd51ece0e140eb823c911f0c447cb86978d2e0eaa22ac5dd111e115251bc36506223f222b7c02d0056198ca8189090eca15bc618935300f5276e1ef8ede91c325bc74d8d4c90ff0bdc86a48638ba2202c47147a98fce58443bb83351b662fac6b6815313ed1b764b787a918021b742e7887f295e1da23d4c96f0f52218c62688db1cc9218e2e7896f29563534470974e8f53) (ReplayFast.packedGroup 6 0x3ecc0568d7f1bba051c1868705252236f2060c3051e51029eabe85e72fca03045518a990a322a5c5248a9b0ede61dc21f84d1015a3ecc6bf8147014e37741f18705061a311c6848fe681835f9406098b915721c14182868e81831dbc47a84eb060a0c946bf8ab0815b33445a6409f8142258c101805300761c6c63185c92dba254c47b88ff015a1d8c3b4809f0182065c33694dd0056189ca8290c3207503064b1871b12a623fc05082032dba318c0c880c1019a3d3c74c8f4d248e153cb72409f8076199c04f8197061e53740e896e50a9e13742d340ad8142080c4b1871b2dba254cccb88ff19461724631803b00a6540c0568139026a04bc09d8bcd021e20d42d3883f29a2325c26e92b4821f172438d89630142080cb6e8ca312a6665ca8180ad026a1dac31d812f11fe04ec1d48bcd02721a7c631803d0076014c01a8a871176153c41996e511c6486404f881101462a1434384c4815b00d437685731e9902864b185ad014225446be80ad021e05049e58f16828302848228a8d0812014c101893d0a7603f2087c5c90ec631c428940fda8ea5132056c0ad014241145468d7d0b92258c2d689510812014c101893d102e238c47581731d3211342288c710ed6540c09c94751ee218ec29d866d209e01fc770988511e902b60508d7d0b92258c2d6895111ae0bdc7838e9910da064c638876b088e540c91f866c8143014c4b18efd0b5a23f492b9045040656dc75886f10ea21c6c38e82ef1b4e11b4050883d106a3d34134883f1ff22a3497b812d015a124cb3740ad927a189c29d80ad06de3b1c27484912dca01fcb9f8634815b0da446b809f09d24032050c9631d6256dc3a88da705de11b438d86f100a63bf42d688fd208a080c01a893d260a028474c886b10663fe497b855521f2189c00582090a760da446b807481430bbc3788963127a4244472970d0ba21d0440b861f06d214ec03ad7e50159014e01a88671ffa20d4029896300ea40a477e80a12b6e168c9828ef48143014c4b180750b5a043c77e8867106a218c8378951207e5cea03ac05312c6219c41a8ffd006a58042e4930500ea6264683803f12a6107447b906e80eb014c4b188671ffa58042e48835006a173ca14855510c608ac101853312aa48144ac8eb111ee108c378874704be1d0c95b880d127a14ec01a8a872e7e19dc8478cd100e9014e43388350a6600d4543893d00a639ac05088f701f90286029810f0142028c7358ffd04d6219ca048f01106a14cc01a8a871176050420e803f0a9e166cb00894d2eda177403d82fd0cee0a3c3438f788283014c7fe8867281220d4080814121d21eac40689308283014c08780a11cd63ff44339409106a040401a8a8716964c142b88b852f66168c4ad83a500e2609c47e83ad2dca01fc0a0891d259a2c320a0c0531cd63c0401a8a8705fa08542f38d710de62b6c6bf8b06821f3ff44339409106a040401a840912ca40a4adb8b971262406a050c0531cd63c0443388350a661e0401a8a87127a207445d80a10a760bf433b828f1ef22d5c57586028143028447f88fd11ee219c0298e6b006a3eb491d866f129a1892050c86700a65024ccb8e6b106a043c0508fad00f619bc95b976c8143219c41a80531cd6043c7fe9409020209ac01a86e50142256c20e8391073600fc0ce89030a9e151402c813d2f6502860298e6b006a0bf449e853b10ce20d429980a1150d043e2998035150e24f407ec9090a760bf497a80a18de219da029c0350282028402988f7121224144ad895305fa0f7c4b2977880a702847808867106a3ff401a8a870e86202c3ff8053249e179c88d80ac80a7219c41a80351ffa03f497d87ab260a00ec3a1880b2e7615c45a5880d0ffe02840a08533049e2a1cb70819d00a6243c773895b18c20f7c2ee807b0c1a182c8e28263021e00bc2c5813d04ce1bcc1d6867507122ada029d08f00a619142d840fd90ce20d401a8ffd0e86202ca5280a10cde05042998a87007a0b1c10582bf21224c144ad872711fa18447898ee904ce03f23a1c8670f49028643388351ffa00d4050880b0e861e963d28ddf21d11d0e0a0940c8143219c41a8ffd294a028447382bf25f61e9c3d289092e7502864338835294a05047fe880d003e1d0cadb8965249e424476e91732d2a254c47492fb04de23dc22887ab0142037cb9d861501ad1d0e4338835045652942998ffd2c02257488d858b9e0200d454391ff006a2a1c2f38edb0d4a2c1c6688adc84cf1bcc82f414190ce20d42998ffd006a1bc42d191f503b24c1497d81690f4e33cc3d58b971016242407ec035150e0bf47e381410cee178407e8c1115ed08ae48680550ffe39f210ac8671f59080e4b1876080c72a4c031815f042a5afc101841900c608544878412840700d454392b11a0e420a031ce37006a080c20c803d111e4a748fa89670e921d0c162826702be018c487890b0b1618843f19747090a42e41158a928fc7057c031890b1c6e00d41018419007a223c94e91f50e921d0c48782c512ce162c3108493284e00e410a96bf0622519c8f083711dc612fc3f1822b25962c5a3f1c8093331162e18880b91ee508ae0af8063121638dc01a8203083200f4447929d23ea1d243a182c5042a5afc188890f08922cd448d83ad151647843c580b920c10856101890f1e064be2101c15f121e)) (q (ReplayFast.packedGroup 6 0x9de7ba8b39069e459c01a8a95136a327c4a242699bf201fc1a1950107be459c6148d3884cf2a2488d8f751672075c0fd8a8d04ce2a0c3f284d10681099e7ba8b3903f62a34540835f148e446c0538a9104ce352c54a4267806a459c5438b39121e3dd40fd8a8106be291c0538b451522006454681d715123c041a78b771ace2a3c03f8263068e108487d8665150a1a849168e5914f5098e01a88fb06060c440cb8a9311ea50c44078fba84bf2ce41af8a47012e0d3cae383431672105c4da423d8d3a2a1a0aec7e509a2426483e88af11623e2a061c95d04bd029e59c8f7510220b9c00c8a8d069e030c11e80a7237a17447628969007e16944718fd928261d8c4348cb0814f0d3c59c8f7501862a3411e8263152a00644088a891e02350c0ae8129014e2a2cb8e8a8f10d2099c542890704d204bc298803b095643eca04974684d316a42e692eb2aba3402133c5fd268a43d431e8a87098e1a7c9ce944e814f029c265426390220b9c00c890f12ba374c0ae825f84ee5e1211ecf7500322044333866515122a1411e8a95006a034c543423d8cce446c2658665150a199c544911b0c762ce47ba881105ce0d3c11e80a715164d145438d3b00fe0c444348ecf007e105c0828bb3068e64bcc7440a790d200644088905303a029c6d781c9095a55743a99747127601c409a80d6847b24f43338129a23626d2061ca81152602ac0298a950186199c33281291511030e0558053152a2a040618a7f047a0f9c7f841299a9e2a12061c0ab00a62a545408a931eea0064408834f02522a24780815d1a86353c6148a85086e1ce40ad80c3150d04a60558053152a2ce47ba881105ce00641a791bd0ba23b1401f941309ba16842d2812917ae0f7c7968c1f2f222a1a11ec0ab006a2ce47ba881105ce00641a789b50de2446c8de85d11d8a00fc29884dd0b423984bc19715098508260fd80f5197a16fc94f8e0882532ce4773834f1eca5d1c06e8a73190502ae09480aa840b54d44a040ab81562a1c5448a8f15262a3459c82051c7a2a52102c063032d04a60559167150e2a34547877715020d7c5238f75041e2ce418e82092a6a519445488a700c629fc1028a830c961f9426888f506161ef4668870926c102ae5478a93151a00d40558129152908265408a93151a3dd459c8a871d662a540319419041108ae54282159f5a2a0a104c35f148e3acc54a8a8f1aaa2a0c675820590220b9c4b1852082532a4423282aa81572a3c5408a9306be291c5468f75069e00d454a9535040a02ac6aa8a82815702ac00c8ec50ba2199c9b285310e2a1684249941329b61a643b28129005e12dc46a966e840b5c7454441d59f5a12e4332890918be3c4444440c58fbe1eea060c8e711c60bbc4ba40a7920a43a204fd3e3167e267a029c0a70182027c0298035150e2a4c9588a8b151250c4062415b842a2a4a066c6451505029e10480cd106a07548aa92f1241a5024486820b100e081494e81d70faa0dcc29980c1013e029c0298035150e3c040ad8b0d162e0a3c5738a790bce0d7433b867f25864bbc7f086a70292419c82e80f083ab0334104920d281220d448680a7085e030401a8b89100a3d1c0ea84df2d8e53cc7718e7a82b7027c06682092812491c9068835121a00d4543820b100e4554978820518820eb40ad42158d4a2a22105ce7d0f910826060809f014e10bc101ca93032f00d4543941902b72fec54440cd813e20fc01a8a872562030454940a7814e03064ae886901823474851895d01824f4c04f8e6b02766022060c86912ba027c47b8db71769029e060815b013e014c56680a7006a2b2456a8373150e3c045ab80cc82b70304053837300a6027c01a8a8708123c04adb86f11526065c54540cd9c3e37d40ad891c818b217478e40c1813e2a22053c053013e00d454380a7249e03140668b0715422c140608ab6819b029c04f8f0100a600d454380cd15822ae437981979c3e37d45fd815b90ba54e2066c035150e179c062924f00a600d4543815b0de603320adcb1f155636b458b40cd806a2a1c352867924be2fec1bd88f4818b259404f890d018a2e2cac681d8814f027c01a8acb15925b5456a409f80a600d4543820312c602840ad809f240a3aa40cb80a7155e2b340608a98814f014c10189630142056c04f92051d52065c75880cd15822aac1f08355014e3cec2e88c8d14f10336029820312c602840ad809f240a3aa40cb881d019a080c53e40cd92c63ac41538035150e24f445d8355047a2ae42f3876f0fb203342e88c8d14ca07846a4908d1bba165c45a819da14228ea0cbc9631d622c7c5528acf15760d5411e415b8142258c6518422813f027c0ad91111519056e04f80a112c6080c6528141159e00d4543809f12c602841018ca50282179c55d8aa5060a014c5888b1f07be0ecc1aa81971a0e00fc09f815b033a246cc89885f10ba23d40e8c7730eea0aa20ceca57192e62920cbc09f12c602841018ca502822aec58f83b3013e2c7c62a96c8828300d46ba81691a0e30f416392f1107a122c667409f80a6080c04f96c7006a2a1c2f380fc825f204478d410f902200643339364814f00d45438b39014e61dc08785e70199043e478876f15be192c5f3868e819b02b45a68ab0815b192c268916c814f029c0518aa31532146454f8b3b152e2a6c3b7843f09a2) (q (ReplayFast.packedGroup 6 0x10462f3872d223618ec542866b0d42237c910860326421c4c051907b1f9d0d5e7258b4501de2a04548825106ae29843968f012236365c26385290b5251846dd91a70e6e488441f946502b63cc454243578e5a392c40790ef0a6215e483480d31509094624984b929962a12115c08d12fd078654486530cb208aa077c25114fa0784544842f1c963c0488d80791ace0d5c54880ef1526056c70f8df5123a0a3486d435784a229f40f08a891e02392c6b3808d00f2179c88d8053151e0d5c6bb8a931816439c5428a7f28ea1a8468d90cd1fda3eba207ca9306af2a2488d882484a30784128924f152107862e1835703c211ec204c9bd158a3dc21abc357137a11ea1abc4111a0e35f44b3819503c217243b48447247e3dc423d41e1952207841ab8e4b0bce11ec2078d07137a29f42048d7d28ea120454188f50ef21c82240c5c50cce437a23dc48114fa259c725847b0d1e0c0ca3a911108122a348a185d11d62256484886f1191249047638a468d1f392c0298a8f0bce2fbc1ab44819c9629f454881e107be10246be94750b0a1a3c1ab447b94fa392c2f3847b158a291c77686f12b6d11ee725805305ee259c2048d7d28ea17247d988eb101a36e2207cf7112ce104417588b684a32a242178e4b1e02446c2f380ef1526056c33b8d971bea387c72e891d1ffe11f42b095390a7a28447d340ef9c9603bc3c08a2f21263f8c1288a890d3e2a146b485e10ca61bc430184790c0a354c86a8a8f08f619dc33c80470a72038c7cd8a13061629fa077c40f12c212040778b2928e912064b0864c881f392c498840f090124c672580ef0903232c4b08e4b1f3a3aa4542943117bd09460778251151225844829093090211ec8608a8e89030c0ca3a83cb21e111ee7258fe3150a178432990930d3e181430188f517de2a3404d86f11aa641ec23d40ef84a225847258c91082210246be8a7f28ea03bc7f18a850bc212045478bef151a47cc04d448192c23b0c5fb40ef9c962a244b0893d151624c47c78f9d0d3e2cc429d911b0cf219dc6a98e7711ea03bc24049319c96232e6dc8fb284a322ec53e8e4b03c228bc8228c910812368ca188a8b151a44fc53f9475151e5abca328fed11ea20ac5bb8be11c7e17bc12894c5298507864b381e1119625620f0c96712b229847b88a7d1a0e07841abd04515190786b5681e112462a3c44e904132da29fc91c8efb011e0d5a465ca7d1a0e392c2f386f105d624c41b488ca9263341c20889671c96179c378846f032a232e7768a46916f0d3c8fe89bc904b179c41248b5a8325b8a449cc3d28fd223e100950a908723242b388cc8fd3064436587648d33198c2f886988fc71c4479042e38d8a521a0e8c8ef03a10b7616e82e28423008410845998ffe16623a1c743224d1d0637e8e548c870b1c3a042fb88060bea0aac17102a901a632180688d3b00a434e4699920e1a623f0d409248d1eee4ae8ba68557210c15545a7b3f6169a395c02932c519c6338872a8ddb19c437646e78ce21b9a003c671000d042e338810a8bf719c42fd45558ce21552391c6710e451a6e34d8a868f5f60cc54347a5adfa2a1a3ccd4e7150d15362a68a868d9b1b3454346d18da22a1a36ac6d5150d1a2e3458a8681f303e454340ff81fe2a1a082c105150d1a363468a868d131a2454346cf8d9e2a1a2a3c547150d1b4e3698a868e331c6454347158e2a2a1a365c6cb150d1b263648a868d8f1b1c54346c58d8a2a1a2a8c551150d150e2a18a868aa7154c543454b8a962a1a3a9cb8d150d17c62f88a8683a323c40e847478ede1eba309c6132ef9166643385988e872d1c9c7445b88b6444a3a0c96313f50bee1b282fa8e4f2cccca2471fa70e345238ec90724c11c5e1da90728c9b103c32641e78cca079a0aac70902a91c161b998468dcb25bc82646a9900a44c22f2c9071f5101a62f28068830f00ac0c3435192220d4232bc6570e2d1a7609d8ce28d3325a46e34687920a5f7a31eca572e6d1896330908a8b7720343a944558ac616ea01ac03508a9185e2f086a88c231ff4810460d86c22fca305c90d195517ce7738b408b8f11d43cc45bf8ffa45d22d8cc1d223116b644d87e08b4f2e4c734405b8622016a2cdc9052ed5162e4b68d9c8ae7242461841dd901e077203ec80900f9102e20594928a43241c5d54061871e018228ec95d1a7d146675b8a36836f19940db4513900a171a275c8fd0f9513a61888f96899724347c944c5920e4bfa261c6650a3911464008e8e889b241c71a4437920a37a2211c91129190e3e404838e8843203cc3941d39002074a20ec66311250ece3508dcc873717cc38f4391805a277a061cd6901850dee4828d7286832424465410184da0402192c9050fd102be27680ae85fb241c45b42e79c9201ea163c95d19150aa60298a94851f24145314269890a345a133c4ad2315098e00c8667237a07ec00c828e84130064404820884bf1a6454340a79eea2ce41a78a8106be291c88d826704be09a4541801904c62a541478a8d014e352c548428f90120824cad861684c709a45418f7516720d3c1318a8d01ea20241c78e0884c700d48b38b39121e3dd41348a8304ce446c780834f0f5a18d403f83490606098c5f78a8e84d3099c544865916720d3c88d8269151a09de7ba8b39069e09dc3198635098e01fc1a18ef12b15) (ReplayFast.packedGroup 6 0x69c0748a7f178e38dc542823514f903a67258373061a51d44c182c708ea2a2478092c88187392c425884d10422de40898a7f28ea03a481c80c282272de445d80ef1502328c5e38a891e022a14801817b174903b654680b315161f640558a8f1c962fbc04480ef1502014445d81472862584c62481ab01da212c426811314fe328c5e38a891e02446c5429321244213649bc4113951a02cc54587d91c960dcc186947501860b1c3788a89219a50fc5b940ed83563c943c686ef105611d4158827d16a2272c4bf830d04ad022605980ab1c9603bc54080510226328c5e38a891e02121c5424051951e2a3454587d928622a44a32994b2c262dc40d18c030422460c5ea86ef1a66070c29c89c9133a26944cf897b03d6095c07683e50bde0c2484e808900a102ae0a38a83151e2a340598a8b0fb250c40778a81014e2ce40558f7506be04ec4af82c7148e2a44a32994b0cce006401a816f150a0d6c32087b92d22389c57e416f920e3d420a3c0ef01662a2c0b780cd028e2a3405994311c9619147d98a89058e51d20b7ce4b151a02cc54587d92862051c0b7806314fa179c056416f9c9624f46518bc715122a1429d86a11a61051e5478a8d15161f6454894653296231c6ab84ef171d04ee0778b390156091c053411381de02cc54580cd150229fc1f28e4b01da2a3c06783ad075e0ec408988f30bc217bc1c68a8504aa4e3c6628a890df219ea089c0ef150229fc1d883af01662a2c0668e4b151e50c45468bef07c651d41868379121e3314418867f28ca1bc45da40cf87ca03b41c48387087a10fc13d825511e60c340b78147198a19fa066ca8f22b62a4a059ca8d01de2a047258781016622ec0298a8f019e29fc066872d02262a4c055941902762a140af8a830fca247435786b1274a214418d8b79140227a450e8203148e197c16f85bd1d120c9400882bd13410c963bb92912c1d0b7e3bb88a7099d080e4f489c30e5a03bc54080a304064ff40c08031057b0b7c51542038fca1ddc72596110bce13445b4864b114e18cc3848b5082bf057c26188891f59057e92686fb10fa46da09dc0ef1526506493d8e4a8227033453f80ef15020b1c482837b064a29f46f286df147e16ec53040cd81de2a24725811310f20dec1928de5027600bc373829f236e0332089c0ef0405033e54680b300a62a3c3bb81131526057c0678a7d107e213c42882bd150a014c089815f14fa2a3c3bb8e4b1f5a179c54187e501590af61b98e4b0bc21aac3208cdb277a18141848307316a3f32129c6ab0bc22a240f088df251e35dc30193c51f99044e45d8781194621e41928bc71512078434f8a852236458426c84d1277a135c22a8736819f392c0598a8d1526033c3f387e514c22a0c48c8a930d3e1aac0ad85f91509033e029815f14fa2a4c54787771c96246434f86ab02b62a1478188fd16da179c0568a8281672a340778a8115222d141ab825315260af453f80b3151e057c23287771e322eb453e891907760ee42b2899b10564aac71f80ce8167094c549835701662a240778a8115222d14546841114fa12040898a848903392ca1f89230e42298454183178cc20c5a208c2bd14fe094c077890f25b90af61298a9301de392cbbb82bd24f62a1215ec2531526392c5a280ef150202cc5448a912eee3c645478c110d621abc54686011336278c9d2883f06ae179c15e8a8326fe13445b486751b1e23c4c3e42bd8cc2104441b425386ae02cc5448a91168a2a34725895f051e29fc15e8a8f04a620fc60781110bce1ddc414435b8eee392c53f8a850bc220a2129ca89057a2a3c725895f051e29fc68f83ad120a03bc54091271a4e4ba4542829f0d3e1784af3831d04a63dd49de8c6b09262a0c40787a684a717841298bef06160c345bb8d5706b607ac4ea897f0a72135433b867d029a4d821adc2db234e210c515858906b6453215ec95f1a3e0a3c53f890501de2a0443787251f96349c53e829f147e0af4530435781662a24a32835712be24144378d271f7a2fda1abca9306ae1bc45488a8d113e22740778a811c961c245a8848114fe4a7459c85c31232246c35786b107722de22e1c8bf10b621645bc83bb0c722472240d8130c0230442b68f1e88f71aac2f093ba86af0d5ca3280b3151203bc725847b0cce19845238a8523d229f4487872525ba25ca23dc35728ca02cc54480ef1c9611ec41f886f1d5a473c9ba8a85098635841ca447b9c96179c41a88370a661044542847b120a2a4c355867688f719047258447092634bc34f86ab25d22a4a223c7a30f56203c5204411921212e418b8ef486af2a34541937f1c9502ce5468e4b01660332198c79d0e7d09462db873d1fc21e72059c0ef0e5a029c5408a91168a2a347258357001e02cc1288a6105b63c0488d85e7043e4a9c6cb8d6703be1edc8d38d330516394c50a86a7029e3d8a128ce4b04a203bc3968a810032203c5238f1502fa1cb488d8d972da21cf2059c357001e392c0778a810e5a029c31d83310032291c0be80b300ce19ac53d869f23310d5e72580ef150209441ab8331101e18ec396911b1b2e034c2638a850a5619942d48ced148d0cc65a280ef15022a4439680a70c7613b43c08a8d1c96298416d911b1b2e359c5f384d708221994523817d1a8e290c79c8d410662020439e90bb1ab63f9c35294152491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc70e804e81131bcc72540479a86011c54880891c9600cc54786590e5a1cdc2d4840f00a2011c5488e4b0066001428e88ca81131cb4725869f02b61a8468c89071509011e0198a8f0cb203bc5408e4b0fee16dc3798fe11aa629b470e86a102ea05f40278841108e011c5bc8027112e263c50395e300263a22027cd0d112e44e2023c847108a05ec5028b7924d900ce6a180ef0e5a014c01989791502029c5488051103a1eb47258d530d422a1448386590fee29b40ba8d530d3e16dc70e8e4b1fc224f46cb84cd074264949fb82bb271900ce32c80ef15021cb40298a910fee01444868e4b1aea446c6db90d91b2e3f8441f83a0800b1cb402880ef1c9602245488005152625e40198a8324d21bc46ba403381de1cb40448a911c9600140ad8a931ab22a2c4bc8051100247da002c03311e603bc54080510f5a392c0278a8b0156001454288df0ca61a84301849b008e01be350865311be1cb488d9161065e4c8426d806f1366283a002c0ab00a21cb400288f306061eb47258db100f63c0488d8d671b2e068402584c71f0a32d433f947501c650245c38bcc815702240278da3151601440778a810e5a029c54880330606392c32c83b30b6e2a146d8807b2236359c0d08251221e03b4025897b01d20aec466404f80a202240028a91060624347258905176e21bc62d8835009e2a0c2db9221150a01ec8aa98be809f23cc39680b2800b2a3c0448a91006623cc077872d014e01443d68a811c960014482804f107e21144238d4301562a0c059c06501ce3c046708a8481571fdc32c85b71aa61a7c353893b16f20eb41288a2b073e2332027c089152200cc47980ef15020144725804f01562a1446f86530c0602cc6a186168167124c48287810e5a0334541880108c6024c088911b008e23cc6a0867700de14e44d889ed094d02ae028808915221cb40328a832236354a027c05101122a44019872d01de2a0472586a30d4e1a8454280651506446c6864005951e2a444788a8b1b465abc5c7878d2556001435186a70d42013c417867301da171c6cb404f834e09f45bc8cdd2fee2d444d282db04ae0de45154005a55623c43c681a7171e23cc00280b313462d4450089cb009e02ac0678677105e60bc12b404f91e6013c0238e6f0cfa033e29a919d019b19642db833130c502ce47988f10e5a05d437c8cf50e7619e40a3814b142900165c7830d015602cc29c8535130600144d18a07019e118425240b391e623c441783810cf902ae329849b090e2d4a044c8f301de2a040288e4b00a62a3c0448a8511be194c3508047090e02ac6d286f11a8219dc33c93210e6e01bc29c85a9135614744dc897b15160f8c07840ab9c96022454286a101de2a043968053151e23c45498e1f1822065c5c8883f109e2144031825314f902263968053151e392c20780ef1502014439680a70066392c4ae8bc724d63aa46608a7f063a1eec1ef83ad061a3c04530843d2606408c6b382cf1b7900ce479872d00a2392c2c286f500662a440298a8f0a6e19dc0ad86a112ba2a14754933f24d500ce044805100662a2c72586a1150a019454184cd1b2d02260198a8b1c961bd447980511aa619dc541858f00ca1ca2019c5af1c961bd447988f101de2a043f5803316e2233c6dd88c7034e0b642c98677266a04ea019ce4b0f0222ec37a803311e620fcca5885510ae20d429986770cfe1a9c027839d137203c41858fa509a6365a028ca8d01662a2c3ec805100a62a44044889d02263122044c0cd11e60c0c0618a8900a2014c54880b3151603bc54080ab0112245440e8a8d0fb250c472581a304062dc4601878b119e124c2d48563042211042218cf507be0dd41d68a7f24923a5c1d183a502221a9c090802f02022d9c73785830dc22a12108c56302ea1cd43998b510cee274c7fd4203834603340618a8900a2014c54880b3151603bc54080ab0112245454687d92862392c42a8857040605ec5bc899b13ea05d40bd88f316a23d54bee88cd07861cd439992fc840701440298a9101662a2c42b8855107e033418180c3151203bc54080ab01122454725844108860f7c1ba83ad14fe49249408e970d4e048449d8e6f1bda2a120d1c0cd01862a240288053152202cc54580ef15022a343ec94311c960b6416982db028e215445f88c50f3a584c62481ab0346268c9b089cd06122d5423a87468347030c5448e4b0df23c0439e414785b60b4c16c8a8916e21e2c0d381c31392267c0ba86f91e0211e439c813b8d4e5fda074d22b01d103b62db865914da094470e817501d9044e26c8a8c819b02cca1880cc81db267c074c39d1a1d030e059808928621c940619475019b23d42f38e4a818702244af80510706324474a98f91a0d02ae04480ef16721c94053408981662a2c028805315222a4c42980ef15022a343ec94311c9635645b886a50d561abc358878b12361f5c1dc8cdd132e000c24b80890bda25ec47a804b1afd02260598a8b00a2014c5488a9310a650c45b88e4b034e3eca001c997140252fc25280032fed014654680b315161f640778a811c962a3c0a38a83015601440448a93019a235448c869f0d56056c5428f031e56198447b88fd2309022672585e701122a340598a8b0fb202ac72580ef150201444ae8147151e50c45f780ed114e22a45a8899f1346286c0618f250f1a) (ReplayFast.packedGroup 6 0x1abc3588ceb1b7650641dc861900c6265c66e8a7d224a023c8d2403380620144001800b000a2a24486895f0e4a373c75495f1311a3244019404f9502298416d87f92b662a4a018c035152201440018473000a2a2448680ef1502392c01887d32e8a169c0eb81fb1a0e2a2c59c8a7d2452013c54989190d5e1ac448d841307720f7c4cb9125065100c601a8a9100a2000c0028a89121a03bc54084e300c2257c54980311bf61f2c59c8a7d03f2544c53f96c7082500c6001805109be2a0c325820f006a2a440778a8110061f1c54580312bea0d3c59c942714fd0186001805109be2a0c325820f006a2a44077806110061f1c545804f00622ce413b806f1d1901860028a8900a224346e78003091a37ec2658dc8806b01440028a89121a03bc5408f0312c629fc01a876124de2ce48ed8a7c806b0014544896300a2000c005890d006a1ffc02a84cb1e8100ce481848d0fa5000e028890d000a2a240018a911e0629fc4b180ef150200cc51e88050ba2190c3b088eb15262ce453e82cd1ecd00ce0028a8900062a444b18051121a03bc01980350ffe143c02a403580a224340028a891e0629fc02980ef150236e469a8a93058e00d2019c051121a0014544800315223c0c53f896300a603bc54086430ec22a4c59c8a7d28ea0f8469a8c8124cd000e028890d01de2a0472588bb00062a2c019880301122a4c0308a830166192c0558b930b4e57cc1ef8c91167229f40eb81f5299e0ca45a1830716ea01ec54286ab0d0a49e2059c8bb01de000c545803301122a4c02888031c965e5c67586ab28322a145c291cb1c510186028880301de0184055c90d266e4b5a044c051121a000c54580331006310c0778051121a00145448003151600cc401895f051e2a0453f8b3914fa31e46ea4033806620fc077800315162a0445d8005151201444868e4b011201944008a8501562a4c23294c90c164b7453f40ab900243da044c033107e000c545800515120224482895f1a3e449c9748d27195e0a7c3d5408981de2a045308033107e01440018a8b117600145448e4b1526119441a8837148202242aa85710f5624246488a85304e1bc423d40899176243438d895b0b420f7c9788fd501164b74a0c403380062a2c01980ef1502298416d87f91eea00145448051121a392c6998dbb0b1a16cc0448a931232246c35586b128320ee4542899b170a38a44e785dd00f6192c0d081c5044240cc27a89a10e1218ca044c95f1a3e0eb46a8403394c21fe4077805115020014544890d1c962a0c0328801150a17846998dbb0b1a1f2406784c7245219048dd400381de2a040028a8900a224343c087eb009e000c04480cd14c25a946dd858d0156070405980cf12be00cc6e78db90e4a00d60028a8901de020c01a91aa819f468c54940b38b1a298427b84fb295a12a405940cd8006013c10780cd14fa18ec027878111760014544805101de2a0472585e70c9619045418a85019e2a4c4af80330db21d0c5a7816e819f1fac6ac891b0d5e1ac41dc80271336281c4e78e0d03863bac3ba88f4819b01444868ee703f601bc1a28367252501be0028a8900a224340778a81083201ba044c05101de0d3c59c8f751dce38241c78eca8007013c0778a81000a2a24028890d00060d3c59c8f751dce07ec704942700df4cfc53f95c9282d000e0378003006101be037804f8f0222ec0028a8900a2652c429804e80df00c40448e4b0bce03bc54087eb000a2a24028890d1c0e0b546dd93d1057202cc54794ad1f62158c066806f152503367258a8f0f0203bc54088bb122a356445a95f50d62018c7f5830914f902ce0028a8900a21eb40778a811c9624f440e80331172067454940ab81de2a043f58dbb05b61e040028a8900a21e343c982211b7213e401994bf152502260778a810fd61e040028a8900a2215c0e0878d1b724ecc027c033152500c672585e701de2a043f58781117600145448051121a00c4547994b171e34a47d882d52556069c02781c31e1e49cc54983df25a5013e2f389c9139a267c7b58635262a05e2018ce4b0bce03bc54087eb000a2a2402887ad127a20740198a931ab24eccafa885321421abc3588a7f05aa28ec0138b79143200c445c8b5122d21c248d18635221e052486440318fd603bc540800515120a9c0188d071f0e4a7453e40039c96179c0778a810fd6001454480510f5a24f416d92c30fde087c0278089103a00cc54980031ab2214c2d5839511e21ac446482d525be0cac0208c6914f9022672585e701de2a043c08005151201444868a8f1b723ec4001806f92be1c946e79474809f03bc5408005151201444868e4b0ee6000c0198a8f171e4c5437892288007179c3f58a931ab2214c2d586ab0d620b546dd878b09f2000a019c90d12be57240a08ea8800b01443d680ef1502392c39680a7000a00cc541804f151601bc3ea880510122a445308d431e02179c6cb84c725e2075c96187ef037e48446cb85e7011238746dd91a7073a260450440899b2e359c2d785b509b6282c4bf8b790086419c0bd86a71b8a049a037c051121a3664725404f80a200cc54180ef0e5a2a043d68e4b00ca2a1478085e111be1a843018d430e6e365c83d93150b1201ba023c01901a500ce023883f1c9600cc5478659000a03bc5408e1f152602247f0804f152221e4465404f8cb2)) (q (ReplayFast.packedGroup 6 0x17143338eb91ed239ca240c7f712360b4424388c888eb2a1453e8b391ee22a245178a93137a065454a84531522083c217881d112a64c423a8481005e65742ad85c11ce22a0c3fb8ccb0d7e39b4ad984879d7a0a1472d4481952a22547b88b39069e0bc41518da888f323e457d875288eb1bc4696446387a63b4a229cf71101a222443d845308c63dc459c82f70dca2a22231cf7116720bdc4de8b39031e2a5453e834f08c330a463f83df14fe559423344558cb22a34b8987e51326246ccbc97991d0a09fc83a4453907e018a060c03f101a087c06086e90ba5112e07f94a688330dd43a984138aa2104638a9486881f0f1c1e48572880b0f7c2db86590fe210bc1f28d5314da05b408f814508ce0b3446788cd10ae2154451907087cb1c0c380893f119a48cc8a38e0f05b90f8637b86a524e90f662a59486878725bc60083d30796313489e85cf085a56fcbae88e08767487c7419149217d0ec61e980928743154441a42c590220bdc28a41898cce065400c81f509be44549b5413f92da37ac3b640098cce0064738852f0a5204e430d880f001232b206ec9bd1ee22ce420496a311ba35bc59b4059937a3dc439680a7085e028c5488a850c8e035c541801921ea131c6968a8f0e8201642ef889b1302228c06e813f1d06112c5528a97101203ac29588f711fa124c9de8aab07961a7c350892121560f640a1c0ff0d35037687a8d3b0bbe078c4d1808d135e2834c96822681af4c8c37e86470fee16dc86c8a6d184234ec0a18f891bb242fa02cca851ee226f439680a7069e16a4a3080dd007606242eb85d9005615e400c82c502ce058c06b940100120164910869a858b2a144de8647058a586c1d840dd8e5a51842d48a85152226f41a783a101ba167c1d986691506176c2bc92211c96097c54a8e470dfa45ac53643b381ba167c54285a90e5a51841d08f71137a191c00c82c5950a0d3c9108e4b152a1bf4975873d0d3e05b4b5e825e81bb2a142d4872d28c20e847b889bd014e0d3c2eb85d9007e0764016857900320bac16293d50a46037472383b1a442097a162c72d014e3dc401f82eb137a176400c85d70aee15e40ec988928c22a441a7880f049630f41628839151e3dc440787a311ee23e44ad94871cce2a521d0c64700fe350c69d43958bce191c7598b3f1d824d3c4c08bf0871f0e3c62f80650fa200ccb96438f80ca0e3c62f8003072a466485a8a95066e60443788eb3294d0e56001839515220e8459683950d8a01941d0862f163d0e560328003097224241ca43a18d3e540c6668b7e872b0e545bf8a950fda60421cac69f107e2a5448c879a871f203c032801923850e36bd883a4860312dc2e585830a66151c77f82cb86220eac08287a5007e2f740fe830105950e2648882012a9a002c77399912f8e17ec364825f12760e64aae81bb0b8246221c1d7c7091224ac25e42218d92088217cc7a5294d0b062e888e911c60a6c40882f8819f25a42e888e912d21744adf82ed058217444b480cf126623dc1a6834506e202fc6c8438191f22fa2161c2c30e990dee3ff8911259e0154cb5826911cd0de601e85c911d2238c14d880705f10a6601e803b12221ffcab180551726239c27182f90532471c3d38909195d0dd636386cb005d0d6e00e8ba3005d0d5e0fd92d8869325bc2e48c7121510cc64b7887e86571b1c3658eb506550cbe18d803e865725bc472432592de1c640c68b988637172438a876885ff041438c82df874a2404a5342cf86de11aa163c7ff0f990a4614882e908550af6199803e857317446c342b1901a25bc17b818d189e2e7213dc48b21d5095681794a684a7124c6bd425196ca1f320bacb85007e66acccc8174848f23d440f8940846b12b40498223831e088a110c753290d087e401933903f20bb43e688e711ee09a43d14211901a2392101c2f300ad071648480650dd21ffc0d181c52aca405c101840516ca1f34ad18def08a6238a101c7ff03462e1448490171cfe068c5c291f8838b559480b87ff080624448ec8339134e0e9c07d99c1005e01542ce91c6835f0acc80f41a3921212cc3d1419d9006650a0cbc5f12f8d048636a812082f701ecab0800b035e07241b8804e82f3242421b89770ffe4734be341758f4a0eaa0b7c5670ada4baa0a5c847108a33720a4cc23013d051e2f88909216a50720a0c533290d04ee20183a3216261842348e45334d049e4a188ad02250486369802e82274f8c6158b5081e325ac9ac40ed92d65a22074c93512661b4c60040cf91f624ca066c96b202502ce75b96068157521cbe9869a811f40444f29893294d02263328c3280c30eb41c4405f85fe29dc3fe8ae4809f0c4c02f8348800701440028a890006013c030959f00c620fc41a848b0a9e01be85c803e80c70184019804f01de00d454980513026246c0378a7f075a4b5c135919e80c300c40778035152229843fc8a8105b6018c03088c880c703bc5408033152600c45308035152229f4a0f8a7f009e000c0058051121a20fc4298835241a4a2c5454061806203bc0418a7d009e20740198035152229843fc8a931eea000c2398005151201443d68a811c9624f448c891b1b764dd434f86af0d620ee42c68a85132e0e6c892832b1515013e01880ef006a2a4453087f900662a4c7ba800308e62a047258a8f009e119448c88971132) (q (ReplayFast.packedGroup 6 0x1dd414497f6830f0bdc626896b08c505fe00c881127aa0a84126413fa2ba521a09cc195027e221a081c18f0daa0592023c0a300c62a2c41f8a7d167210bc7b8834f152200c454a8139008e2a4ca4d810315123c0488d8d59128a1aec35c832107fa0ffc838863512360a244778b70820700640ca866717364dacb23816702063fe42609676820720243b3876508b6172c2608890808f04e40318f7115222ce40238a8f02062a240ca8667027f25b40ee888b0af604fa081cf7100623aec54a404782723dc40318a8b16720d3c5b388751f1a063c0db8a85030e2a2402381030daa059453f41039ee200c4081404780622a549a28a8d1012011a0b2c0ff179a04f43a980710aa61a6a09cc34f16723dc41078063014600c454a8a8b02ca2a245488a83027220fc89c90551f1a1014614416582722a0c0318da31ee200c45488b39069e06544b681dd02fe059482a8875030f44fc648862882ff37ac4b6813f030e15ec01741659ee200c454a8063151620fc1078b39085e18ec3318a850942177c9de87932d22231c46482830aca451c72d4139950629f47b88031152a018c6d18a91151620fc1078b39085e2a4c06d8a89027205943318d59150a1afc2404165869e2ce47b88063152229f40188a95152610bc107883f1516368c54180db1512065409c81651282250c5b086f107be29fc3b2857b1122559426041659ff259dc4a183df098104e65418a911ee200c454a88a31526018c6d18a8b107e083c59c842f1232246c092811b119e20fc7b88a7d00622a545488a9300c6246c1d689190d3e228459c842f041e2a2c6d180db15120654443995f0b5204e413c8601051200bc53f902b0aea15fc542883d17ae198c135807b0c423dec3b28a731d3a481a09cc565024a2a4c54a842f131248d451183f722c60594360411b850a396c16e8d0b093e27a43ba8d050f25036e2db9139119e228c6ac86bb0d72396c142891a80c720fc7b88b39069e26f40188a950236036c43391cf10de21cc5489059031e200c031890900ee06dc54191cb062a568454440639ee229f40188a950236036c433905910062a44450886f15262ce44de91cf031e21c4031883f069e2a1409c826702fe2a0c18a8a891232246c9ba8df30d3e0eb423c85f708d629fc3a4844a82ff200c00c866702fe4a24c44803f03a6527c111426780c6036c433886f1ee200c454a811b1522228459c83df2f6229fc0b2ca93152a25140b0c7110bed04e65498f7100622ce44de818f15222a541a781591506175409c831507be5ec4544894514fe1bc48b187e882b3006475c8b832512605426f826682732a4c7b88031167226f40c78a91069e2a0c2ea83151512246c9ba83ad0fd2119c38c82eb007d036e08d8f7114fa00c454a89bd00c620fc59c834f20aa5c4c43c888915260564542835901b6102425480f394fe0fdc84a40db831e01f44068031152a0f7cbd8816111263bbc47e8bd309ca307c07980db027202aa0b0c16502c205a406d813926ea11e4a534359869e2ce47b88a7d00c626f4018811b20aa2a54b89815900fa21e417b8c051b6a19a20acc889031e21ec17b8031152a11d42308a88823726f47b8811b150a05641ac8a8303aa0e3a1acc159151e046c542890914fa0d644de80631ee22ce41a7848d10fa22240c78455151210244b786632a06455c245445580622a5443c8a93111201dc088880d121220fc21784551c3e472c36886270f4227942598bf903ea1e6434d448d89da3dc40ac8a8f02362a144de8063107e2ce41a78a910fee12346888a88891b0654331848d110a220c2ea813e891b198c0ca890900622a54549993105562a3440191cb0ae60bc41518b5d32c2119c0fa84b3187a059453980da82b3046c5428909137a018c41f8f7116720d3c4338871239e21cc548818f036e01dc54185d522722a2433195030916056406d411b94fa3dc40188a95137a018c41f820f167210bc1a784a510ce21c48e7886f152204440c78a9309022a0c00c880f0c8212341ef832107ee4ae453f956508d604644b8811b007d12962528f71097a2a0c40784a6897b3dc453e8031152a0d3c59c89bd07be0fdc53f84a915220ff4190883f085e19543fb913912824a945449193145e27c467588c924460a141de44a99112063c1e488d8894f29f47b88031152a0fdc53f89bd00c62ce41a784a700320bdc444807d0212063c1e48118894f2ce47b889bd084200640188a95151e2a4475d8a890cce3efc517888c894b3dc4246c0312d0111d640691cb20c9114e07c94a682371b2c17f4063907e018c08d41dd85e20a8cc91411b88a611d441f8b39069e26f4548811b031e0774541831510de415489c43158b6e1fdc3968a9312e2233c166940683bb046c4de8475107e2ce47b881b7150a0774437831483bb11d42298a9123362a5208dc453152226f423a8a95107e3dc459c8c0f239e2a4c547905505562a3440191391506006421081dd023600ba23aca9508a600ec7b88b39069e26f45488a89032a28bc54984751212198c24591cf151e0aac5468803239615cc17882a313b6119a245c663005201dcad0940501b511d61a78b391ee229f45448a2f152626f40ca8a9508a62a4441f820f085e2a1423a8a8f239e04442438a8309024164401891926ea1a7c38a855108f2521a243c019101e) (ReplayFast.packedGroup 6 0xedc7b88109075a011c4de80a316720d3c17b8db51512194c35a807d1506030454584a10fe234c44779883252903060848b39137a3dc40188021152603cc5428059075a0d3c17b8db5008e01f44038a890ca61ad40f080c11b5632447eb88e683c336d45448373085a2ea4473407d858a01f2079ca7d1ee200c454a83f701e601641d6834f137a2ce47b882f71b6a00c484a8a9481e729f41828f7100622a541fb804701e62a244a18d6b20aa1bc460f85f10d8a529c77b883681e72a4453e802115263dc40188a951d7a32146b5402180b20eb47b88a7d00622a5402389bd167210bc0f08a8901e62a4463f8a951512245401089f31d7a3a1490f899880430efc01083c081e73dc453e8b39137a011c02c83ad069e03ca0f0c96d324624e41788dea82133dc453e8031152a2a340848a9120b2078454583591c1507867b88a7d00622a540849059151a26f459c82a5047200bc0f081b715060c9c4a141e194fa07845498b39054a08e401781111ee200c454a8109152241645a28a8d00b210bc54282d1200254e49d6923483c3078454782a5047200bc7b88031152a042482c8059075a2ce489990ab1512362c36a42399ee229f40188a95021241645a28a8d056a08e454742b59ee229f40188a9502122a4482c8b45151a01641d68e3f200228b44a0894314fe0f7c18f83ff1c7203143df859513461de42638983008212c42a484910e0e1d4a152cf7114fa00c454a810920b201641d6804716720bc40e682a503c22a3c13282dc83c33dc453e8031152a042482c8b4504722a32084ca8d00b20eb402389bd1ee22ce41a782f703c21f543f287d915062a2c00c842102120464473818f0b9a00ba0f0cf7114fa00c454a8a8d03c22a3ca9a823986b230520f0cf7114fa00c454a8059075a0d3c4de8b3905ee36d454488bb008e028c107842f103a08e4545880d03c203cc549941b1d0a28b44cf898d00260ad4542890903aa43a4541849317d90ad64d48a33133e1ad466a828d13de21844f390bf27cd08e640e8f7114fa00c454a8059075a0d3c4de8b3905ee36d454488bb008e10bc11c8a850ca603cc54992530d6a3354a01941b1d0a217c4cf8cdd076e27ba11ccf7114fa00c454a8059075a0d3c4de8b3905ee36d454480a3085e3c046058a9324a6500c742823905690d6618f8942856b24649fc86bb051241d211cca890146245c88d891e81bb20d4ccb80cd8a9600ba02cca7d1ee200c454a8b3900b2037411c8a8b08122a240668a8d20b222c44578c0b1526494c48d891d1d0a217cc0f40cd88120e1406e80591ee229f40188a95008e26f459c83591506033454888a311420ad2066c239151629f42048f71167226f4023805901ba0e141ac80cd1be22a4c67f94ea86b300c454a8a89003206dc3328c7f14fe0d6422ad055106e20d41329461005e15c429844099ee200c459c804701ba0e141e28a9100b241542ae8a9304723884545438584722a2c06e805914fa3dc40188a95137a2ce41c28807151a22bc6058a9308aa2a240ca8663081225bc1ef8945183e1bc4362876688ab246c48e8e8510be1aec625438584722a2c06e805914fa3dc40188a95137a2ce4548905520b2228c450880915060ad42ae8e2115250ad6051842f151219642db911b1be643f2126ca9310a6036a11cc0dd1ee200c454a8239101a200c82c423980b2242406e8a7d1ee200c454a8047137a028c59c842f069e068c6e8807b14e608e4548905520b2228c8b28065033a2a4c3d18a832b4212ec544802f0cb204440c7831510b2216c7429074847326f402c804703463dc44848dd114e601ec53e8031152a2ce41a782f711ca239c4b7896b0b522a247808a93123a1a7c31384bb223638bc23040dd80b2011c4de8f71167208e43ea82b5049a2a2c6d187f101ba2a0a126c6631212068c6e8824d00f629cc5498d5d0c450d66289807c864317c448481a31ba20be216ecb6114fd08e602c89bd056a198c59c81951ee229f40188a95008e0d3c5b08a7f04722a4c4a089431aba1bc41ef8765081216a45488ceb119a45a41668a8b08ce15bcab24239920e25b411c42b59ee200c454a826799ca2a22126c96d0db25d92031c96d0d9224e202cc24d1526018c4de8f7116720d3c02c819512da099c1e882f108e101667b88031152a2a2488d80591281099e53e824d15263dc40188a9500c62a440238b3912da37ac6a6893900560f2ca3a8a7f07ee401c1c28a8f049e5442126cf7114fa00c454a806315222a1448e86bd0d7e177c3208c2312363af46f9885b1341088e7558df316a1018e5428f7114fa011c4de8b39069e0bdc0318db5151203cc9428a9281e70bdc6da8a8900622a544b58c8f192230d40748eaf14fd018e7b88a7d00622a5459c806304462a4c1e580f284472a14031928515110536411873680c72a1453e8f7100622a544de8b39081225bc0ca83df07862a4c48d927b123a1a7c2b686bf06365ec4a3a8a7f128a38141c290a7128630ac0a682b51341011e4de8f7116720d3c41f804705ee061c54980631512388c6da40639ee229f40188a95167226f402381871526018c545834f05ee05fc54187f1107e028c107842f0cb20f8448c891b270e335434f86bb075a2a142f881dd0926088c74c8a8f27060a2463f92348447063c03b88d91922189a0eec78b0f26)))) (q (q (ReplayFast.packedGroup 6 0x10ae7ee89070112475c8f340b78a2a14dc2d1842b0146002436c872d120e2a0454881071eb648bc2f88b5f011201dc94183ad2aba10fc53f947517fa02dc1c345a380ca378a215c5150cc61b64215858d89161232215c58d0a6e145433186d9120e2d7c044861f00ee55741df84ab12760a8414b8b8514e616c42158007007a4ddc4f28159326d168682a8f588a6f14dc67d850d0a2a2a5460f86988b27430c41d4537952a1b6428a86630a6e164c2d0850d0b46307c2f845a38db242ac6f2886f0736198c5af8385204a29ca2d0c86f0b12502403d4593952a14dc28a86630db2241c2c9850d1e4e1bc460f859d8be2431ca4345938cc61b644838bbb0bca3f749418b672aba0fa438398f500f629cc5af43e98a960fa42c7d35314e514de28a86630db214dc54a858d0b121204246458d890217c22c4c9070c3e1c7425d879723cd14de54a85150cc61b6448384810be2187c86194870de260fa28ac6d9120e1454330853712d215be2e891a10eda04cc8b84563aaba2e141df91b316c514de54a856f0a6e145433086d90ac615e648385210c4615d603d870731e9148685a8575026e0f34a1285208aeb4a0c5e680290a4115be29b85150cc21b6448385f10c3e209c25590b50d36529c2a886f10e3200fc2b78f27152915be2918b85292914de28a86610a6e159e36c89070be2187c41390b50995145636c851512d233ec2868a95128a1bc460f8565920e17c416e45638a1a307a28acf5f0a29153e6fe8e408a6f120454a45158db217c428a8537215621bc2918a951e4e1bc4a538837025a0a541ea45378be21b6448385370a462a5479386f1294e0baea4390b505d514de28a85f10db2241c49b92830a6a2a5479386f1294e04aca4345358be2050c07f90c30a5b5734a53452b8be204dc09684cb0c4d14a62f894a709965732291c5f10db2241caae83fd177a46fc891869a8a3b42d4a534517835e2f5228ac107152a41544a1450f961e0f9c55b44fb86fe19fa253c84d094d118e37089070be21234231862289ef0c341be8bc90a7214dc5a944f5810218fa277cb2b07ce2afa26cd64f2eaa0f9c786417182e2307c56b4171887a05c421f4177983e297a0b8c17102ed123648385f1011e188a0aad7e51796122c5748ad714be2b0c0aa848c89ab01e452544d3b32220f2267d19d105d132e34d9011294d130e48384c2800f09841eb85b1000d130e26184ca899b08bc60f988116ad132e4bb8936898731345b144bd98522a52258ccef160d12a62459672811f241c2f880ab011e187a22fce2508bd129e0e0878c894b2adc8218d88891b179c5958b27163259cc4208fb107c60b5424b92ab1b29122e2458ad125a22b4a245c707183e31b495e92d1157d122619b8eb28823153420844818e0e60fa23ac6f72a39118e2a580aa88c3152c34d445b96ae251456b4455949631bc52f431383e60c4a227c1950cc61b5a216c403032a33f4331917b0dae0bd4597969a884b3b1c7728cfc8813054c9e343ff9222314c03d837104020c4a0bbc177262d0ff62f883e9216a1a6ca5385712b990fa62f886230c4e1d242b89486878f241c6c1819d097637b485943c3907e13121e0c9071266555449a43bf91160e16483802f1bda188c09b893a86b3403c1d2402b80562d9c11f432189563f7a18fc6cf16c617c4483892110ea03fc0a185a30aa65ec41f4412b8d9e17c44838921215604ac175d0c30c4d0b7649989370546521c21294a6848b002c5c28403122208041a2834d06ca38b2121c243048a204400e42c58ea65dcc3d242b581fe0a947a787a4854b154c41a424987862b1211fc54b106908e613297c32f621a2ca91422d8aa25ec20e4c32108f2521cb9d87a70f46072447b99bf05f1078675e89412322250a0d9c1c903ea0912084c1c903ea06ca060c19500b25ec406083c7098103060ca8375106a152cab28165005d01662a8872b26a61062023d20d281220d42a885530a965ec401f95651cf500c6451920080433af47429201128100264de80a314fa2ce42178f7100622a540108a9300122a0c0608a892236011c5488d5314da251435d83fd07fe308485f40479ee204244038b3905ee030488d800915062a2432c8059075a011c1a788e70b520784717846683c33dc40608a8900623b320acc6f1290d03061a78b391ee226f402c83ad0a2e0564542819514fa00c408480c114fe002454181890982540c23382eb152a192c5ad82ff007e198c01d936b047e08b48e587cd098e45542d28e79290d062654a83df2f62251437887070be21b144a194870aa241520acc9bd167206540048a8314fa03047b8803100422a4c02c8047041e10bc5488a9505a2195453f83ad24462d6491a848126ea09e482a837502ca033606688348013030453f8f7100422a4c0848059075a011c4de8b39069e0064404807d1522078454481950cce2e6c0798eb902b24dacb0d8a8b08d6059c1d388531b8609240fa8189293e002429684890eae12ac22794a683c32ce47b889bd008e042403e88090032030453f8031152a1cb46a181e1150a06dc3328455128107867b886471a862ce40188a9500422a4c217861c82b30064333964726d503ce0ca866702b103060608a9101e62a1402c8a7d00422a4c1db83b51ee200c454a82d11d7a2de411140c181e62a1402c80211526) (ReplayFast.packedGroup 6 0x307c1ef8eb3127e179c33c80e3074a0c447ad40af959631cc55040498092001c48380af10d224ecaae83cf016e2cf40688b0f15d21bcc32285e716425f1c7a69409037659648618a730c4d034605b8c1f07be06ec0ab80d10c4d055e7b28a7302ad06ee2a4883482af19bc30f80d1a1863d3205bc54b056a1a6a057ca95015e307c759893f120e02da057c0070092241c0268c4d0986557405786230c4e19bc24990c30996556c2bb948702ae0e4c1cb83990f4a60ec37891f501a232d40fe81bb037a0904224878f2d2d07f6cb5881711cd06ee0f981ba81a3586cc2b951d017f201c05c40af800e241c05790c3290e1bc405bc0b72f8e0812057c04f0c3e02ec06880bf2f8e4e241ef834303ae0814ac296632c8224fc05793dc817f446c05b40b983ea1f3205bc1071289013e33790b50996187a026c0ff0996189c83b861e8093001c54a8977009a01243678ded0dc6122cc03844c809301340038977120e012422689331bca0a8c5b38137025a189c86184bf23da002c2428a95128a1434ce781ff217209ba026c00712ee2a541e08fdd009a1b3c6f68ff90902307c14b831112f90136483800712ee3f7454a804d09023accbe38336809b001c4bb89071fba2a542b286f1307e5f1c2d14007816e1c9400380bf009a07f4027404d8d32198c4b486d9009a17443b68191031631343388d63007a0b02027c007017e198c36c80b900f60e040279052819731bc53f40bf800e032c05f81fd90f213120cdc707045d05ee5418a8d02ab179caa440cb92d21b6448386610add02fe00380b90be201ec0d085dd2fca33ec05f8a951846055438392b9262a2cfc04240b9800e02e424990c301962a540aac00719f60bf438389452f1e5f4495e87f107863c92065ccfb0db2241c34d9171098a04b444083d48173001c36c89070c4e013e36c890722e23704262402d95020d7c5234007800e01ec2f888fd005a02dc36c804f01962a54330870703fe431410092f32a16307c28580b88197013c003807b0be202dc05f864f0af502fe22a8a4c809f001c016804f152a01ec2f888fd016e1b6438398f5017d03261b38208817f1c1c3309811040243140fe8621196a142ca85404f800e01ec2f886d9016e00b433090c5152a1c1cc7a9811001623f4100804f1ec20dc2003c0b7005a001c36c89070cc2187c2558827218a2a5405f807714e61894aa2802d0db2198405b80070b1a2a5205fc907016e02fc9b4812a817f209c85a80b70db2241ca5393690de207fa003c6d9120e198430f84ab096a209c3e890c52aba2d8c05f842b00ee29ccbe38563077e055400382a1053a171438a94870eca09ec06580c90a5e380c40a40bf920e187c25584b50a4242d42b140b987be47aa016c0b7005a02e42f8807b017e2a54383848b03fe21bc41a9155196902fe0bd80b9005a02dc36c8907152a17c4383866300f6002c48088fd2566307c1a883df0fa6285c1a2956b2b46169405f876482f702e42f8802d016e12242f8890111fa0ffc0bd886f07d102e601680b70db2241c0cd83fd0cc60e6c5af871d0c3e3b9c53980770f2e1e7c25d95690ae606ec12d8295063202e4214818b1ac90ff60cd83fd09132a5401680b70db2122c759886f215620d441b9155052a40f497981ff127e307a1feca95016e00b424489070db2066c7e585670aa652e41fe90ab10de07fc37894a7025a412a254cc2709dd12260cd802d016e1224baa84d90f89122636c8907297212cc66c86270a5642d42948936833700b436c819b0cc616220cdc907016e00b4be386d903360fa443790ab079a55741e784bb0ae61514313419b886e1b64483852321562d8c29480ff181d00b605b802d033617c403d8489152a307c296864b2f1d122603d85f117961b6428a826d0a4a2eec5c041fd8e0e604490b8c1e833700b433186d9120e2d7c30f80770926430c0cd80ab09522d9c94183d5052a164a0cdc6d9120e00b4331861f21862d7c05b819b03fa5f1c1f491d70bca163a1f4c4892ea907f636c8907005a198c30f819b016e0c448618b5f0b3a1a6c37887190e2a00fc20a81552aba24a42578a7303fa02e448883e90b476044baa4155920e2d8c87084e8805b02dcbf28155005a17c403d857b952a14b673c8707098e32d40ff412b8e0e07fa016ca9502aa00b4095851d8e0e26d2095c6d9120e04ac29683d516ce0a5449985930c4e573428e452d826e04b431390c30d3504ae36c8907089a159c861812b0a59159e05594870e92188a0aac02d179602dc0aa856700f609b429283cf170114961368e3909d20f7c2698c1f15d22c642928b208acf00b40aa80b7120e5f1c17545459fba1b643af875b0e9214de5b183cf2aba241c85a861522ee1a4cca68545007e105c0b5453584d65ada175d215152905567ee86d9120e148c29a9282805b00b40b88566805b00b40aa85f10db2241c708874905d614a2016c6d90a2a00b45b181710a4514562f88171952a2a3c9688a90805b37f405b83110db2241c01683ad0a4624a4aae8b490ab615ec31390b5284a461ca6e87690ce200f42c2992b07be05dc0b8835f150105c67be817102ed00b61888515005a15fc31390b5284a328228ac311005e0a5c1d484e90b6242d4a82810b082102de00186d90a2a198c29b80b712d217443b68191189a5d9205bc0b71529)) (q (ReplayFast.packedGroup 6 0x660465b41c3919e36ec16c81c286bf26b43209225118600942519227072e1e4a1a8d8e31b120324525426395a60d3c273835f04c6296a149c771128a23d4388870f06160c343c58d89093622b45a94215800e1cb4005994b152a2a0454884ed15161fac82a8a850c82177c46488c725da0b4c9138292834f1fac6948fb1034e08521a2c62f159d0a4e16a914c8443088438c871531ee033401f83cf01fe09aca4a883d0aa62e1211bc5b30ada233a0ddc3551ba9002e54a800b1501010632a85df221e34ec81a83e31ed9004e2ef83228017002c1a2886f120a004c1f683ef07ce0fc4548881d0e5a001c48a80410b362ac428687d5184226644d18037138e275c51881bb1d660c641d682370f5a12a41078818846f1f543c08abb100629941ae82db1a663f4c421844310ca004411b41bb90de226c41a883715765cec8aa89110fa633cc149903c8083001cb9f83ef07ce0fc417e8eb305fa21bc1ef881d114200c47b298f713a637ac855955d0ab606ec020863e868b004c548800b17960fb41f783e707e20f7c003973f06a20d140038a832e7e2a2c25085df075d0f06349803e875f3084b48899f07270e742224345800e2b6457787db06890e2638c803e86a35cfc1ef889b114224fc018899f1376274c1a2839307122ae455896a706a10e261ef881d07120ebc56f8e3b03c613d469d43af8bc20c447b2874f075e20d429991550cfe01ac08a9034875f20745b38b87074a038c07d95af0cfd0e4eb9f8aa315364afc1a8c4a1206a5a4483d839d07250d165598a9d15e2244418883891cf24ae4263807f27320d1a009c00b000e004c4378837106a5cec67982931bd606c44a286f1183e0ce643782a5019a1d4c3cc94a68027004c4a14221b1ee0d420dcc4171cf504362dc9317119d004e003800b15222a14450889b17965cfc086801315be2c444888c1f0712301c55c803118da1bc403584c722aa4a94110883d2b0201fc31881b9182d01ae58890b727be4bca009c00b15222f2c0038a85180e0434003973f1146228440e872d122a00c44d189dd13220d1419c835d06be004c54184a10a0a22f42d98cd3250e39d4823806b183e1b0a19cc9cb133e5cfc2ef8c1f244a0e741d78ab107c6230c01284a304b2181c19c878a875f27744d68d3119a640ac361877524e616cc1cbcdbb03850d1660f8388821b001cb9f88a1103a1cb41d78c070062043455c8adf15460c1463683550c62306a086d73f1146228401889a313ae0d145588a9b060a0d4c1aa8dd519b648940868ce8868b0e5c1aa8344872f267c1cb8345868a2a5a1dfc7110a0d0ebe60f98f7185e0d421cdd6910d850e5e2ef9225206a0e7484e8393a08e334a066cb6701990e26c7b831106a21c6438a803f04d6105470a43518d920d442a585532aba00bc0fe836b81fe2f321a8cbd704410bf64378905063220d42a5955c830308c47438cc680171cb4003800b05fa2c9c5688ae316462af4b6f8af3257a250c5fe8c2b06a20dac8d78a7506ba0b6c7ea844124560ebc95089a11332127491389c70b7e06021b5cc2b15a22ff43fb89452b722a9c7e0830524aa18c45a8435195a22c4c1a2c4a118562ff43fb85df180e5a44303803716a2267c1ce89e32056334c8b7833991e243b482342fd85fa2a5218cc6c912750bf60058a91150260a476f40958b72469a005ca9502e25934547800715221b2404a8905051e34b43788edf07be0b7c17c89112f8e1d4c005833904020e24ab542f9820e3b7a16fcc0f125203fc16f42c1920a5f1c3a983110d920a3c607892901fe0e94b2987153322097a14fc4950a72435a04ac007012908566968edf112a4e840a9851684132bcc9688af483fb1d4c17c40078006001a0bccbc10c2503464018da0800f001c54040499e023b5a003c0d1000e01240fe8879151205e410482150c8a2a32104c007009207f443c8179151a17c41049535151e355410a4179809207f443c89071af61ba40038a95151205e453f83e718121ffc43c81a3120e437437480650d9e17c45b18687053e14ac0968837294e60ec81e87cc82f301240328007120e05e4aae8b631bda1b8c307861b033a020c1b591e483fb001c0248a9512ee3f2c21b81fd07ce12f425241fd956e2af455f88951b16250436786f10ac904a60fe80bc8093000c003804902510a5e48393691dce02262a9832080932a54044800722060dcc02484ed0be201ec0d085dd1e02308c59f894512823b0473c8d7116a2268c150897f141a012c26d87b111e902260448a94840b241c922419f922239e495c84c700fe024477c92c5068d02261028007009213b44838723183e3acc5448f5b052e3f742818977011215e4434893b2aba0f3c25a85cd033e14dc313429786e60a5a150c00108fa3dda14bc2bb127e2a3cb8e88ab0bce0e5400085391eed081610280488113241c33280890c46557403b84c284b703fc1d24205800e081414b825b23a9082636789071fba25dc43482091275096e367890712825f1ca9a825b20b10a5e3678007120e02bc4a097c71c4a401412dc869248a082605b955c840b1b3c48386f1294e03fc26183cd2aba12d43f64049952a001c024807b0be22cf473c84c71eb632d40bd41fda1a6434448141bda18602aa0abc50f1595012602480d1800e04a2024ca9500921b3c6f683cd0d3e) (q (ReplayFast.packedGroup 6 0x95e5408969033e1b249678f75075e29fc1f38a8b151e095c320883f1096251449c8711075a489421f8273887610f212bca8b151e29fc53085df0fe60a4a0cfca8104ae0ebc60f83ef07e20f7c188831d1b72190466d87071a7a012c7558f8b033d09a69678f7484af4d0c47c8311122225a400386c901ca4b3c12a8939079a55741bc99410b9e1264c2d806f22a61f1c19f8e1b0a8e160a12ad34311f203943648c4d125e03fca4a8397294d08be4b493d31fee289210ad20f2a8d070e43193f08363514454540c597ee46047de8dea812b031404a8a95001651d428689450de2307c43489690d920e0449c825514fd025604a8a9483574d0c47c886912d21b2405b8f3283032a6c5338a9c829751d400498e31856052c56381811531052ea3a8009180e331c9078a7c825721a44b4920d332e37ac49c955d0b9e2ebc4039218818b002c062814b220a001c0d58af9155a2c9c5908777025506ae0a5800b018a4414a9a98e28297002c062813390f224144b487ff148a35ea062c0c5152904ae6928ac2818b002c06285d112d204ac22481330d92052c11794750de223d42ee812c829704ac09986c9001603142e88969268623e409686f12a3904ce383951c825b1d8c3b4950d294d04ae062800b025604b440285d112d21b2409988f711f22e24213803f0e3261c43b4830f294d04ce36485d112d224dc4998c4d0266482c3b4412d8e0e3c9a095c0c5001620142e88969268623dc21395bb001603142e8880500164d0c47b8969084e23ec4718da1125e3a4c16440e58d92031e0828719294d031654a80c52a3a031ca9a8942818f1124c54987f127e550cc3b8b68818b2a54004800b012a1434a3a8f270de21c1c36480c511ee23e453f948722aa321c53e40c58d9200244b4893712660b748d488fd01ca29f204ac1070016002454089450de2307c9a188f912d21b24a5380ff189a24e41d6955d087a173c797400b80162a52011d227226d002e04a80230016031409680c7025621bc48288011222039c25b84ad106a555c2aa40c7825a008c06280950016001cc4b86c910de031c48283191002039c34384ad106a04cc77393690ea61a34690850904d21d92096c023018a085400540c5950204b42458023012a04b4003800b05b22a4439685df1d56301c5fe899f16a2286c4e589d302960cdc3e28d89257a5a7c3bb87df17de50fc062827319e206ac12b414b951e13b444a8b931b0a1fe416d91a7108616e2096c0950046002c0a58ad115a64b44096414b86e6002c27683af029608c40058023012a04b609686c9051e2414c0887c50de20f7c16f8319079a55742e584b70b06151c2a184470595052e04a8023001619040a587071cf2604426388011b35052e5918023051e0254482800b0d9204b419b8b1d30221f143bb86f107be0b7c18c83cd2aba172c25b83010a86160a096c2c1038502560048094818f172c25b83fc812b2a540a5834b0a1a008c04a800b1e4e1bc460f886f106e20d448286c90632152c2a88295005e0ce42238133025a60040d894a702d6607447e80c70a36147c3f4414b82962a5210ac86f120a63dc41b8deb088e5be4855414b812a0b4c01182fd02960d14569414b812a008c17e8373001613b4003814b04620852169c02310de2414005880101ce607425b8c99285508c62f087071a9645847558c07128a2ff41e142158f863df20a5cd2305f9025604a8ad715a20be45694095801613b43968007042a14341a88b2715f22cac29d8aad158619041828bef11ea1df46bb92251a2637541a98231011a0b4c4c1897f12f627144ea814b012a4e540f64351a0aa638a10ac21515290b4e44c8981073e268c4bf8a0d011a11fc31b4215842a0cdcbdf82639522041c5ff42158902002c01181c30d922a44147905518f62a9c76f8d2d07be1bc416f41c3920a0c64b7c80e6821b11049f2843e8047008c54a409585a6649c9158a2080470f5400581c31502008cbe889428047001c10a8b35221a13b4003872d196e3624603894317fa308432085df15760fb45a88037133e1dbc4d689d91436031447a810d07d2008c04a421589da1cb465b8d89180e25044a18641157e1c3c1f787eb133e263450d8393004616e48d388cd14ca005c21a905106a1070e1ea800b000e070c577967f1622177c3208b151146228455c97d1159a13b43968c070062267c4d489c1141e08545f288c11ec22a8c1aa830519b611fc31b922524c628842204215806e27645888641159a08543158fd514e23d84551835511a5085658885df0c822b341ff9227119e36ec6af8f6115460c140dd88f5035a07b20e1c1c3150107fe23e84fa83870f5410a81c3000e422440e8c0703fe1c1c38790570bbe2afc58e83e311621dbc5a888f513a60c348e0897f0936120c20a952683870f5410a87ad103a002c60381c317ca1fac1318f61157e13bc55486952a8d070e00581c3005a00240648f74821b267c50d839d0219070e54883af0bbe190460388a31142267c0188a7f07ce0f8c1af92250739043608684a3244e1e4c3c58775038510562b0853e87ab0f5454043ff8ad615b469743d587aa0854759822087fb152c2c143e9835607aa1eaca9106e6085400584ed1136228445183af0bbe088438391610e1a307c1e1c9a905422ad21d7c00715090e5e38a803e85b3) (ReplayFast.packedGroup 6 0x1bc47008a948227002c286973c814b044c0968acd00d602440ab8aaf15ae002c565800703562b3c3b787d9066a2b1c18e88bb03762d5c05241bb8016116a096ca9500d602440898157305230a409641aba59e07ba0abc869056a055c369854b016e4d4c3a941578d260c44aae8bcd074a0ea43a9841704ca00fc01785510daa050a0a5c16f294e1b5401741138016001c5988a950122207403588bb0016001c0a582570a1a055c54080a7035651d4c7193e31856086c08981bb11ea29f4a9b832884af0244035810710d2251437882a5281207f436a80dc8297001c0358091103a22ec3d682530a1a052a129c09100d621a441a854b054a0ad4906940901ba2e14aae83a5185a1b540fe41bb8ede1ecc0dd8aa282272a5c55c83550ede28b44a287010e06044c83689a32006094c47a95372411094e479927f2249086e5528abb06aa0c146b58703042906ae5828aa1156e395c583415795da450454e40c58d66255a048c00b000e2cc454a80c5035601ac0488879120a002c003821b02ae1a842f0860304a613320abc00b018a055c60f81aa84372bb4563956d1565031654a83730356095c10d825b018a2b4458d82878d421bdc956870d04cf26ec08ac5e10229031635086f71c7a250459f8acf11561c345a888df1376031212dc21b0356002c7128eb2843706ac12b85e1043601ac0488879120a001c86e87ff1af65f1c24986030d3e24ec1e683cf012617ec967838284af06ac005800715da095c7bf8d8a84af06ac10d831100d6024443c8905000e1ffc6bd8c0907be108c1bd421b8016001c59881ab0016086c5938ad1161249c4553421b952a06ac005800704ae096c23a821a84b71784035809110f224140058d7b0926180c3508a8884af2bb45639271153908c65798653161106ae0d58a8e845f2a048e88a8883572a540d58091001608bc88d8256845f01ac482800b000e24441178a81223631b48dc9150845f1ffcbe3888f0ea506ae0d58a9484372b2c2588aa083574754096419b8ee2129a048c0911529045630280c5822a45e2048c19b012203145688d6d159d0316048819b317a002c0cd8091000e01ac45d844918ae54740d580c516365e9c329831d2d3a177c2788a291f06012e9f188f519ce012c39e817d1b79031618e8941115635b49f18b3f0ca64c8495785df018906ae7f28b08812306ac18e8091159a2b443b8800b1596001c563819b00d622ec4a289411156029659f86530bbe3b0481b90f511ea3e0c5a889f7061a0c2c0208dbd083e339c052873c83570244566819b1532002c5658007158e02be742801281232a2c0cd80af075e06ac0cd87ad00d622ec0488941167e4f8c7558cc68123194c0358771128a250459f93e307be22ac4cc89b7012247ec10d40918ee20c74051903719b6012c048421b922240dc87a807f098e0d1c77c8370835701ac45d80073186194c990877112822cfc63993e311564afc81b80c591ea3e0c02580c51b7a334c0be8ce70e7902be0cd89410016066c0578b0516121dc445588ad0016001c780858712220c74005800715da01ac47a8303180e251469d90f507be01fc02584c7068e36f477c92c483371bf4096416f8da60f620a4d59b02850256c7b80cd079e096a035c00b152a2a246728a9520b202540058977000e01ac52e8801100604ce4378837106a2904b9d8cf280d72a040058a9500d604b41d78149232a194c54a87eb02661fac80a86531a86251c99083f107de4482099c7010b5e10e2035c12d075e052404a800b12ee2a5400381ab045e1eb409996630e4e31b42638ab9196a01acc7b831109da08c43a980cd0daa0f3c07f81432b3624e2099c8a31142194c6a1813310ae05ba099c6531a864c8445188a1128a0fc44cf89a90266283c01285df21ea19440cd934e83572a548e8812c82df215445e8cf70e7905260058149152a249c4a04149825a001c57a8653012a20740058a95122a249cb598149045e06ac0b790f52642029c2638ff525e60a2c14381d703f6086c53b422f8faa37ec5f241ab92222bd43298b150f5a3e0c87a89812642131c97987c903ae07ec53b881b06ba13b49618b791416136c0cdc47f174105263e1894482674c8466e86b321c504b60058a8882572e3c921998681c72a3c7338a88818b1bf4426814919b902560058a9500c34154133400b952a002c32083ae80172a04005809501c6031428e886912d21b241c08a7f07ce31b43788fe900c1031654083af035617841b980c5103a1c34546870b27522d444e98a8b286238ec47a92b9183e012c31f40e380160254434812b106e093c11788f914fe2a04005809510d225a41f38c6d0de21474030c6c9294e24e40718060818b21a44b480c481cb20fc626878b0222477204aca95001625a404a887901ca04cc882819a81cb1b248c040cb914a1c1c47a83e312920fe41fd84f6812b025406580cfaa6a3aca04aca81012a032c53f95351b110256364800b019602544b4831104aa24e4aae80cf0526205c24c40cf8d9225a41888255127255742e7934311f203940968715019e00fa149c5cf08920a4c5469535036261b2149c81111c5095e6b68a8c833f2a34a9a986c80db01b489a40cb801602545408257033e032a147c3fb07f21fcc3b885e11f620c2c186837f0cfe45e486584f7104214e435692df0f19))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc5368394829f1bdc6048b3f13ee053ca0742218ca607fe37b81fe8437010454441afacc635aa044c041011206bc76441ff8d423a14133802083b31784350924a835f010403081af008252120d7c041035e2a2453e8a8523d202bc52a41af808206f40d78aa914b601e458541bd920e1b3c05541af8082001c1b9842f22fe251459f8f01035e4aec5248f3913ed06be550924114a505c61f48cda825b4004a1c8fc1060a0fdc88f40b995422adc8008b06811305c40448041001202e4a3a80290dfa1e5453e40b9903a02240208373150a04b4005c0b900160616c7b80cc8297537ca538105007d04b63248a890d421bdc5ec812d022a25044dd803082635f64b9540ebad1a1c1449f96ce80532c145858aa104a62ada005c0ab11f623e400383cb005203fc0a1814b0aa2002a055c007079602ac490836b0ea502e636a86d316ce5eca055c007079624ec49081430aa615444198b852f6248c2044c0411e0204c4044808f80823cd4055868318fe5f62044c1af0262023c020800928ea04e404496630d06094cbec40898082241c3678009027251d40038c77308e250459f8945243e20240158c0112764a0c43b808901d623fc0c28a49037a06840fa80b91c9a131c8808084837b17c43cc97e902963d0cb7241859ad65e4c75340eb901236840c280ea811317c404441af8262023c276804128ea04e47598c1f113624fc63b81af1546179c908839482630104098806082e301040304131800e0f2c09886cf0be20c7c22592828263023c60f83df05d6001c1e58f650a064a0c03d813124620e94080832101f504c647f8b8509be337a047c08f008219bc09881bd0d9e05c20deceb3183e24fc63b8a7d035f35ac26a4171920e17c430f81bd0c4504e65548927308904c6020866f000e241c1e58139183e1c8c1ef8f6531ee140c922807b13c2187c31192830b024c341d390c30262176c242809d02d614d209cc0070796241c367831f0b39023e0208a91330a023c2ee85f100f6440c31a92651d6606848878b3f010a2962047ca91008266140b8866f120e188c09c821b011d05c6020869f0d9e3acc60f904314b224fc32d4139920e59ac30f854f0c4502ae7458ab6808302ac02081d92d8502ae0038a2f000e07fc0d78171008218ec003896d0db202ac09c8221032a0d948af876d0b3e3adc3388039176108860558c3b1d6622545474207a216298209cc04102e218ec09c8207066e3acc05542079ec25f9209cc6d9000e25b409c976483ff15740d7d7ad008105be003913f11f625b4bd88e97246237ac0b74041800e28bc02041a78c5e2a32079c36901e5069615b861082df0a2cb064159948e29849608a82829322546948b8f330e3b7c6968bd51f620694159827d06fa164202dc7eb151e4154ca58d2911920a0c0d34041952a2a2c0ec815900820524003913f12da23dc47d805b14fe2a443c2872d122a45246108ec116a22cd41f18a8528620bac1608cda80b7001c1e584031426016c9188e3906ca0d8c135820733bd0526003913f11f623e4548816f1622226c317984b0d9205220b7c0071522002489f88fb11f205bc47992bf0bce094c36496a702930f2c0318b6701fe05220b7ca91166a2a14546943120b229f47058bf5287e0efcc694159952a07645488a8b0f0a06ba020c041152904fe61293aa808304fc0ec82931516001c18e87ad085e2a448bf85e7150a1c1c60f8ec11d6639e459f803113ee268c0208a0d08fe136c0ff8cda827f2a2c14981d915221fac151822114fe45245428785000e44fc1108a7f07c61b2447d88f912221eb44b6872d122a32446118ec127562d444d18a0d058223d43b9815909da136c9529161010a1bc4523816f027d0566541881b0082082c0ac42c193ba23c41868cb312fe126c1cd93bc8547076454886c9035e17740a085df15e5050669699870de205020d7c7eb151e4154ca58d291f623b7c5ea82d51d8206941be827d035d0a4e54a817183b205c43648deb14fa001c149913f11f60a543838c1f1ad60f7c74b8ab885270a5458a92d1162505c654a817115222a2c0ec829314fa0a562f38a85077e095a149c009044251d453f8a7d04a749546b58b611f8200c4046869082e32a440ec800712da2a5453e81710012094ca3a82930c5a5a9a149cdb911e9094e0038c5d079623e447d893904a62a3a145c0070796101c49c83a501ee2d9a143c5e711ea411c12dc08d2571095e54287070645094e6968edf0de20f7ca43939b2e41086e3838f3483b302ac003855d02e106ee51780068157001c4b689070db231742ae85f101d228bc89d82a32e4230040558bce835715c42aa4113850a343a052c6a11ffe180c3798d971b1a4c540628fd0800f000c003406b9cc623d2005ce9d03b1001e0058007166201ac54a40918d4204b2035c091000e002c03580a5103a22ec5448113158e27e40964113903a22ecab68113150904b637b85e117b251e406286030cee2cfc38584770f05044e35086f70bc22f641439478814b0244035800b000e029408981ab03de04b20d5c90510d220346e8859b303a1e8c3a98daf106a073425685bb0aa21b543cc893b02963f0c2f981d8825b01ac048811302ae29fa089c00700d6024443480a504a6002c08981ef101a60744828dd10ea607342cd87a3095a36bc2dd87990296) (ReplayFast.packedGroup 6 0x10405281ef009e000453f814f920a001c5098311004203fc5208c0f2cd65e8c34497c71031038e02080a503de00ac07180f7951e399c55b40e381c600ac027800707960c4410d8d8b03b26602052c02b0082038c027831d0002083c8d780f7172602945448b45150a2a3c5468a7f0eee352c66d87030e020c2c60a914926c103de000804f0056083c0208007085e2e4c06a81790f8a453c5e283e4814b203c00383630796100c5098311004238c463384c104e2024c0f980f71c5a4b62015c04101c6013c00080a500563b240038147101e60740e681038242040a0a3c86f120a03ac85581212e66262a075c007047e3002052c0010082038c324804f063a001c21780a503de086c37b8b3f128a352c93b81330d4244b2052c001009e2e4c02080e30c921e042f38eb311364014052908881c703ac02780010082038c3678147091a053c19b8c0d0d9e17c448290cf294d053e000804f01c61b3c2f880eb120a52e42598627216a529c37892a8828f1b3c0038147142504c603290ae81c703ac02080e28253010407dd0431d6503ae000886f01ae013c03cd42b10de24140038cf3068212ec25c8ee7180208349b482e72155013e548804f2336086a027c04f01d601040f78001000e21bc03c80fb02421b4c098810b8472154439540fb920a02ac53f40798002013c075804103de086c37b894102663bcc34082212111013e000804101f6013c032972c809f03ec0208001120a19bc03c85f10d9e013c31140799d66410c44a8a5900f22a9a07dc0eb00022414003886f01f6083425c8447106d03ee000800722ca010478088010cde07bc07d8c2907be042c0de86cf08c647c2085c66f10de0dbc0038837106a2904045915519e60d043e984bb11fa30042aa8385236a00ec8a540fb9542294c55b8087257206f2075c04128160104000821b01ae03ec085800b01d604c2085c6f70bce352c31e40fb81ae21bc48280071006067407d81210b36040e1d890aa81f721bc00386f70bce20d47508533180242b433b40d790de001c53483c7041902f65708a9b20022ac205dc27b028500060008a90812b362c58440299d6e3f22010c007080648c2000c0410002597c10d80010052008402080070fd602540f78e17014630a4107842f07be4eac07a99850b6e0f9405d4095843600040148021012a29fc70b8911000e0d9402083cb14260c4417d85192b1e42c46ed818f00fe0804ba3810b09c615343a984912f8e124c4838b8f2d39025600080070042010404a8001066e339410d4095a5b63c8a000c02900420104003821b0002025459880a3063a10bc8a48e83243e2a1437e8d4b01ae078a05dca6d21b20eca030c0d71561000602080210052086c03080a3063a001c483921f18520f7c04a81ef22923a0c05d820d09da19940db80010d9e118c60089208003362c37b889b281e0e540008dbc8177241c00393ab03f60d5c4808ee701f602f4cea84851bda02ea04ac21b004229fc030c31d000e10bc1b9814f005500a60148a8a8057001c2018a13062248c40808094805301040108007005200ac0f78a7f08060c44918824f20aa2f54547402b80821fac014800700422a240308337215e040c3e2921f14fe00ac8524103800e0d8c1e5840314260c4471880ff2462319c23384c1005e0b3413886d31192253c5bd4061a5b6487c53f91491d062d44015c9d3151e038c0954029808200a4010802b03de2a240308a7e812b03fc5b3883480c3010432480070796284c188809503b21bdc0308a50812b03fc0c24061800e100c188921f063a10bc4a28b3f13ee3ce404a402b8082008401480071512487c030802b041e0c74081870314fe45244d189d7150a4164546943102e2584a081c02b31dd018600383cb0622002c0ec8a8480571bf41b1891106263d8496d81fb128a0f7c3e9835722aa51f47a44029808200acb2f802b00420104003810303de2ae450990b5005100ae0208061043600ac010831d0082001c2178c29243e040c0f78a65149604a454687dd0112352a094c65d243e01046148021063a001c21797d9167e27dc9508f3914da17c414b8ab08207086c61483df00560084081905919c9040e003890727560d5c7739467007203ee48089110251022638189f6805700840038a13216a00a4010800708060c44918824f0a2a00ac19b96af067500ae48397c680530c440038a1308060f2c4838e391d2e01ec6f697c72506189c10684ab01f500860108103008204e2010c0211546040c55c8041035d0086081808f14fa01040818ec90082040c004947500520084015820f243e3af492a8b51134626ec4eb812d14fd00ae37b8c091ad608846e54021801201040819475011200a47648007085e01040518f0118520084367820f06d208141fb802b1802101494181b7153508160038369041e10bc02080a31e0230a401086cf005630042029283036e2ac2010d21f28ea1bdc59f8d4b00422a5c74185e71cf2268c47a90cd141a11fc85f8a6c80431bdc143802082072a4408182050082409c8ca42538b6e0f92102c10314fa010454480e3243e3af474289a9143204ac5474103820629f20a7d17f029d040e0208089151208140c280070796040a102c37322fe362c1108ebd1d0a226c54286f731ea001c1e580a3085e08142818b670222063c2af80fb217e)) (q (ReplayFast.packedGroup 6 0xae0158053063a000c5448a951e02002c003842f0de607bc55e85e71d66251445688ab081227da015c0530002002c725802b1d91014e00380011816014c02e807514260c44010810123c501d654a800b1f320186780800b000e10bc0f780931565017600080530016055c764402b80be23ec47b800712d60f2c2018a13011e03fc0828365189a0664076846d05ea0482005c0070002002c40682f70171002e02e8001000e0184005802b0bce01d454a90e7208a58da03ac00701422a52030c0010016017401582a90bce001c4b5806121ce51d4ba4809b1b6647bc695406180162a5202ec00b00022a54003896b0c9900ae0058e4b1529002e0008007127a022401588d7012a002c67d866d008201742f3806080bb4d0c47d88f7000e0bdc4b58807267252ac02e892d22110186383807480834d0c47d800707960954031400b80821c1c2f3800b0002001c01588d7127a022404a97e528ea23d47ae8771317101060058001127a02240158095000e235c17b896b0d92017c605800928ea23dc47c8a7f0cda01844039339221200fc38c8040812b001c4b580bc80c324f422488f5257e177c7e083f71efe1dfa015c001000e10bc780802b00c20dcc6058a851512024e38386a1183e2f6459f811524ee26ec1114061811200ac03094750016179c3838fb11e7d017600383cb00ba5ec474f803e8057000401580071816017c5428a8d100e23dc544806b8dfa390c8b0402b80561eb4000800718160294542402b80161eb42248089000e0004605802b012620440354093800e0f2c02f88fb11f20bdc4b580f1189a24b40a180ff193a0e32035c7ad127a117c37e971d319900aea3a8a7f012a23d2005c00100562a3404480070002302c01588690016235c89f8093030201ac0b780ed0b9252c2035c5e7001251d453f806b287207a438383f48127001c43486c900c649f4049400b800e0004605881d11763c0400580ab1509002e04480070002302c0058a7f012a002c04480fc812b161c63f92be8113001c00080cd259e022446b817b000e25ac17b836300f2235c364805f11ee23ec205803f0b921c54c55408980024b3c04480cd000e0d8c17b896b01a6179c04a8b11160e2bc43508d3115c220446288c012ade323a04ac001019a022406992cf127a025471292e1268a3dfa069c0d324060352069d2cf15190256044800101aa022400080d30f5a025206ac0d50f5a09042248ce516d5035602f800711f20d8c17b896b102231444728c01030e323c2388eb71c623b4464e823c80bf001c4b5805e811300040448869000e0bdc4b588e9222e52948f140d3800e0d8c1e58403191d033600380cb9816000204ac449127a54d404a8a8b0bce362c0658ab6817b0654124923e8173001c4b5887911c902ae0488a88814b2a2c54493451519023e00383cb02750226003913f11f623dc43482f712d60d8c2058079007e1724b784079831a10342374061960a2a8c7578ab880bf03a44408c4d0242329a02ec0070796013ebd8846c8083001c0c686c9294e238407c8c4c8057001c4b58869202500060018a951522023c02e802b000224140208007009e05e402f81ef2fb234b46a58a8f151a21bc1b283a101ce3adc7e484ad1dcd017e000808f00ba013c10d802b000e108409080a50155013e10d808f063a01e402e802b00020104003842f017207bc027805f15662ac453285b71f56018455e8d2d1dbe487c04440b980f2086c047805d0002051c055d1af19c9029600390ab07a2024e1e980cc811f2a4410d919b00ba000402080930272000402e809300f200ac020808f1d91018604980a3000e10bc030409390de241400380ab02421b4c085408f800e0da40478421101e040a047c00b000e21bc7e3859b100602f405c85b7011e03ac8558121039a0bc4c99988f279d023e3ea800f04763e8c2824079952200ac000805d0be21b3c84d804100f2024c04781ef1e45023e000805d00f20104003842f041e0e3c04780d5235e2e4c3098c291282094ccc2408f80ba000403c8041011e024e36785f1120a59ac0268c0e80f31b3c00380d72156300425d854b1249017654880790056028c0008041000e10bc02e81ef0126029407d80e301ee001c48283cb06220bec010818f1482303cb3587ab096e1b9a052c09300f2010402e81ef014a034c733823081a71bdc6968aa703fe2bca052c129012701e402e800104361bdc0998ef31a962a3202ec05d00f200ac0008007012610bc05186f7029e006440780d30411024e094805d800221bc003802b06d2241410d80a50842203c00c8dd10f460ec40498235095a42ac0c7805d0d3e04642f38837249609ba052c21b0dee00044378079120a250441a973b1b06416203cca91008201e409880fa80f300040b880a510de01e20b8c171025204c601580a30002001c217813101c71bdc0718d8a82e3029400089050082001c4378eb3183e24fc41b8a4119e612ec25c8c012156491434f8c7703de354c55840d581ae0e3c5c980d4814b029437b800101ae0e3c01580a3000e10bc0a7c94101c7228c450999514da354c4a28145023e42fa052c00101ae04a2027c179029d00ae5488041009e000401580a503de038c0b88f2302f324140038a130622008407f8105181e59ac090868b0d120974130803f0f4a1374751417181c6) (q (ReplayFast.packedGroup 6 0x5f9404187931eae127cb14408992de0d940ca86631a8a0c6c8de803e8107049414487872c4e406203ec1250f1a4cd4ad6407580022a0c092842f15261abc037c069183e3acc0cd88ab1f6a48d2036c8050cc23b1cc01801b0a265f5c70c404180022a444b78a8b15261eb4003883f11aa21240338a8300d2010415283a1130e139465a806f031a026438c87af02d501a632585e7183e3acc76092650576331a033c5d1100a238a021cb51006230dc8b44007950a2a2c003804300022a4c54492371521010e5428043151501862008b79066a30dc2ca89d50ef6469c0f54043800e010c00180458002526a021c00300022a4c0038a9110a6010c5408da3152a242c6ac86bd0d561afcc09891b25aa17fc5fe8a7f075a2de4022805b044629f202dd7c70ea638e413684d32ca50116548805b1529010e00180428047177c75580231f560032021c001000e10bca4d8a9315162a546d18a9110a6018454184a11ab21af435f8a0319a64a1c815891b0eea1dcc14481dd16f2337491a92df134a4524022804304b234f495291932aed018600084ed15162a4c0038a9110a6368c3968d590d7a1afc2ff806114fa1904031cebd12360efc755800d133e0a1450d8dbe80c300045498a8b000e2a444298da312360eb42ff8d590d56242c3208001152605245478eab1d8217dc53f84032f8e38e43a9405f80be01f2003ca85000e000401a8a9315122a546a78001152600d43a08a9480bf0bdc1b4817e800f2a14001800680a703fc009ce990569001e0038a8b152a004c546404f92de0bdc1b18079048607dc88396c4805742144a2401380022a4c3c28641206262d47608c4b10be30e49fc40078006001c542400d9d820892003c64100022a2c01580071216000445d80a315262a5479b8785316a3b047c0804f041e4b3c0048a7d00261bc40068a830fe2128402f885f03ba246a027c0011176028c5498f3714c2014c1a780091eea013c4b781951506351481a8d3100ce1a7c827831b26bd014e00087f315263e0454a8ec1316a22ec0518f3700a629f400986f1001a2a0c250805f10be07043c9405f932e07444d7928f044d003653e8a95103a1eb445d86670ba200343f481071d3203744a1954728ea3a1a029c0010fe62a4c0278a83094240d469880670d3e010441f8e9912361e4c0c883ad0382059409e8225283203e4153896f065d01061d082a509ca3b9c65a8040809f24444028f470f96137c1008ee700831d4c9b4402b952a1904003878500022a4c5478a8b1d5600ac7528ec115061a7c7638a8125aa2742003c003000d00ce2a981fc805700045458a9311aa36e466940218792013a006c96f100a174470c8baf02e60bbc0178375032631c418d8388800f1eb4003800d00125da45458a95150a291c3c28a7d010e18dc1df8d3d098e095c378979f14fe00840418a81020e23440eb93c08043665c1ba896f008e1bfc5cc400d80025da45498a8b1b722a3c5428a470f0a008453e88d5010e319432b842f1236336c31b830506120c1c91a8cd304fe3e144174007800e0004967976912222a4c5408a8b152a2a14523878514c2003496a93c5180e3aac6328225100a3d1c20082a70f96137c10e8c9504020eb40dc9418804300045498a8115162a3c54a8a8525aa301c75589d08017041419291ad06e9001e00392cf0016003600097691fde2a4c5458a85148e2a0c530815920c662d425084c7099201a497992df1b3d002e4b78911100a17445c48f470f96108c4718eb709be080464a883f1d32003404c818d02d61c640008696800f10bc005801d000e0bdc4038cbe801710bc46b800780022a4c5458db9151e2a143c288d500022a4c5238a610cae319448d86b70fe63c3c66e923525463c92000c00103760082000c0070196000400580330042001c89f886912da1d14648802b227a37ac17a875908d900ae003896d1272353422b85cf11d1002e0058a61006600ac5458a8f150a1dc43f9805f0042010453f80070e8a066c67c8053107e3134792878d0222126c0df980c80a71b2400380631a9a115c2e796c4805700ac019c033152900ae54582950016298454580210056014c9a1800714fa0d943a24053951e00ac0108007032a014c53e8a8506ca19542c58ec71505014e3b887f3000e065453e8a8514fe0d942f08cf90b163ec4763830d150612845f18603053e1ab496f402b801629845478a47004200ac54588bb00421cb402980210ba21dc43f9800712da066c5428a7f0bc23ec41f1830d01ca4b1c34f89391266001c010896d0e8a11643b486f1051e2512029c7f323a6066c5428a830bc233e42508011251a01b4303402b951e29f4545800712da00ac0038403127a3acc9a188fb11ee001c1e595350dba2e2474e86708057001c1e591d3150a2a0c2f087f5094245143014021800e00044b5802b0002001c60580531c962a54542802115122a2c53e911b015d017638088ab1281014e0018a951512179c7808001000e01841b983cb00a61f3c43488fb01da1a7c9254053800222ec029809115e5014e003842f150a1bdc4a088ab167e302435085e111be49dc8bc867717b235dc022853916a500ae48288790056002c0198ec8805739440034021800e00044b5805300560f2c2018a1306220084879808f06ca4a5c718834d066611b40da82f504e1) (ReplayFast.packedGroup 6 0xbcc01f802f00df1c64229405f80022a0400385f1152229f45458a9332264b54639894318561bc4037891907d6604c34f8a7f294e03fc03a93352fee1e3202dc0011522201c1078a7d15162a4c17b808f0fe2016c48c800115222a0c02f8a47085e2a4c3d688d715123c5435c86bb12363a14048881d223637dc6728b3f0b2e331a048ca8b000e17f45478db9012249644fe8cdd051209fc267879081232d84172882a811f000421780070be22a4453e8a8b15261eb402d891912361a7c092808f15121ae4742805d04f20a248cb93830f1a29fc54788f11786483c023802f2a8e03fc0a183df1066548a047c0011526246c1d6891915222a2c3d680070bfa1cb44b7807d11e236e43b89255241e2f0caa38173005e0f7c73240419522004c7af8001002a201c107801314fa2a545458a9305ee010404787f11506246400088d702b5023e000842f15261eb448c815b0d5e1ac44b7891b00ba09e41449197270629fc5478bc311d600bc2e480838326008202ecb79246a275418283f72872483c1f581ec8083000400a82f7085e201c0098a7d152a2a2c549883f10ba239c2d483c51512056c37b891d1ad61cec08e9538802b00040098a7d152a2a2c54980070bfa29843f9801510a63564020891b024a017496a8dbb18e61cbcb13405d80022a4c6ac8a6110a6246c0928a9500823af43f980250e5a1ae490f8e8503de268c91a8a0105121fec7064025824a214c03e88f10ee21dd492a80431376272c4f889dd0d82009412c83bd07ee045c7e0401580022a2c53087f3002629f454a8a93000e17f454880150be20174540810725aa31cc4a18c2b32261bc4037891912361a7ca0c94a701fe01d46a1807c80eb36e474c87e080df001c2f887ad107e2354424885d19ba28d445982a7241e51d406e86d1029501760008007002a17c45488a8b14c21fcc0098a7d152a2a4c3d6842f00b6246448d869f075a049402e81ef151229fc35c8e85246a0a240cd82ad151e551c1ef80471d3203fc909814280bb00045498a8b12360eb43f989190d3e2a443d680070bfa1cb44b7807d11e236e43b89255241e551c1ef83f714fe011cccb8e3905fe3a6420c803f03260cca02dc00114fa2a2c54987ad107e2354424804714fe51d41fb9255042900560098a951eb600045488a8b14c21fcc54a8a930f5a001c21780151232246c34f815b0d5e1ac4036806f15050056000842f1516004c53e8a951526001c424885d002a247402d81ef151254e437b8e851bea047459f86592179016e548883f0f5a25bc0338074802b000454887ad0d3e056c03680748027000454a8a8b1526001c2fe89110026214c6ac869f12360eb4092801503f601742f8806928320c440a08a8f00b632441ac406980022a4c429891b0fd64b6c53f914900d2321490f871f128901a600092db14fe452454983b5085e083c09288532c4e233c7b0811b1505017600087eb1526458c3578a7f25b62a0496a8bfd0e1a2de4021401580022a4c54580131ab2214c48d81250fd62a5400385fd14c2010400a8a812d4a4b546dd85ab11423374b13872f013d005600080070bfa2a4c5458a950026298402085f11ab2214c48d8125075a1a7c45d842f002a25c40f78a891d921ae418884031db20e8c91a8141020a03fc5b78279151e00bc05980471c7204042bf82c4802b000400385fd15262a2c53080411ab2214c48d81250fd622ec488872d00ba2a0c40d8069004a43fc450801480d3356409288530fd6463cb138569046e1e4c10c8e4309fd017600085fd152601043f5885312363564396807d0ee61dd447785f1024a1a7c33090c526d23084648805d004a005202ec00118421cb42178a931ab204941d688530fd6463cb1385691f56233c3c982cd04324a64523864f010a3b040c180b080833564429891b024a45fc8b18e330d5e005491a8cdd17fa1c344cf40158fd60a2416b8793119e4a9c27c912e80272a2c54880130fe64b3c530401395224b3c000801315022a4454a8a8b15261eb4003801503de2a247648311008217c4034891b075a0174be38c9100a60e9202ec00114c22a4c547805d037e1ada02ec00115264b549c389190d7633745bc93e3151e52b402e812724b20fbc41640698002001c2f88311152620fc46a920d07420ad4be38987007e629c20d80dd054a17ca020c00115124f8c549815b0dee362c60493db123a2cfc663843320d50056000801315222a545458a93000e17f439680411232246c34f83ad283200542f8807d1b725f1c648945b332e0bfc71c8419007d005600081251526298454092d50f5a1abc38690a116f233744ec8015150601a492c8eb2802b263c18e87ad09da179c60f870707de10c46c98fd31846193c00a404180021cb45498a951516004c54092d51522001c2fe883f11aa212442e80410be20a941d08ee726d2261c041907f123a5b541d682b50749020e0008a930222644c06e982880832a4454a87ad008201d60348a82808324442e888051f71004e5488a8b259e29843f98001085e2a4454a8a8b1526298402081ef15123b249c38311080601d448c891b1c3e1aec1d69235074a066c07f8013151d01d60008a93107e235402387e102b6335c76c4041800229845488a8b15261eb400385fd0e5a010448c891b0d3e04940368a83003e01d403e8089148e)))) (q (q (ReplayFast.packedGroup 6 0x3167fe8a412039010e02180bd80962a52021c2f7001e01243ff89090dd216ec8e592cf1e02010c54a40b98da20132021c111001e019448487ff00861b4405c804d14fe29f45478e8316c20b844c98d8081731ffc07d404b950a10bc3a04049952a2a2445d804901722cc454280cf017a032c9d4941b01ae038c06a8c7521ea28a44a080c50f62012a067c00f0f0222ec35a8cd517b22474816828d151a2a049e293a913a2267c99389ab0ad64f9c301860902fa614a066c053314e20dc41a80dd054a09ac2a883c91d0102e62178049151202b6542874100d9012654a8049001e2a2404d962e81575c74547409b819a48ea024ca95085e03f40f7800f022e012405c809b019d012600780fd03de10bc08b80f9015a2c1c56e8a6f022a012472785f101562a82056c00f085e045cb17809b90ce040c2f880ad0136042c368802e81f3003c07e81ef085e3c0408b89090972202c874811501f229f45468a612e26248a07cc80b085e0c7408680f8822f5f6455d8a651282251459f8c5908ba219c7d68ab10fc6393c4fb4115960e2c243d48a6e821b1bdc3528c3f1811040e37b8867181263d41ef99970fc2073c1a08f53170a0f241d240fd801e03f40668a951512339491d9712819f02f406b8d6d019d04065408a8900da29fca0c87312da903f6007880d05ee2a545448ce52e26219c7d68f9e81f7219c7cf40f99212425c6d7888901fe5a6a07bc5d11022006409781e71ed244aa078c5f10d8a03b6063805308260f02075c2f706c63adc67e8243068611a403c8e2d2a41034e2f8840306223b6471c83a3020a04043d2826b290e00fc0698f448003000412640e980020c52073c0010dd90396000815081c70004bce40db800209d206bc0012ca90356000944281a7000478440cf80022c92066c00112e9032e0008ad4817f000457b40bd80022c7a05cc001161902de00083da816700041ee400f801e2a2a04cc6c5015e052c2a9854b04d60262057c5f105c502b62f88053015a08b434d40ad8136014cab29523074a09945c2802f0aa61b4434d40438dee010a055c09b00a65a6a007c0030002024c007949a81371b3443580b6801f01b404d800f11762a54013c7d90ede0cd49298a891ede446c7808df50ab2009c95087e3143e4d9a050c42f063a49dc34f84612d35003e00180010126003ca4d4099970a680a007c06d0132003c04d8a951176083c54087d927d6494c3b78f6f01424a841f89913132a0432050c7d90ede0cd49f58559006e0eec4f58f911239003e54a809b0142026403687d90ede3dbc19a93eb24a6235c17b896f11761cb454184d10c9637743f181d7133e15642808a1b0222003c2de8e9909fa5b1424b85cf0b9200bc0558a7d247a02b2055c3631d6e53f423440a582aa2a0a050c06d11aa024c224872d000e17f404d87d912322f8499a891b0512463c0678a948137024c54640998002026403680932a7a001ca4d9431151a026c53f8a95066a500c530908d01422a046038c4b02220eecc898e99123a0f7c083869f0d620c442f882b5016e46b401740a194fe0cd445d8a610e5a25bc050801f1506393c268864b14fa1f8c216894b148d028653f80a1183e179c47a80a514fa2e546f98309060e4702052c3df12de10bc18e842513ee291c3278f38814325bc2f886c5018e4cec82d87150ea200fa04fc0b5005d026e000837300da024c5468a612a7a2a5484692532862526c04c881d0e5a001c2fe809b15025b54a0c851d07ce4f3483f409b94c261a453e8335280622ec396809b2102124c04f801f150613443258ed70fc61b14044c94b0112291a04fc96f14c261a453e86610142291c00d864f1026131c73c91df0d8a1bc499d409bb0d229f419a9403211a22ec39681bf01362a0c268864b1bba1f8c1098500813725bca019253013e23d40508a470c9e4ec404d8c4b0f120edc48d40a192de5a8c3aa8424813f179c2f485eb0d8a25fc99d90a5185d026e479830d1d8247044d48b511cf22864971897e813301b446a8093152a2a345478a612e26584c4a0833b03be076ca938a3912362f444a183770b210256b518ec7084a540c75b886d05ea631a036c0011525005640285d100da0054a81829d11d5024e001801281230784466408f90b24e1203ac7072481017e41b88050ba2019c47381c7292d0176023886b1d325594368818f02c9016e41f804711a9010e70f86a5107e0532020c5e70e0e3acc6118ec1167e331a012c5e70e0e4e04a3c401592de201403685d120f2540a009c0010f5a001c2fe8a9315162a540098a7d002a083c02088bb10a6356434f891b00b617c4012842f18e61684a0c86f1290e529c0a5854b0aa603fc3d287e116fa00ba012c05b1ab2214c48d81251d7a1fac01280db0d723a1402e8043051227fc706405b9ab2214c48d81251d7a1fac8bf86af00b62de402e870d0085016e6ac86af1d7a214c3f58289050a4e0c5b888c911de23c43b992550086268c4e9904713ae14f46748329065a24fc7d04041802a083c0098a7d152a2a2c0038a910082016c083805f0fe22a0c03a822f000217c44038a930bfa1cb436285d10cc2149c48c800115022a4cc8992d5302631cc83f8a7f0de2156c0fe9487294e02fc07f8f4f04f501d60008a93000e20fc46a822f106a152c1d085f1100e1b142e888e72b2e) (ReplayFast.packedGroup 6 0x3aca02fca95001600940368a8d14fe017c54286ab18ca307c81887171239017e546800f02be029202bc9090db62f6a026d03109ae3e52024c17b152900f648895a68017003c02487ff004a026c026803d0e3204140058083018e08f436280d48017041438c803b001e002c2e880570d3e1b1c365837500da247444483ad07ae1d4c11e80730036017c0e9855680e71ffc7094057820a1c643ff80c704be23e447e8753091e36bc11988670212017a01ec04d0ffe015c04180730d8a1b2c1ba80cb111200f4078803e81071ffc47e87530be232e406e407380ae007400587ff00e600fc072842312120db404180c5013a02cc07f81430a56082c47f9494813b529ca4380ff0bc5020e0fc995480e71ffc2e4871501ae529c48486e901fe471c017405780161ffc2e8808300e60dd48e3805711ee23ec17482f332d62e24449408391fa2e2407640738ba21ffc039801b03a6020c47b8daf018a471c01780ff02860274a53407380ca033c01f821f00e6219c444887b0175033ea978715082207d40fe404d80161ffc067804d00721c6408280e301ba031c11e80d58d96035206ec47901b9038e0c581050e321ffc2e8866708a21fa43b28b8511120dd48d6841701c6239a026c0cf0ffe0134065803d007e03b407286cb06ea2224078c2e911ca1d5c47340ed91fa66ac3a940e58ffe00fc21180cb0016035c05980ff0286082c8aa88ff0f9a3bbc04583aa81671ffc444874d0586666c17482bf11fe02cc1d1403d80161ffc01e85c90e2a037406b86cb06ea22248e38057053223ec071c29b0521037647c88fd0ea613ac1008f3c81af529ca4380ff01ab082cb9d988681971ffc23c80cb007e07e410f87cd11124554365814281971ffc2e487150196080c1ba40cb8ffe0724a5380ff11110136067800b0ffe17443338451009a020c47b88fd1b5e471c0628375005e1fa40a1809d8e2a155a041cb8901a9013633385d10ffe37ec46e801909c214c401f81f9043e0bb43d081f0801701340658083031a1c642038105001605ac5c283110139020e4b787ff0106064c06b40cb92de1ffc0ca80cb01060374363925106e903760828719018e097c47e820a810725bc3ff808301af222447188e50b9e3ad2041c96f0d960f2418d82bc809b25bc48486e90be21b14041804d2f8e559406397b1007e1bac177836f08d103563ff889302e9026e54a8049004a1cb40078781117601b453f809b150250641f380d50bfa246cc8996d5272215b483f40d587ce01b45428c650c82246cc8980d527224c9a04dca7f001e1ffc4b78053151e026c523864f2f3e29f448892cf14c20354484806515061f2c0eb82010c223f6c16684b31a061f2206ac0d500d9026e036800f0106026cb9f80d5950a1e141708c651d5662d476082251f6a4022067c9090dd217c4362866320ca188c80b806f00ee3eda04dc5d112de3b1c365925d06e9020e36285f112de1ffc8af90650e323b52029c96f0ffe3ff443398b325f637fc80b4049952a020c0248025001e2a140368a8d0f0a1904c5a8ec100422a049d4822504f20ee41ba891b10a24e4454783df020e014c06780ec80432a341b9842f01362a3c01087a914c1033ec538752819b174408740cb92de5a8c0ca8ec70e2a1c641ba8391007d02fe53587a915e5026e43380592f620332010c80d00421b2c444832a8107020c54a408992de203417b80790085020e0248025010601b4b9f872d11762a145468a7f0f0a2a0cc5a8c7d18ca13448188ec11afe1f944cc8b51135200346c789bf143e0ed484385bd123613f414084950a220e2a041c049004a020c0369419150a2a345408a7f0f0a0f9c3209913123631f49c8800c8107020c036406b92de202c2e8886700860ae40c6871905ea01aa041c96f001e202c2e88a85151a29fc3c28641316a3b0463e822504f20b841ba8a8f0086063438c876880d70dd43b44049952a0094007815f009201ac5468a832e263554547406b8be22424078886712260a94bb64049809201b45408a7f28325b5448d8c0707ce10fc2b6991304e5012601286c5001e057c39688bb0092007c0358a95151a29fc5418a6118fa40c426887e51c9e192c3f1808914f901ae4b786c50be22424063804d007e0bbc04197b1111201ac489943500de0dbc2378469081e55943ae874b0976160c2a381fc80df2424279406b92de013436285f1018e00fc177808312de222403585cf2dd901aeab2802f04ba13a2026c6c50be2172438a8c71290e22242a1834880930094362800f009201340108a952ea629fa010c2f712de0844444819306360082026c80d06621b142f88909008601bc2dd404985ee203419886c502be0d8c024819503260d6a024c96f06363adc237404390ce3b52012ca89009222ec0218a9500da1eb43528f0117b2009470f4043952a01240268043001e1ffc035804d0086026a026ca95001e012402689090be2010c76497c7045d013654a804d0086003c02487ff013601ae05f80d700d62444072409b950a353c540404d952a003c02486e9121216ec36885f100ca010c080809b0099010e544804300d902f66bb822a8087010c05e40b98ffe3ff443380c5008e20d452088f72aae1e9c5a581aa8087010c00780491212031406580b91c3e20fc0e240b980ca24242f881c501722222065c0431d91)) (q (ReplayFast.packedGroup 6 0x763888ff280372de472d8090803300145468a7d1522400453f401581de002e0028a95151a2a4488d8d4a800b002c002800904d20062002c019001600249678a612216002c0048019000a4b3c4b7834f007606540038d45002a198c227801f01c246f403b803f005e172417a91730eda3fe46da40058016029c54480050016006400492cf151201b45308361040e10bc488834f03de29fc54a83110a3242c4ac78f0104025d1c27186a900aa3fbc0038a8b00f60f8402e854d00b62ee4a564019806a00740058009069e2a545468019040e00b417b896f00360224198880d151e009c5f583df08de11a406d8193016e23b4805401b80160d3c00e8019005a25bc004820705ee01e45238a9500da2a340038a8b286206c47b79403066a006c37887070e2217c43628c4b267604440cf8e9908263b54027822901d5006e327872d001622ec46b8a8309a21f8c0548df880332a54546801d0e5a002c004831d1176028c0108a811eea0d740128019150613443f2864b0fc6006c38793a918310096005802115020d747ba80a3152a2a3400e872d00120c7445d8007151606c40128a8309a2192c3f1801b0e1e500c60c40258cc6033440881e70db603da010c0a3152a01b4546801d0e5a002c004831d1176009453087e7007200f43c28a850c823cdc81898b500423b0453f8c7d16a226ec02086f12d462a0c26893c32f6a14045bc8dbd210e085c1da830d315a0e1a020ca95151a00744a08c9b00d65c4a01ec00b12de028c004831d02be2a0c01e801a807300744b78a95000e00e401ec6f10e0e1b148af40399516001c546800b003a028c54a806d00120c7400d8a831d8e00e434f98ec8037192c00d403992de0252013c40322b100964b782f700160024562923f032a3adc82685c9101a001c331876d1ff25b1200ec00b069e22ec0538f01152a2a245468d43004a2a2c0138207148e0bdc4068039003a2a0c12584d10fca1f8c6fc81d7128a02043de8b3f198500e60058a8d004e22ec54a80251516081c4068a890072242425c90e9015500e6544806d0096029a013ca891a862a54780800b00120c74051802700362a0a013c8bb152a00945458a890016029c2178009069e202c056890903aa12e433295171fb63b24a1090b0804b009c036401b8fc60572005c035152a009400d8f5b0015009654a842f00720dcc02180490f5a002c45d80252ed2179c3838c2300823b0460f8b3f257239e415089f7017a2d4201cc01b008601243d6800b1176009454a976928ea179c3838041150a091c9ba806c804b002c02180a3117601b4bd68f371509006e02180490016003c00d803906220094bb4805706e22a54488921d183d009601c801b00922444021800f0016009401e8a95001e5cfc8dc8e78807b1ffc6fd89110ba2199c2cc8451007a025c20b921a8073006c54a851d0015006e021800f00921ffc005802512de4b3c01d804d00720634206801b0cda014c18880b900ce1a740738c890b9e15f43b592e502ce285a033c18d12de45f45cc81632d35014e021800f004a012401d800b00a629fc54a806d0bce01c45428657148d006e00780250092010c4b7803b009a1034967801b0ffe17440e980670172223c5274067804a003c024803b0086002c029806702222a5453f806d00e35da42f38a85151e0b8460f8eb305760032033c00f004a01244b7888900cd013648887ff007a108c02a866d007e138c2d295a30ec61dac4718135111100ee967896f032a0d946a2804d0076103404b807908d6413c17a81370a3202da026c9110ffe00fca8580550b92080427188e32e8e2224038904e808701340218f5f0015015e3ff8dfa809b003c02b80488087012400786e9004a25bc021818d009a015c03982b1080e55941674073801e00940248043009a015c039836f00da063401c803b12de1ba43ff80830db6022c41f891b075a11c423588db02d231c2045c06512121ffc0d1901709ca0942041c889013d01ce00780250092010c02b804d00da51d40078025009225bc0059013107e29f448d83ad0dd60f7c5cf8176809b06344b786e912121ffc3318057009a472c91f8ca90b750136331803900ca24243ff801f009a2d9427587cb20ca43940d1948101b1013633189090ffe2f6c02681670839017e3258ab080af1ffc9678072808700944b7800f00921ba43ff800b0086015c02f80832aca071444486db03260ccc04d803f11b631c437885a5333e0b1c47f8911011659ec1d1408380be003c02480250016015c3ff807306de0124012800f12de1ffc0368ed5107e222448d8193075a11ac649847080e7242448891cd21a6240c8948fda80bf003c0248065004a002c02b97e512de1ffc17b88eb0b9200fc0fc87cd098e39e454a405792de1ffc02b88fd21ca419405a40578ffe1f2402b85a50ce1015e331819512de5854785804d0b92224c6f0404d92121ffc80b80571cbd0126005804900be002c012800f0f0213b40af8a9500da2a345408a850d561c1c6328c1f277a45841f783f10099006640585d10cce033400c83671f7e504c0178191090d017e54a805f00160094007806d151a0554541808300e5026e238846d08060dba041c025001e0ac44b7837301064dd441f88628107057c4b7842f017e219c43140739016010c0af84ed12de2a149ba883f0386) (q (ReplayFast.packedGroup 6 0x2ff4603800f0de21c1c4d48007151617c450c86c52bea04ac53f8a8f28ba052a006c00b000a00040018013152a2a44540806d17fa005453082db002e006c6038c211332271c006806500322a0c0838011322630a4157400d800a2a440018a9500022a045fe806d150a1e149e286412766003200cc311001624440018a95121200642ba89028037000c54a800515220004540806d136a6254a0c893f1fa9005e0028a9100022a04001806d08ca41549ca4015800a2a440018a9500022a045fe800b002601b46038c2116a2003c0838a7d045e3d6c4a18945130a544c82a86f1150a29fc3e08109015e540c019400f9726002e0288a95001e2a54036800b063a00140008b45151a2a045489059150a375c5ff83ef05a24f14030400b80da00140228a91151a0aac547890900022a040058bff07be0f9c53f831105d617c4362802732da240a007c001000a098c546400181de01b454a8015001200142178a91002e081c0008007150a0b4400d937524f6458c5ac4001840e001454880090002003c00e8909006e29fc8b18020803b000410386630bfa00145488a610ff20654007800912220d3c3968a8b10a6007400f8a83103646f406f864b239a01fc19e8d590d3e246c95c83ad00fa4a646dc999b004900765458001040e0654002800f001224441a7801d14fe3114858851905f60804ab2807b2e8e12d42a08fde803b003c000834f001200743318005232e3c1434f86b10d5e431401485851f6a307a00ec6630d8a431401487150b8a39c200bc00f002e2e4c0034017801e07ec48895f30bfa003c96d8a7f000a2a44545916300d2356200aca95003a005c0078093000a00043968a91148e298432787f900222a0c03288010f0a2a1463298b50046216c92d806303ae542c53e40118c9e00bc00880151f8a247408f81230c1900566108011002a00ac5bc803116a2250c8a381a480571c44015401d802e003c0498005000210bc00e8a91152a179c383894122c6415453f98f508f62a1401a807b00de29f434f83f2806f198c0ca891106ca0bec858840f040201ea01ac365000206540078093000a0194331801f01be46f403f803505f6091403d840e806b017c95c401d8002065400b800f012600145488a9514c21fe461080371506192c00d8a7d1d7a37cc4cf801d0f0a2a14c5a81e5001a29fc13c885b21fe0dd448d9055075a00d200ec00515222a5400b8c21001e024c00d8a7d1be63af45a889cb1376000433189090be21b14311806f00ee06842b98279039600740c48d36803b29f40028a9128ea29fc1fb900725363f0200dc00515223084000800f003629fc00e85f7150a24240104037800a2a4453087f9001e024c000872d09da01943c28a850c823194c5a80230c02216c53f8063003629f201ac04702ca473a010c9110be21b14869806e80370d944888195188a146417d90b12aca080436397470ea6104200bc005085e006c5488a95148e193c6108017183e1c1c8b18f3900ea2cfc4fb4017800a2a445238c210c9e003c0498803041e000439687ad085e2e4c53e8ebd1be6021cbcf8037134626a453f89d91432005c541918d224a2e7c19683df03ae07b42758e4d035a06a44a08cdb19e21bc45428099151d005e0028a911d7a30846f9899f1382263404384ed00ca005c54280b1316a38aa00dc00f0126001400080f317262a4454a8a7d1506192c6108ebd1be626a450c801b011e458c9688c1f04b618fa00dc0051522003c049800101e62e4c53e8a9515063af43258c211be626644df89a313ae1fdc107842f006a04b43c28a8514fe4f0cc5a802120aa006a01ac3691006472c362806f01a206cc17890e4805f216c16b891b05123d5a00dcebd275e006a00ac8590b6624642b485be800301b40778005001e10bc54a801500122a24548911b005e081c8858035150619bc61487f71aa600041ef87410d3e2a2c9d58a850bea3b9a01ac00f01ea04fa017d11b000a2a445448015069e2a5421780a3005e2a0c6a98a6d128a1ae435d816d028a3e2442d80e8805f028c88d8a89002a00247808005152a003c21783e10e82427c5428ce5128a2cfc34f86650be241541ef8f61218a07bc7648e1501420e6406940159e02001454a800f085e024c5448a91223637d459f8741150a019454187f714da4a8400a885b0226246a00cc909032d005690f8b511af22de2007c06d151a0054007802f0fbe030c0028045152a0aac547801920b200246a581a70e221c3c01a8942803300540618005008a00bc54a82ab151e003c53f8019040e065401c82eb0cc6030c002804512122a542f886c50076104c541881919763afc2d6403b8be21b1484d401980120c74107801915060c5c01cca85206205846a540198fbe622a007c015000a030c1758a8d005e00540618a9517fe00145a290591282054c1558a8f0032003c387943f006a29f45168e3f12460c9c5a889a314c22a0c4bf912500420c5c2f5808d11ea5da43da403587be0dcc217831d062251644fb91b1107e016441a803f0a960414b4d4019801e00bc00a800501862d145468a95003229fc82c8bff22c625041ef83fb07f21c3ca1f85f7150a17c43628b6d1506192c2688b691d221efc3bd807f010a075caaf8342805f00145484027818e0096209803e80430da40ca80c110e6473c1ba83c902c9) (ReplayFast.packedGroup 1 0x160014000806d00062a045488a95001a0d3c00480a71eea00b448881fb01922a0c3258c2104ee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h58 h59 h60 h61 h64 h90 h107 h113 h119 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3635,Z939,Z939⟩,Z1555,Z2126⟩,⟨⟨(R u43 Z478 43),Z2794,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u6 Z1067 6),(R (R Z4050 u26 26) u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2303⟩,⟨⟨Z618,(R u121 Z2944 121),Z618,Z618⟩,⟨(R Z1215 u72 72),Z4138,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1823 u164 164),Z2390⟩,⟨⟨(R Z761 u8 8),Z3320,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1445,(R u70 Z1951 70),Z2541⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2703,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),Z3743,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1579,Z2165⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z2814,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u70 Z1102 70),Z4069,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2330⟩,⟨⟨(R u6 Z650 6),Z3195,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1328,Z4157,Z1328,Z1328⟩,Z1841,Z2424⟩,⟨⟨Z792,Z3384,Z792,Z792⟩,Z1471,(R u71 Z1997 71),Z2586⟩⟩,⟨⟨⟨Z368,Z2754,Z368,Z368⟩,⟨Z997,Z3866,Z997,Z997⟩,(R (R Z1612 u64 64) u160 160),(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨Z560,Z2866,Z560,Z560⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u66 66),Z2351⟩,⟨⟨(R u7 Z688 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1368,Z1879,Z2463⟩,⟨⟨Z858,Z3469,Z858,Z858⟩,(R Z1504 u26 26),Z2039,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2776,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,(R (R Z4032 u26 26) u90 90),Z1035,Z1035⟩,Z1629,Z2260⟩,⟨⟨Z579,Z2904,Z579,Z579⟩,⟨(R Z1187 u8 8),Z4107,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1778,Z2372⟩,⟨⟨(R u71 Z726 71),Z3294,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1395 60),(R u6 Z1915 6),Z2481⟩,⟨⟨Z907,Z3522,Z907,Z907⟩,Z1535,(R u57 Z2070 57),Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u67 67),Z3642,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1564,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨Z486,Z2801,Z486,Z486⟩,⟨(R u6 Z1074 6),(R (R Z4055 u26 26) u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2309⟩,⟨⟨(R Z627 u69 69),(R u121 Z2980 121),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1232 57),Z4142,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,(R u43 Z2395 43)⟩,⟨⟨Z771,Z3327,Z771,Z771⟩,(R (R Z1452 u61 61) u157 157),(R u7 Z1965 7),Z2560⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2721 u61 61) u181 181),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3756,Z981,Z981⟩,Z1584,Z2169⟩,⟨⟨Z535,Z2819,Z535,Z535⟩,⟨(R u7 Z1113 7),Z4073,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1718 u2 2),Z2334⟩,⟨⟨(R u70 Z661 70),Z3199,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4163,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1847,(R Z2433 u107 107)⟩,⟨⟨(R u1 Z804 1),Z3390,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),Z2011,(R Z2591 u113 113)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2758,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z4017,Z1001,Z1001⟩,Z1616,(R u43 Z2230 43)⟩,⟨⟨Z564,(R (R Z2881 u64 64) u184 184),Z564,Z564⟩,⟨(R u71 Z1153 71),Z4093,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u43 Z1748 43),Z2358⟩,⟨⟨(R u7 Z697 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1372,Z1884,Z2467⟩,⟨⟨Z875,Z3488,Z875,Z875⟩,Z1510,Z2045,(R (R Z2641 u113 113) u119 119)⟩⟩,⟨⟨⟨Z425,Z2781,Z425,Z425⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1635,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨Z590,(R Z2909 u119 119),Z590,Z590⟩,⟨Z1193,Z4112,Z1193,Z1193⟩,(R (R Z1797 u67 67) u107 107),Z2378⟩,⟨⟨(R u71 Z732 71),Z3304,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,(R u6 Z1923 6),Z2485⟩,⟨⟨Z916,Z3546,Z916,Z916⟩,Z1539,(R u57 (R u43 Z2078 43) 57),Z2657⟩⟩⟩,⟨⟨⟨⟨Z161,Z2692,Z161,Z161⟩,⟨Z952,Z3661,Z952,Z952⟩,Z1569,Z2156⟩,⟨⟨(R Z495 u3 3),Z2805,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1086 70),(R (R Z4059 u26 26) u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1687 u113 113),Z2317⟩,⟨⟨Z633,(R u121 Z3040 121),Z633,Z633⟩,⟨(R u121 Z1255 121),Z4147,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1832,(R u43 Z2401 43)⟩,⟨⟨Z778,Z3353,Z778,Z778⟩,Z1456,(R u7 Z1973 7),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z2726 u61 61) u181 181),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3816,Z985,Z985⟩,Z1589,(R u43 Z2188 43)⟩,⟨⟨(R Z552 u140 140),Z2824,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u7 Z1122 7),Z4078,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,Z2339⟩,⟨⟨(R u70 Z670 70),Z3203,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1348 u59 59) u155 155),Z1851,Z2439⟩,⟨⟨(R u65 Z824 65),Z3417,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,Z2022,Z2606⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2762,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1621,Z2234⟩,⟨⟨Z569,Z2896,Z569,Z569⟩,⟨Z1170,Z4097,Z1170,Z1170⟩,(R u43 Z1754 43),Z2362⟩,⟨⟨(R u7 Z704 7),Z3256,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,Z1892,Z2471⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3496,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1522,Z2054,(R Z2645 u119 119)⟩⟩,⟨⟨⟨Z448,Z2785,Z448,Z448⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2276⟩,⟨⟨(R Z601 u5 5),(R u57 Z2927 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,Z1801,Z2382⟩,⟨⟨Z745,(R Z3311 u124 124),Z745,Z745⟩,(R (R Z1427 u90 90) u124 124),(R u70 Z1938 70),(R u57 Z2493 57)⟩,⟨⟨Z925,Z3599,Z925,Z925⟩,Z1544,(R u121 Z2096 121),(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2698 u124 124),Z187,Z187⟩,⟨Z963,Z3670,Z963,Z963⟩,Z1573,Z2160⟩,⟨⟨Z512,Z2810,Z512,Z512⟩,⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R Z2326 u125 125)⟩,⟨⟨(R u6 Z642 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1261 121),Z4152,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1836,Z2412⟩,⟨⟨(R Z787 u72 72),Z3376,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,(R u7 Z1978 7),Z2580⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z2750 u119 119) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3823,Z992,Z992⟩,Z1595,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨Z556,Z2832,Z556,Z556⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,Z2343⟩,⟨⟨(R u70 Z677 70),(R Z3208 u125 125),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1357,Z1869,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u65 Z835 65),Z3441,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,(R Z2033 u8 8),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2767,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1027 u5 5),Z4027,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,(R u60 Z2240 60)⟩,⟨⟨Z575,Z2900,Z575,Z575⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,(R u43 Z1763 43),Z2367⟩,⟨⟨(R u71 Z717 71),(R (R Z3261 u119 119) u125 125),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1385 60),(R Z1902 u69 69),Z2476⟩,⟨⟨Z900,Z3505,Z900,Z900⟩,(R Z1530 u90 90),(R Z2062 u72 72),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z2790,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,(R u1 Z1649 1),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z610,(R u121 Z2933 121),Z610,Z610⟩,⟨(R Z1210 u72 72),Z4122,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1812,Z2386⟩,⟨⟨Z752,(R Z3316 u124 124),Z752,Z752⟩,Z1433,(R u70 Z1946 70),(R u57 Z2502 57)⟩,⟨⟨Z931,Z3611,Z931,Z931⟩,Z1549,(R u121 Z2109 121),(R u60 Z2665 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2677,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3637,Z942,Z942⟩,Z1561,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z480,Z2796,Z480,Z480⟩,⟨(R u6 Z1069 6),(R (R Z4051 u26 26) u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),Z2304⟩,⟨⟨Z619,(R (R u121 (R Z2945 u113 113) 121) u125 125),Z619,Z619⟩,⟨Z1216,Z4139,Z1216,Z1216⟩,(R Z1824 u164 164),Z2392⟩,⟨⟨(R Z763 u8 8),Z3321,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1449 u157 157),Z1952,Z2544⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2704,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3746,Z978,Z978⟩,Z1581,Z2166⟩,⟨⟨Z527,Z2815,Z527,Z527⟩,⟨(R u70 Z1103 70),Z4070,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2331⟩,⟨⟨(R u6 Z651 6),Z3196,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1334,Z4158,Z1334,Z1334⟩,Z1842,(R Z2429 u107 107)⟩,⟨⟨(R u1 Z795 1),Z3385,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),(R u71 Z1999 71),(R Z2588 u113 113)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2755,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3868,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),(R u43 Z2227 43)⟩,⟨⟨Z561,Z2869,Z561,Z561⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1744 u66 66),Z2353⟩,⟨⟨(R u7 Z691 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1369,Z1880,Z2464⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3470,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,(R Z1506 u26 26),Z2040,Z2628⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2777,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1037,Z4033,Z1037,Z1037⟩,Z1632,Z2262⟩,⟨⟨Z580,(R Z2906 u119 119),Z580,Z580⟩,⟨(R Z1189 u8 8),Z4108,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1784,Z2374⟩,⟨⟨(R u71 Z727 71),Z3298,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R u6 Z1918 6),Z2482⟩,⟨⟨Z909,Z3524,Z909,Z909⟩,Z1536,(R u57 Z2072 57),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2685,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z949 u67 67),Z3644,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1565,Z2148⟩,⟨⟨(R u43 Z487 43),Z2802,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u6 Z1076 6),(R (R Z4056 u26 26) u90 90),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2311⟩,⟨⟨(R Z628 u69 69),(R (R Z2998 u90 90) u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1234 57),Z4143,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,Z2396⟩,⟨⟨Z772,Z3328,Z772,Z772⟩,(R (R Z1453 u61 61) u157 157),(R u7 Z1967 7),(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2722 u61 61) u181 181),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3757,Z982,Z982⟩,Z1585,(R u43 Z2181 43)⟩,⟨⟨Z538,Z2820,Z538,Z538⟩,⟨(R u7 Z1116 7),Z4075,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,Z2335⟩,⟨⟨(R u70 Z664 70),Z3200,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4164,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1848,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z806 1),Z3412,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),Z2016,(R Z2592 u113 113)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2759,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,Z1617,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨Z565,(R (R Z2883 u64 64) u184 184),Z565,Z565⟩,⟨(R Z1158 u119 119),Z4094,(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1749,Z2359⟩,⟨⟨(R u7 Z700 7),Z3243,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1373,Z1886,Z2468⟩,⟨⟨Z878,Z3489,Z878,Z878⟩,Z1511,Z2048,(R (R Z2642 u113 113) u119 119)⟩⟩,⟨⟨⟨Z428,Z2782,Z428,Z428⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1636,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨Z592,(R Z2910 u119 119),Z592,Z592⟩,⟨Z1194,Z4114,Z1194,Z1194⟩,(R (R Z1798 u67 67) u107 107),Z2379⟩,⟨⟨Z735,Z3305,Z735,Z735⟩,(R (R Z1423 u90 90) u124 124),(R u6 Z1924 6),Z2486⟩,⟨⟨(R Z919 u3 3),Z3550,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1540,(R u57 (R u43 Z2080 43) 57),(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z2694 u124 124),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3663,Z954,Z954⟩,Z1570,Z2157⟩,⟨⟨Z501,Z2807,Z501,Z501⟩,⟨(R u70 Z1089 70),(R (R Z4061 u26 26) u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2320⟩,⟨⟨(R u6 Z635 6),(R (R Z3050 u107 107) u124 124),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1257 121),Z4148,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1833,Z2406⟩,⟨⟨Z781,Z3372,Z781,Z781⟩,Z1457,(R u7 Z1974 7),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2736,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3817,Z986,Z986⟩,Z1590,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R Z553 u140 140),Z2829,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,Z2340⟩,⟨⟨(R u70 Z673 70),(R Z3205 u125 125),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1350,Z1852,Z2444⟩,⟨⟨(R u65 Z826 65),Z3420,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,Z2023,Z2607⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2764,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1019,Z4024,Z1019,Z1019⟩,Z1622,(R u60 Z2235 60)⟩,⟨⟨Z570,Z2897,Z570,Z570⟩,⟨Z1172,Z4098,Z1172,Z1172⟩,(R u43 Z1757 43),Z2363⟩,⟨⟨(R u7 Z706 7),(R (R Z3258 u119 119) u125 125),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1381,Z1895,Z2472⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3498,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1523,(R Z2059 u72 72),(R (R Z2646 u113 113) u119 119)⟩⟩,⟨⟨⟨Z451,Z2786,Z451,Z451⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2278⟩,⟨⟨(R Z602 u5 5),(R u57 Z2928 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1202,Z4118,Z1202,Z1202⟩,Z1804,(R u43 Z2383 43)⟩,⟨⟨Z746,(R Z3312 u124 124),Z746,Z746⟩,Z1428,(R u70 Z1940 70),(R u57 Z2496 57)⟩,⟨⟨Z926,Z3602,Z926,Z926⟩,Z1545,(R u121 Z2098 121),(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2699 u124 124),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u148 148),Z3689,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1575,Z2161⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z2811,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R Z2327 u125 125)⟩,⟨⟨(R u6 Z644 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1263 u90 90),Z4153,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1837,Z2416⟩,⟨⟨(R Z789 u72 72),Z3378,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1465,(R u71 Z1988 71),Z2581⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z2751 u113 113) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3824,Z993,Z993⟩,Z1601,Z2223⟩,⟨⟨Z557,Z2859,Z557,Z557⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2345⟩,⟨⟨(R u70 Z679 70),(R Z3209 u125 125),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1359,(R Z1874 u5 5),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z840 u113 113),Z3443,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1497,(R Z2034 u8 8),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2768,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1031,Z4028,Z1031,Z1031⟩,Z1626,Z2241⟩,⟨⟨Z576,Z2901,Z576,Z576⟩,⟨Z1181,Z4104,Z1181,Z1181⟩,(R Z1769 u3 3),Z2368⟩,⟨⟨(R u71 Z720 71),(R (R Z3263 u119 119) u125 125),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,Z1905,Z2478⟩,⟨⟨Z902,Z3506,Z902,Z902⟩,(R Z1532 u90 90),(R Z2063 u72 72),Z2650⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z2791,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z612,(R u121 Z2934 121),Z612,Z612⟩,⟨(R Z1212 u72 72),Z4132,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1817,(R u43 Z2387 43)⟩,⟨⟨Z755,Z3317,Z755,Z755⟩,Z1434,(R u70 Z1947 70),(R u57 Z2503 57)⟩,⟨⟨Z933,Z3613,Z933,Z933⟩,Z1550,(R Z2112 u107 107),Z2666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2679,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z945 u67 67),Z3639,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1562,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u43 Z481 43),Z2797,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u6 Z1071 6),(R (R Z4052 u26 26) u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨Z622,(R u121 Z2977 121),Z622,Z622⟩,⟨(R u57 Z1229 57),Z4140,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1825 u164 164),(R u43 Z2393 43)⟩,⟨⟨Z768,Z3323,Z768,Z768⟩,(R (R Z1450 u61 61) u157 157),Z1958,Z2547⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2706,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3749,Z979,Z979⟩,Z1582,Z2167⟩,⟨⟨Z528,Z2817,Z528,Z528⟩,⟨Z1105,Z4071,Z1105,Z1105⟩,(R Z1715 u2 2),Z2332⟩,⟨⟨(R u6 Z653 6),Z3197,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1336,Z4160,Z1336,Z1336⟩,Z1844,(R Z2430 u107 107)⟩,⟨⟨(R u1 Z798 1),Z3386,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),(R u71 Z2002 71),(R Z2589 u113 113)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z4015,Z999,Z999⟩,Z1614,(R u43 Z2228 43)⟩,⟨⟨Z562,Z2875,Z562,Z562⟩,⟨(R u71 Z1148 71),Z4090,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u66 66),Z2356⟩,⟨⟨(R u7 Z694 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1370,Z1881,Z2465⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3471,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,(R Z1507 u26 26),Z2042,Z2629⟩⟩,⟨⟨⟨Z417,Z2778,Z417,Z417⟩,⟨Z1039,Z4034,Z1039,Z1039⟩,Z1633,Z2264⟩,⟨⟨Z581,(R Z2907 u119 119),Z581,Z581⟩,⟨Z1190,Z4109,Z1190,Z1190⟩,(R (R Z1794 u67 67) u107 107),Z2376⟩,⟨⟨(R u71 Z729 71),Z3299,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R u6 Z1920 6),Z2483⟩,⟨⟨Z911,Z3525,Z911,Z911⟩,Z1537,(R u57 Z2074 57),(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2686,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z950 u67 67),Z3645,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1566,Z2152⟩,⟨⟨(R u43 Z490 43),Z2803,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u6 Z1077 6),(R (R Z4057 u26 26) u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),Z2313⟩,⟨⟨(R Z631 u69 69),(R u121 Z3036 121),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u57 Z1235 57),Z4145,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1829,Z2398⟩,⟨⟨Z775,Z3351,Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),(R u7 Z1968 7),(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2724 u61 61) u181 181),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3810,Z983,Z983⟩,Z1586,(R u43 Z2183 43)⟩,⟨⟨(R Z550 u140 140),Z2821,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u7 Z1118 7),Z4076,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,Z2336⟩,⟨⟨(R u70 Z667 70),Z3201,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4167,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1849,Z2435⟩,⟨⟨(R u1 Z808 1),Z3413,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2017,Z2594⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2760,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z4019,Z1003,Z1003⟩,Z1618,(R u43 Z2232 43)⟩,⟨⟨Z566,(R (R Z2884 u64 64) u184 184),Z566,Z566⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,(R u43 Z1751 43),Z2360⟩,⟨⟨(R u7 Z701 7),Z3244,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1374,Z1889,Z2469⟩,⟨⟨Z884,Z3491,Z884,Z884⟩,Z1516,Z2049,(R (R Z2643 u113 113) u119 119)⟩⟩,⟨⟨⟨Z434,Z2783,Z434,Z434⟩,⟨Z1048,Z4039,Z1048,Z1048⟩,Z1637,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z596,Z2911,Z596,Z596⟩,⟨Z1196,Z4115,Z1196,Z1196⟩,Z1799,Z2380⟩,⟨⟨Z739,Z3306,Z739,Z739⟩,(R (R Z1424 u90 90) u124 124),(R u6 Z1925 6),Z2487⟩,⟨⟨(R Z921 u3 3),Z3555,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1541,(R u57 Z2081 57),Z2659⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z2695 u124 124),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z957,Z3665,Z957,Z957⟩,Z1571,Z2158⟩,⟨⟨Z503,Z2808,Z503,Z503⟩,⟨(R u70 Z1091 70),(R (R Z4062 u26 26) u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,(R Z2323 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3158,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1258 121),Z4149,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1834,Z2410⟩,⟨⟨Z784,Z3373,Z784,Z784⟩,Z1459,(R u7 Z1976 7),Z2578⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3818,Z987,Z987⟩,Z1592,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨Z554,Z2830,Z554,Z554⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1730,Z2341⟩,⟨⟨(R u70 Z674 70),(R Z3206 u125 125),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1353,Z1860,Z2450⟩,⟨⟨(R u65 Z830 65),Z3425,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2025,Z2610⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2765,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,Z4025,Z1022,Z1022⟩,Z1623,(R u60 Z2237 60)⟩,⟨⟨Z572,Z2898,Z572,Z572⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,Z1758,Z2365⟩,⟨⟨(R Z709 u143 143),(R (R Z3259 u119 119) u125 125),(R Z709 u143 143),(R Z709 u143 143)⟩,(R u60 Z1382 60),(R Z1900 u69 69),Z2473⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3500,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,(R Z1528 u90 90),(R Z2060 u72 72),Z2647⟩⟩,⟨⟨⟨Z454,Z2787,Z454,Z454⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2280⟩,⟨⟨Z607,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z607,Z607⟩,⟨Z1204,Z4119,Z1204,Z1204⟩,Z1806,Z2384⟩,⟨⟨Z749,(R Z3313 u124 124),Z749,Z749⟩,Z1429,(R u70 Z1941 70),(R u57 Z2497 57)⟩,⟨⟨Z928,Z3603,Z928,Z928⟩,Z1546,(R u121 Z2100 121),Z2663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2700,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u148 148),Z3690,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1576,Z2163⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z2812,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,(R Z2328 u125 125)⟩,⟨⟨(R u6 Z647 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,Z1838,Z2418⟩,⟨⟨(R Z790 u72 72),Z3380,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1466,(R u71 Z1991 71),Z2582⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3825,Z995,Z995⟩,(R (R Z1609 u64 64) u160 160),(R u43 Z2224 43)⟩,⟨⟨Z558,Z2862,Z558,Z558⟩,⟨(R Z1132 u151 151),Z4085,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1741 u66 66),Z2346⟩,⟨⟨Z682,Z3211,Z682,Z682⟩,Z1365,(R Z1875 u5 5),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z845,Z3445,Z845,Z845⟩,(R Z1502 u26 26),(R Z2035 u8 8),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2770,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,Z1627,(R u60 Z2242 60)⟩,⟨⟨Z577,Z2902,Z577,Z577⟩,⟨(R Z1184 u8 8),Z4105,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1773,Z2369⟩,⟨⟨(R u71 Z721 71),Z3292,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1393 60),(R u6 Z1912 6),Z2479⟩,⟨⟨Z903,Z3517,Z903,Z903⟩,(R Z1533 u90 90),Z2064,Z2651⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z2792,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u6 Z1063 6),(R (R Z4048 u26 26) u90 90),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z613,(R u121 Z2937 121),Z613,Z613⟩,⟨(R Z1213 u72 72),Z4134,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1820 u164 164),(R u43 Z2388 43)⟩,⟨⟨Z758,Z3318,Z758,Z758⟩,Z1439,(R u70 Z1949 70),(R u57 Z2505 57)⟩,⟨⟨Z935,Z3632,Z935,Z935⟩,Z1552,Z2117,(R u60 Z2667 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u67 67),Z3641,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1563,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u43 Z484 43),Z2800,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u6 Z1073 6),(R (R Z4054 u26 26) u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2307⟩,⟨⟨Z625,(R u121 Z2978 121),Z625,Z625⟩,⟨(R u57 Z1231 57),Z4141,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,(R u43 Z2394 43)⟩,⟨⟨Z769,Z3325,Z769,Z769⟩,(R (R Z1451 u61 61) u157 157),(R u7 Z1962 7),Z2551⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2707,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,Z3750,Z980,Z980⟩,Z1583,Z2168⟩,⟨⟨Z532,Z2818,Z532,Z532⟩,⟨Z1110,Z4072,Z1110,Z1110⟩,(R Z1716 u2 2),Z2333⟩,⟨⟨(R Z656 u142 142),Z3198,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1339,Z4161,Z1339,Z1339⟩,Z1846,(R Z2431 u107 107)⟩,⟨⟨(R u1 Z800 1),Z3388,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),(R Z2005 u119 119),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2757,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,(R (R Z4016 u26 26) u90 90),Z1000,Z1000⟩,Z1615,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨Z563,(R (R Z2880 u64 64) u184 184),Z563,Z563⟩,⟨(R u71 Z1150 71),Z4091,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,Z2357⟩,⟨⟨(R u7 Z695 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1371,Z1883,Z2466⟩,⟨⟨Z872,Z3472,Z872,Z872⟩,Z1509,Z2043,Z2630⟩⟩,⟨⟨⟨Z421,Z2780,Z421,Z421⟩,⟨Z1041,Z4035,Z1041,Z1041⟩,Z1634,Z2267⟩,⟨⟨Z586,(R Z2908 u119 119),Z586,Z586⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,(R (R Z1796 u67 67) u107 107),Z2377⟩,⟨⟨(R u71 Z730 71),Z3300,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u6 Z1921 6),Z2484⟩,⟨⟨Z913,Z3545,Z913,Z913⟩,Z1538,(R u57 (R u43 Z2076 43) 57),(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2689,Z141,Z141⟩,⟨Z951,Z3651,Z951,Z951⟩,Z1567,Z2154⟩,⟨⟨(R u43 Z493 43),Z2804,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R Z1079 u150 150),(R (R Z4058 u26 26) u90 90),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1684 65),Z2315⟩,⟨⟨(R Z632 u69 69),(R u121 Z3038 121),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1237 u26 26),Z4146,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1830,(R u43 Z2399 43)⟩,⟨⟨Z777,Z3352,Z777,Z777⟩,Z1455,(R u7 Z1971 7),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z2725 u61 61) u181 181),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z984,Z3811,Z984,Z984⟩,Z1587,(R u43 Z2185 43)⟩,⟨⟨(R Z551 u140 140),Z2823,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u7 Z1120 7),Z4077,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,Z2337⟩,⟨⟨(R u70 Z668 70),Z3202,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1347 u59 59) u155 155),Z1850,Z2437⟩,⟨⟨(R u65 Z821 65),Z3415,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2019,Z2604⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2761,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,Z1620,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨Z568,(R (R Z2885 u64 64) u184 184),Z568,Z568⟩,⟨Z1168,Z4096,Z1168,Z1168⟩,Z1752,Z2361⟩,⟨⟨(R u7 Z703 7),Z3247,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1375,Z1890,Z2470⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3495,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1517,Z2051,(R Z2644 u113 113)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z2784,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z599,(R u57 Z2926 57),Z599,Z599⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,Z1800,Z2381⟩,⟨⟨Z742,Z3310,Z742,Z742⟩,(R (R Z1425 u90 90) u124 124),(R u70 Z1935 70),(R u57 Z2490 57)⟩,⟨⟨(R Z924 u3 3),Z3598,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1543,(R u57 Z2083 57),Z2660⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z2697 u124 124),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z959,Z3668,Z959,Z959⟩,Z1572,Z2159⟩,⟨⟨Z506,Z2809,Z506,Z506⟩,⟨(R u70 Z1093 70),Z4063,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R Z2325 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3178,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 Z1260 121),Z4151,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1835,Z2411⟩,⟨⟨(R Z786 u72 72),Z3375,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1460,(R u7 Z1977 7),Z2579⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z2748 u113 113) u119 119) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z988,Z3820,Z988,Z988⟩,Z1593,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨Z555,Z2831,Z555,Z555⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2342⟩,⟨⟨(R u70 Z676 70),(R Z3207 u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1354,Z1866,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u65 Z832 65),Z3427,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,Z2028,Z2613⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2766,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1624,(R u60 Z2239 60)⟩,⟨⟨Z574,Z2899,Z574,Z574⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,(R u43 Z1760 43),Z2366⟩,⟨⟨(R u71 Z714 71),(R Z3260 u125 125),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1384 60),(R Z1901 u69 69),Z2475⟩,⟨⟨Z898,Z3501,Z898,Z898⟩,(R Z1529 u90 90),(R Z2061 u72 72),Z2648⟩⟩,⟨⟨⟨Z460,Z2788,Z460,Z460⟩,⟨(R Z1056 u69 69),Z4044,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z609,(R u121 Z2930 121),Z609,Z609⟩,⟨Z1207,Z4121,Z1207,Z1207⟩,Z1810,Z2385⟩,⟨⟨Z751,(R Z3315 u124 124),Z751,Z751⟩,Z1430,(R u70 Z1944 70),(R u57 Z2499 57)⟩,⟨⟨Z929,Z3610,Z929,Z929⟩,Z1547,(R u121 Z2107 121),(R u60 Z2664 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2701,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u148 148),Z3696,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1578,Z2164⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z2813,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2329⟩,⟨⟨(R u6 Z648 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1327,Z4156,Z1327,Z1327⟩,Z1839,Z2422⟩,⟨⟨(R Z791 u72 72),Z3382,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1468,(R u71 Z1993 71),Z2583⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2753,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z996,Z3854,Z996,Z996⟩,(R (R Z1610 u64 64) u160 160),(R u43 Z2225 43)⟩,⟨⟨Z559,Z2863,Z559,Z559⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u66 66),Z2348⟩,⟨⟨Z686,Z3231,Z686,Z686⟩,Z1366,(R Z1876 u5 5),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z849,Z3446,Z849,Z849⟩,(R Z1503 u26 26),Z2038,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2771,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,Z1628,(R u60 Z2243 60)⟩,⟨⟨Z578,Z2903,Z578,Z578⟩,⟨(R Z1186 u8 8),Z4106,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1775,Z2371⟩,⟨⟨(R u71 Z723 71),Z3293,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1394 60),(R u6 Z1914 6),Z2480⟩,⟨⟨Z905,Z3519,Z905,Z905⟩,Z1534,(R u57 (R u43 Z2067 43) 57),(R u60 Z2652 60)⟩⟩,⟨⟨⟨Z474,Z2793,Z474,Z474⟩,⟨(R u6 Z1065 6),(R (R Z4049 u26 26) u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z616,(R u121 Z2938 121),Z616,Z616⟩,⟨(R Z1214 u72 72),Z4136,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R Z1822 u164 164),(R u43 Z2389 43)⟩,⟨⟨(R Z760 u8 8),Z3319,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1440,(R u70 Z1950 70),(R u57 Z2506 57)⟩,⟨⟨Z937,Z3633,Z937,Z937⟩,Z1553,Z2122,Z2674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)

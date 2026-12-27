import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2233204 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15369674949) (lf 3473717) (lf 9518817198302440767492)) (node (lf 10256524826167014998022) (lf 139103322218715) (lf 17046683655) (lf 10256524826167014998022)) (node (lf 8486322024707295297670) (lf 66527500738601) (lf 136354475212896) (lf 8486322024707295297670)) (node (lf 7010591510958326464662) (lf 17114800375) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 188423) (lf 981897982156300482) (lf 3391845) (lf 188423)) (node (lf 981871590655615122) (lf 17114603743) (lf 16912449553) (lf 981871590655615122)) (node (lf 1417261) (lf 109412288176133265261609002) (lf 1417261) (lf 1417261)) (node (lf 66524279119913) (lf 8255266907) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 1679533) (lf 15101206735) (lf 3219847) (lf 1679533)) (node (lf 725166411895472272) (lf 7181475939) (lf 123157382692916) (lf 725166411895472272)) (node (lf 12819226791) (lf 16980484325) (lf 12819226791) (lf 12819226791)) (node (lf 1548349) (lf 8523817057) (lf 1548349) (lf 1548349))) (node (node (lf 270353) (lf 135254830006422) (lf 17046741118) (lf 270353)) (node (lf 125906229502117) (lf 1062977070778040516) (lf 128655343566906) (lf 125906229502117)) (node (lf 12282388643) (lf 17114718383) (lf 12282388643) (lf 12282388643)) (node (lf 8523341879) (lf 3211535) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 1204359) (lf 15503777987) (lf 3473719) (lf 1204359)) (node (lf 12282159251) (lf 139103322218709) (lf 12080021521) (lf 12282159251)) (node (lf 89464347826477860678565896) (lf 1908967) (lf 128658162139236) (lf 89464347826477860678565896)) (node (lf 9076653869361651826838) (lf 17114783927) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1237127) (lf 14027432133) (lf 3457383) (lf 1237127)) (node (lf 12684894365) (lf 17114587355) (lf 98966247473176) (lf 12684894365)) (node (lf 12684992683) (lf 1062978719843958954) (lf 12684992683) (lf 12684992683)) (node (lf 101717107974313) (lf 16980476124) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 647185) (lf 5704933445) (lf 1106053) (lf 647185)) (node (lf 2885984291) (lf 15369789635) (lf 136351522422836) (lf 2885984291)) (node (lf 11879702697) (lf 16980484269) (lf 11879702697) (lf 11879702697)) (node (lf 33539064504349) (lf 1024097) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 1543675923) (lf 8120967193) (lf 12214255623) (lf 1543675923)) (node (lf 56628540153895) (lf 1062977070777794724) (lf 123159530176596) (lf 56628540153895)) (node (lf 11363464596172608782356) (lf 15906709713) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 140200551866527) (lf 3227927) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 1597603) (lf 15503843527) (lf 3522875) (lf 1597603)) (node (lf 720660063086346376) (lf 139103053717709) (lf 14630469649) (lf 720660063086346376)) (node (lf 8560118009301034107016) (lf 15638241449) (lf 136354877866086) (lf 8560118009301034107016)) (node (lf 31339772813353) (lf 991337) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 6198790635083801870468) (lf 14966989007) (lf 3482023) (lf 6198790635083801870468)) (node (lf 14832607389) (lf 1843297) (lf 139648178307096) (lf 14832607389)) (node (lf 15906349229) (lf 59930565189709) (lf 15906349229) (lf 15906349229)) (node (lf 1531963) (lf 14093884496544365527102) (lf 1531963) (lf 1531963))) (node (node (lf 1302663) (lf 14765695124) (lf 14228168788) (lf 1302663)) (node (lf 55528894308389) (lf 15504007331) (lf 116560447045686) (lf 55528894308389)) (node (lf 3959873587) (lf 69826438324327) (lf 3959873587) (lf 3959873587)) (node (lf 139100906021021) (lf 3195139) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 46732801122323) (lf 122060556427466) (lf 15033491552) (lf 46732801122323)) (node (lf 96218610196643) (lf 9076870068535266394310) (lf 123159932829786) (lf 96218610196643)) (node (lf 846777897163571348) (lf 130857454665904) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 11806195463340117327904) (lf 3162407) (lf 11806195463340117327904) (lf 11806195463340117327904)))) (node (node (node (lf 1122437) (lf 1663051) (lf 3375445) (lf 1122437)) (node (lf 1269787) (lf 69825364451407) (lf 15435874321) (lf 1269787)) (node (lf 10994736874783114616866) (lf 1925227) (lf 138555109113976) (lf 10994736874783114616866)) (node (lf 66524279136297) (lf 8389615675) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 9887797121271134814212) (lf 16040714443) (lf 3539315) (lf 9887797121271134814212)) (node (lf 12819095703) (lf 123709958095008) (lf 139649252048936) (lf 12819095703)) (node (lf 12819243183) (lf 15906726061) (lf 12819243183) (lf 12819243183)) (node (lf 855787295844221098) (lf 140203706269886) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 1695903) (lf 16510599366) (lf 15704342533) (lf 1695903)) (node (lf 125905424130211) (lf 59930430971941) (lf 139650191573046) (lf 125905424130211)) (node (lf 12550840499) (lf 17114718439) (lf 12550840499) (lf 12550840499)) (node (lf 1564735) (lf 3383707) (lf 1564735) (lf 1564735))) (node (node (lf 117108257235091) (lf 51133398294605) (lf 16643981319) (lf 117108257235091)) (node (lf 127005875298467) (lf 9076870067985174806694) (lf 139652607492186) (lf 127005875298467)) (node (lf 11437260579666835947558) (lf 2023651) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1613893) (lf 3260715) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1204357) (lf 8412670172895966150788) (lf 3522869) (lf 1204357)) (node (lf 10268893331) (lf 123709890977949) (lf 17046757502) (lf 10268893331)) (node (lf 1384489) (lf 15638257893) (lf 138553498501216) (lf 1384489)) (node (lf 9076653869361651925158) (lf 2040055) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 319495) (lf 1053955576194228418) (lf 3457381) (lf 319495)) (node (lf 12684861595) (lf 15101321375) (lf 16912621692) (lf 12684861595)) (node (lf 3020251173) (lf 1071986469458690250) (lf 3020251173) (lf 3020251173)) (node (lf 8120639529) (lf 8255266875) (lf 8120639529) (lf 8120639529))) (node (node (lf 918828892453732484) (lf 1712333) (lf 3416479) (lf 918828892453732484)) (node (lf 1008894837821505680) (lf 7181492323) (lf 125356405981236) (lf 1008894837821505680)) (node (lf 16040452263) (lf 15906676941) (lf 16040452263) (lf 16040452263)) (node (lf 4094124085) (lf 1040505) (lf 4094124085) (lf 4094124085))) (node (node (lf 401425) (lf 8120967253) (lf 10200743943) (lf 401425)) (node (lf 8412490009117514285188) (lf 1062977070778040484) (lf 136351925076026) (lf 8412490009117514285188)) (node (lf 12282388627) (lf 140203773452495) (lf 12282388627) (lf 12282388627)) (node (lf 69823216705591) (lf 3244303) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1335431) (lf 1695943) (lf 3522871) (lf 1335431)) (node (lf 12282224791) (lf 123709890928797) (lf 12214255633) (lf 12282224791)) (node (lf 92919941079177) (lf 15638257833) (lf 136354743648356) (lf 92919941079177)) (node (lf 9076653868811560468630) (lf 2023655) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1368199) (lf 14832738501) (lf 3391851) (lf 1368199)) (node (lf 14832378013) (lf 17114587343) (lf 116558433779736) (lf 14832378013)) (node (lf 12685025453) (lf 1071985919098699946) (lf 12685025453) (lf 12685025453)) (node (lf 101717107974297) (lf 16980476092) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 9961593105864873607174) (lf 46734814781461) (lf 1187973) (lf 9961593105864873607174)) (node (lf 11208532131) (lf 15369789603) (lf 138550545711156) (lf 11208532131)) (node (lf 11879686313) (lf 139104127590605) (lf 11879686313) (lf 11879686313)) (node (lf 4094074909) (lf 991329) (lf 4094074909) (lf 4094074909))) (node (node (lf 10134659219) (lf 1794139) (lf 12482723847) (lf 10134659219)) (node (lf 56628540137507) (lf 1892455) (lf 128657088397396) (lf 56628540137507)) (node (lf 11363446580124630417428) (lf 130857723298000) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 140200551833775) (lf 3277079) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 873787397950718084) (lf 127556637982856) (lf 3375425) (lf 873787397950718084)) (node (lf 828746454143238280) (lf 139103053717661) (lf 15033171985) (lf 828746454143238280)) (node (lf 58827831877675) (lf 15638241449) (lf 139653412798566) (lf 58827831877675)) (node (lf 31339772813337) (lf 16712122600) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 237585) (lf 16040730831) (lf 3359091) (lf 237585)) (node (lf 1302559) (lf 794719) (lf 98967321215016) (lf 1302559)) (node (lf 3154468903) (lf 59930565189677) (lf 3154468903) (lf 3154468903)) (node (lf 94905178124558541550665770) (lf 140204243271902) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1433735) (lf 14295793812) (lf 15033475168) (lf 1433735)) (node (lf 55528894341157) (lf 15772442819) (lf 119858981978166) (lf 55528894341157)) (node (lf 3959840803) (lf 69826438324303) (lf 3959840803) (lf 3959840803)) (node (lf 139100905971885) (lf 3219847) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801155093) (lf 122060556427418) (lf 15301640199) (lf 46732801155093)) (node (lf 100616656707747) (lf 8781695141208057757862) (lf 128657491050586) (lf 100616656707747)) (node (lf 828761849185206420) (lf 129757943038128) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13624713411) (lf 3375401) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1220741) (lf 58829979623499) (lf 3391835) (lf 1220741)) (node (lf 50031738724379) (lf 69825364451359) (lf 15704342545) (lf 50031738724379)) (node (lf 129204361732267) (lf 61030211084331) (lf 139654620758136) (lf 129204361732267)) (node (lf 3825639465) (lf 8523833451) (lf 3825639465) (lf 3825639465))) (node (node (lf 1286289) (lf 14966972615) (lf 3252619) (lf 1286289)) (node (lf 14966579351) (lf 123709957996704) (lf 100067638165556) (lf 14966579351)) (node (lf 16040468655) (lf 139104127639781) (lf 16040468655) (lf 16040468655)) (node (lf 855787295844221082) (lf 1148553160883421374) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1695919) (lf 14899789974) (lf 16643981317) (lf 1695919)) (node (lf 125906229436579) (lf 13134568226422340206660) (lf 116560715481146) (lf 125906229436579)) (node (lf 12148170915) (lf 16040911055) (lf 12148170915) (lf 12148170915)) (node (lf 4228341815) (lf 3178765) (lf 4228341815) (lf 4228341815))) (node (node (lf 99516339658901) (lf 68725718605909) (lf 16644104312) (lf 99516339658901)) (node (lf 127005875364007) (lf 1908841) (lf 125359358771296) (lf 127005875364007)) (node (lf 11437260579666835947542) (lf 2023603) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 55531042086981) (lf 3375413) (lf 55531042086981) (lf 55531042086981))))) (node (node (node (node (lf 1335429) (lf 56630151012419) (lf 3359031) (lf 1335429)) (node (lf 10671562903) (lf 139103053766869) (lf 10200743953) (lf 10671562903)) (node (lf 89464347790445215167578120) (lf 15638257893) (lf 139653010145376) (lf 89464347790445215167578120)) (node (lf 9076653869361651925142) (lf 17114783975) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 581639) (lf 14832738507) (lf 3539301) (lf 581639)) (node (lf 14832345243) (lf 140202833862863) (lf 17046683665) (lf 14832345243)) (node (lf 7315234853) (lf 1071986469458690218) (lf 7315234853) (lf 7315234853)) (node (lf 8120639513) (lf 8255135803) (lf 8120639513) (lf 8120639513))) (node (node (lf 253969) (lf 1843409) (lf 3383707) (lf 253969)) (node (lf 1008894837821472912) (lf 15504023779) (lf 126455917625396) (lf 1008894837821472912)) (node (lf 16040583343) (lf 15906676909) (lf 16040583343) (lf 16040583343)) (node (lf 4094124061) (lf 1040481) (lf 4094124061) (lf 4094124061))) (node (node (lf 1319057) (lf 6510256153) (lf 11274616839) (lf 1319057)) (node (lf 8412526040113757855876) (lf 1044961022799544484) (lf 138550948364346) (lf 8412526040113757855876)) (node (lf 1482805) (lf 140203773452463) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 3162391) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1597575) (lf 1892551) (lf 3359035) (lf 1597575)) (node (lf 101715631349911) (lf 139103322218701) (lf 12482723857) (lf 101715631349911)) (node (lf 101716168335497) (lf 15638257833) (lf 139653278580836) (lf 101716168335497)) (node (lf 1515577) (lf 16577781943) (lf 1515577) (lf 1515577))) (node (node (lf 1630343) (lf 15906480325) (lf 3441003) (lf 1630343)) (node (lf 12684861589) (lf 17114587295) (lf 123155503644696) (lf 12684861589)) (node (lf 12684992677) (lf 1941613) (lf 12684992677) (lf 12684992677)) (node (lf 101717107875993) (lf 16980345020) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1302673) (lf 12544200348022960848916) (lf 10201636888) (lf 1302673)) (node (lf 11476967587) (lf 15772475619) (lf 139650057355316) (lf 11476967587)) (node (lf 3691421747) (lf 139104127590573) (lf 3691421747) (lf 3691421747)) (node (lf 139100906021045) (lf 3162371) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 801725406134829203) (lf 104576584825608357357961290) (lf 14227767303) (lf 801725406134829203)) (node (lf 56628540203047) (lf 13208364209916567371846) (lf 136353669906516) (lf 56628540203047)) (node (lf 103915996881045) (lf 130857723297968) (lf 103915996881045) (lf 103915996881045)) (node (lf 140200551833759) (lf 3178789) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 172037) (lf 127557309087880) (lf 3440961) (lf 172037)) (node (lf 828750302635278472) (lf 8265136760400524181660) (lf 15033573472) (lf 828750302635278472)) (node (lf 58827831894059) (lf 2040041) (lf 136355146301546) (lf 58827831894059)) (node (lf 3825655849) (lf 8523849851) (lf 3825655849) (lf 3825655849))) (node (node (lf 368657) (lf 13893198023) (lf 3391859) (lf 368657)) (node (lf 12819112095) (lf 123710025212113) (lf 123156577386536) (lf 12819112095)) (node (lf 7449468967) (lf 16980484331) (lf 7449468967) (lf 7449468967)) (node (lf 94905178124558541550665754) (lf 140204243271870) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1695879) (lf 120960574849172) (lf 15301640197) (lf 1695879)) (node (lf 88255274378863047984037892) (lf 15772442787) (lf 123157516910646) (lf 88255274378863047984037892)) (node (lf 3959840787) (lf 16040943847) (lf 3959840787) (lf 3959840787)) (node (lf 139100905971869) (lf 3482023) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46732801187861) (lf 1810525) (lf 15435874311) (lf 46732801187861)) (node (lf 100617059377319) (lf 9076843046387410583718) (lf 136354072559706) (lf 100617059377319)) (node (lf 846776247694688404) (lf 811091) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13624729795) (lf 3408169) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1351813) (lf 58829979639883) (lf 3440987) (lf 1351813)) (node (lf 50031738740763) (lf 15101321435) (lf 16643981329) (lf 50031738740763)) (node (lf 837765199746654370) (lf 59930565173291) (lf 139654889193596) (lf 837765199746654370)) (node (lf 3825639449) (lf 8523833435) (lf 3825639449) (lf 3825639449))) (node (node (lf 1679505) (lf 16040714439) (lf 3449251) (lf 1679505)) (node (lf 14966841503) (lf 123709823778976) (lf 102266661453876) (lf 14966841503)) (node (lf 12819226795) (lf 139104127639757) (lf 12819226795) (lf 12819226795)) (node (lf 846779546229620890) (lf 8523849849) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 927837191354318982) (lf 16510599318) (lf 16644087928) (lf 927837191354318982)) (node (lf 125905692598437) (lf 13134568226422340206628) (lf 119859250413626) (lf 125905692598437)) (node (lf 12148170899) (lf 16040911023) (lf 12148170899) (lf 12148170899)) (node (lf 4228341791) (lf 3195149) (lf 4228341791) (lf 4228341791))) (node (node (lf 117108525703317) (lf 51133398294557) (lf 16912449543) (lf 117108525703317)) (node (lf 6715398561535624495238) (lf 57731273498665) (lf 126458870415456) (lf 6715398561535624495238)) (node (lf 11437233557518980268054) (lf 1859763) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15369543875) (lf 3391797) (lf 15369543875) (lf 15369543875))))) (node (node (node (node (lf 1597573) (lf 1630403) (lf 3408183) (lf 1597573)) (node (lf 12282175639) (lf 123709890928845) (lf 11274616849) (lf 12282175639)) (node (lf 89464347826477860678582280) (lf 16712016103) (lf 126459138850916) (lf 89464347826477860678582280)) (node (lf 9076626847213796245654) (lf 2089207) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1122439) (lf 15906480331) (lf 3408231) (lf 1122439)) (node (lf 10805813397) (lf 140202833862815) (lf 17046839422) (lf 10805813397)) (node (lf 11611234469) (lf 1071986469458493610) (lf 11611234469) (lf 11611234469)) (node (lf 66524279021593) (lf 139104127525053) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 385041) (lf 6107603027) (lf 3408255) (lf 385041)) (node (lf 2617548835) (lf 15772459235) (lf 128654940913716) (lf 2617548835)) (node (lf 11879702701) (lf 16980484301) (lf 11879702701) (lf 11879702701)) (node (lf 8389107771) (lf 1024121) (lf 8389107771) (lf 8389107771))) (node (node (lf 1712273) (lf 8120868889) (lf 12080021511) (lf 1712273)) (node (lf 1368103) (lf 1062975421309026468) (lf 139650460008506) (lf 1368103)) (node (lf 11363464596172608782372) (lf 9372022478413690945710) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 140200551866543) (lf 3211543) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 1597587) (lf 15503777987) (lf 3440955) (lf 1597587)) (node (lf 6789122479188201341064) (lf 139103322218653) (lf 14227767313) (lf 6789122479188201341064)) (node (lf 8560118005452542083208) (lf 1908965) (lf 128658296356966) (lf 8560118005452542083208)) (node (lf 3825655861) (lf 2023607) (lf 3825655861) (lf 3825655861))) (node (node (lf 11342651529) (lf 15906611405) (lf 3285391) (lf 11342651529)) (node (lf 14832345237) (lf 9371954918371161129118) (lf 136349643374616) (lf 14832345237)) (node (lf 15906218149) (lf 68726792478821) (lf 15906218149) (lf 15906218149)) (node (lf 101716973658265) (lf 139104060407996) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1695889) (lf 14765695172) (lf 12080021509) (lf 1695889)) (node (lf 1351717) (lf 15504007363) (lf 102266795671606) (lf 1351717)) (node (lf 3959857203) (lf 1957999) (lf 3959857203) (lf 3959857203)) (node (lf 139100906021037) (lf 3187075) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1220629) (lf 104576584825608357357961242) (lf 15033171975) (lf 1220629)) (node (lf 88859811084653856798556166) (lf 13208364209366475784230) (lf 139652204838996) (lf 88859811084653856798556166)) (node (lf 846777897163571364) (lf 130857723101360) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 860289795624386718) (lf 3195173) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 303109) (lf 127557309071496) (lf 3547567) (lf 303109)) (node (lf 828750302635262088) (lf 1826911) (lf 15301640209) (lf 828750302635262088)) (node (lf 58827831861283) (lf 1908905) (lf 139653681234026) (lf 58827831861283)) (node (lf 8120639543) (lf 8389615707) (lf 8120639543) (lf 8120639543))) (node (node (lf 630801) (lf 14966972619) (lf 3424627) (lf 630801)) (node (lf 14966595743) (lf 123709958095056) (lf 136350717116456) (lf 14966595743)) (node (lf 7449600047) (lf 15906726093) (lf 7449600047) (lf 7449600047)) (node (lf 105016045559979) (lf 140204243140798) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 1433759) (lf 14966907031) (lf 15435874309) (lf 1433759)) (node (lf 99517145063587) (lf 1876069) (lf 136351656640566) (lf 99517145063587)) (node (lf 12282405043) (lf 17114718443) (lf 12282405043) (lf 12282405043)) (node (lf 851282596235411612) (lf 3547567) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 99516071190675) (lf 53332555817045) (lf 15704342535) (lf 99516071190675)) (node (lf 127005338427555) (lf 9076870068535266164902) (lf 138553095848026) (lf 127005338427555)) (node (lf 1499191) (lf 1666398938913718322) (lf 1499191) (lf 1499191)) (node (lf 15235375299) (lf 3522857) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 1613957) (lf 58829979607107) (lf 3375461) (lf 1613957)) (node (lf 50031738707987) (lf 15101321423) (lf 16644186232) (lf 50031738707987)) (node (lf 1053937981860438178) (lf 109412288176133265261609034) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8120639541) (lf 8523833403) (lf 8120639541) (lf 8120639541))) (node (node (lf 1679517) (lf 16040845519) (lf 3187075) (lf 1679517)) (node (lf 123705863954585) (lf 6913040483) (lf 116560312827956) (lf 123705863954585)) (node (lf 16040452267) (lf 139104127639725) (lf 16040452267) (lf 16040452267)) (node (lf 855786745484361882) (lf 1040509) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 139273) (lf 16510402710) (lf 16912523388) (lf 139273)) (node (lf 125906229469349) (lf 13134550210374361710628) (lf 123157785346106) (lf 125906229469349)) (node (lf 12550856883) (lf 17114718415) (lf 12550856883) (lf 12550856883)) (node (lf 8523341883) (lf 3162383) (lf 8523341883) (lf 8523341883))) (node (node (lf 1237015) (lf 123709890977997) (lf 16912539772) (lf 1237015)) (node (lf 8486285992611741450374) (lf 66527500754985) (lf 128657893703776) (lf 8486285992611741450374)) (node (lf 11437260579666835849238) (lf 16510632114) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 15369609413) (lf 3424565) (lf 15369609413) (lf 15369609413))))))
set_option maxRecDepth 524288 in
private def p2233204 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeb21bac15b02ba006219ec3c707861472001c0030a7d019e001806684df000c13740658006019219cc00306e90cde001852884c3000c23f40538006014a119c003066d014600180508053000c014405580060152015c003005506260018440805b000c01640ff80060ce2048c0030ac5023e00181888083000c020408d800614ca021c0030085017600183dc803f000c19e401b85120ea200cc00306f61102009c08b0315001e14083a8800b050407f4003800614dc22e4003800e001400183cb07860f1c22984610026007c133844d070e0a841d983b7028a023c00c808d010a017415d40198896006c00c809104c202fc07e408f8466113404783bc8397072c2414233800e0014001853708761574228405d84660172228c26708a115261528422811f006c00c80bf0172023a1dec36106be0172069c0d3077914fe0e981d5008514a61d583a905c602c429f440b88160dda21ec0a503790f5606f82e2857b12540058009087909be005800d005109561ea85488233091c13740c98192048c08c419d833a1542033c2a3053e11fa032c34b0a5100ee01d8552803f006c00f84510512095201dc06500ce00ec15e4567851209421ffc2c507fd08d60aa81b480d301a40404223846a088a2b2c303058a0d0417145618a2a0b0428543ff860a0ffa2a7c2690951025e0558096830b021c1c781848a930afc17e82de8a8f002c21d452f86a21442293c20105d1093e100824e8a430c241ff449983b6136218ac417083e0b72084c05f00c6042209ac17b026a0c54040445f871e117a0e4c14f0392120e03a816888ff0034004802a88f70b1418182e286eb0cf41d5424b82d60dd412582de88e3126423a83d2807b03441f983fd05be00f40b5445f810e0972224c38f0a411076207841d0a4e06ca202c09f08090fa60a78432862b0fa418a41a38346067c25941678386059a1cec39f073a13720bcc15102f1046e08d8326888b0aac156800c81ef03dc17c4337866e0c8a221c30905e11106016802904bd0e561cc839509cd10fe16782f0872f094c057824e83370e5c1cc84dc82cf053c0cd80d102cd10d616784348027117c009443d88a610f221dc45d087510e6230843880bb112c02e40278032009a018c01900610176224805c801b003402e400b80160172004c00900b9004e23f8012887b11c4009443b88f6004a21cc4830025014e029801280a30144009402d805a004a015c02b0025009e013801280ab015400940298052004a1f4c43b07d10fbe22083ee87e310fc1f843e5887e0f9221bc43d086d10ce22185608837110c20d4417888a10ca208c41708210dde21c8376886f10dc1bb443388660dda293c3a30a9d10d600685488673019419c40d5870a149a040c0210101005e00b80d481df008c0774429803e151a060c0650181031603280c48063009c01840fd805a10a2072c02b01f9007600e80e48187019406141018056040207fc02b01fd080e00f820281c700740714431888610d4218452d871614b2215c02f012d0ffe1c5852e87bf10f41ff437f87160dfa1c9c44308550ce61d5839307590cde19b83390085012e1ef804a86870e1c09bc2a1076d04d609b813502f106261a28342830306241bd818081f30b441c680f88ac70a4c148804280830a341478042807f00fc02081d6832b06540a881db02f1158621a837681b303641714421805610822afc36103ce0ed21b8c14906c20dc22a6c54d0abb006c00f82528ab707b415683b68a1f0afc160850e87bf10fc1ef4559803602b42994557829e059a205c4170815154e0338065057514d61ac83850765129e1c3825889470c3c29a43e3870e0eca1dec2c105b90c561f1804a85c30c0c170428586820eaa0ddc06f04a5013e1c3825c80770c54253803b09460ef42aa404d82b206ea01dc03b009e01341428289055d127e0a68166807b01bc01e4315854212541c383cb062a127a01ec1f904a500ee01e803b0aa60a8415482948aa7154c2aac537093d154e1e184a687b7021c04a40f981f20bd216dc15102f507ee160833103f60b6a1e9c3d300950f3e0cf814f0386059a01cc3db00710f361e783cc8aa301cc0b4454f8226045c137826d0136027c10f821b080915361d683ab052614ca2a5c22704411526008820f05e20bd41ae80fc8a8f08ac1014545858a0b921c9c0ab045e0e4a2a1c245056d03c6078810e81e703cc0c345418402095229fc12d008514f61bc853b81be0c44171453986920fde0e983aa86870d0c02143d787ae0fda183c383060d14de1c183148a6b08041704533868e0e4a298c3f307e914be10682f08843050402e43fd88860ff21f9c44308410e4e1a48042867f0cfc1f94315862a0e4a296c20d04c114ae1bb83fb088a10ca294c34d0085100e1c384028a4f0d641da440d848a0aea201c2a104b910061eb840287ab0f5420043d987b21032292c017002a05aa19dc33b075510c61618376860f0c1c1c9442f8716083412f43f9885e0fe2113c225044d10a611e814500b9089e11383a888470d7c1d943d1886210a2000c3d100010f561ea84228a4703a40bc43e186f20c8a1eec325065604c4113804287a70f8401c83d307b90f361e68000880b000401c83cd087e0f6a19fc44508090cf619f833d00850f4602583d108820f82290c08704bd147e0cb819f0975) (ReplayFast.packedGroup 6 0x854122825f070e0a0c16883c10379004601781af010a020c008802c815b055c05641f38716095c05d833281830adc15d80ab0181010e01d80b105a60b9c11581f30a0a010a248c491055212920d8c4990362133a2a6c2a1056d038607080428a8f09dc27640ef853e03ba0e7c3ab0752073c020422f845e0a52253c20b0556129a008c01101ae0444078800b0416084a170c2c505c114fe150818286ff0b141bf4533863a06ca292c343028a0f8a256c361095905ee1ef81928293052427e410789aa14940bd40e981d2041a292c4df03b61352256c3890959147e1ac830905e5063e0c7851f0991113606d844c865f0de41db42f1835e02b211dc5150a160cbc28c4211847608fc178402b805600b417a42098422143a0a1c20902850cce17a833305e1126e161832088b30fec0c94073829a01ca1e9c45908ee126c1e9445588aa11cc24b83d28293052426f451d825a0072079c08701e510760f483b687330e641cf851c8203037c0804181835a06020eec1dd09b5004e0f5801286cb14e4020844484c30e8420e404d82b20132009c365002507961c58260828700440a140a183ca028207ec2a101f906c60d8852486c70a841b1403b826200ea297c3410751056e0b4824b07f5052626a81950969044606d815a8203056c088810f029204020c1c25d03060962283c15108160652097c12f0755130e20781b4893f016424f43bb871207ac1dd40a38146010a1d1c4c3057e13121cbc2c3049507be1cb808e816b02d40f7424b8746092a02dc4230712016402d835f03de0ee208fc2a9023d12b60f583b48553141c154838703060972255c3e90956098c25643e984d2099c27443698a9e1302172c39f07d10af611e83a88497053c20b411f878a0a741e2833d04960af41d48369023d0af61a483a88507003415e424b867a0a041e2412787e60ff41258432819b049c066411f823e0ada13fc0d1027d07860f0851a837b0024172411f84fe0a0a026c04d037a04f408f452583be1262282c12906510f16282851b078a1402282c3c307961412118c231047e0dba0f0c1e109ad0956068825502cd0656074819489331264273444f8a4a113a294c15109ad1346268826309a9133e0f084ce84cb1404257826509d913ae275826309fd143e1c582588a07142428183cb0a3114261e383c90a0102e605c80c485070a0c0214175815e02c40ba4507870e0aa412c425b871e097a014c029005a096a08dc1450236047226ec4e30992053c0da44db829e070c0da449f80b607ba24ac3510761063e0cf818f09ad120e241839f07361382241c4e70746145a23fc145027a0c92238c4db04c6137a191c32309690cf617c833c887314bc28a442f8a1e14241618506880b0e2c12f436385460a7c168c00b05a10be61e383bf0a3505ce1be817284c3129c12e8211010a03120c5c09b080903ee15680fa82c70c2421740fb8556098207bc2a10a6900660b181610031004e15682ab087203ec009837d02c20d8c17c401381f6062c009825701ed10e60b1800901f611c207ec08704b60d0c1f181ed01f90fb61b083b4830303d40c04363841e00b2091c08b0245004e009818b08e2048c09983630051004e0f6801286c7083c17c42d18012003421c40a981520302061c1570352030a099c2d1059e00a2091c36306ca0312077c20b04b5031e0638133024603ba1d3c3a702e201ec04640ef81de0fb400b444b85120eb2220c3a307421372148c1bf08820eac1d48291000511161d683a908830d1c001443f82ce0afc295443b83a2073c02143dd84360f4a1edc1cf012109de280827709e900ee01d844a87ab00ec220433980760f720adc03b02b5000e01d800280cf00ec03340658076019219bc03b06710b7601d8336846700ec119400b8076002a004c03b0011003601d800c812300ec048408f8076023a020c03b008108f601d8558837f00ec2a6408d80760232018c03b006103f601d80fc808700ec021405d807601720dcc1ad07b5057e19a8326827f0b0416e40a182be0e1c20182a10112022c1dd8259047a03140dc813f037e028c05042e5807600342a3422d807608b415682ab001108b601d82ad0556002c222843a815b00ec06f83d505ca08b4056432389aa03a427e401f8076007c19241b983ce06e409f83ba82870dec1be82f5087e050c072428780760a1c1458042823b0c8c08e832685ab0de41da411d85aa04f408e43bd80760ef41d4433d867a1462238c08903150fc614f820b04b10fb61f883ec88c30c5c1b9445d886609be22383b0845302e40f7418380760edc22e83b2818b00ec004826e818703d40c140a781860314053802f0125084e10982150452080a22ec0b901f90cce0a1826085ef022c12e426180760982069c33301a50bce17b82f288af115c2384435871610d207bc2d101ed108601d842084c3002c1304193831e127a071c157071e021c0d5818680e701cc0c98168819b033407142db83b60b6a0bec14d02f9114e19a83a888a3065c0bf42dd865e0b7201dc555079600ea17bc37905ed00ee01d8494815b05cc0b780ad08a1056e0ad82cb02e605bc17182e5015a08b4228c1310085113616582e6889708bc0588042885f0e2c106842f0a420bdc21f808305a200aa220c3dd051e010404681cf07550f761d683a903a202321dec01f03aa)) (q (ReplayFast.packedGroup 6 0x4e0118475071a117c009802c80bf0154240802308ea0a8420182090246022c1dd8008806b00d42408055808a0f0c23c4035804611d401a80f708dd00d6022803508f101261868047841a020a022c023060e11d201bc3b507c611fc0be40238a6e11e40118025879611ba011c03708c611e41e18481070e008c0108025054203f4033846908d6076c2288185081211f41e88044806f11e4134846f08f20f0c240834308f20f0c240838703b200dc23481ed03d605f42118008806f11e401b802108f20f0c24081a5004605fc20483d1070e0094150818508fa01161d98055069e11dc16182ee806f09a4237403584c611b2019c2cb059201e2016c17d03c9007600e8537093900761e183cb094a124c00e84870092011c0228037006600d418b824506e205bc29a845700c20f0c24884a5005a122c02f801d090e01240238045006e00cc01a8317048a019c1b8848d02de094c1e384890942070c0508055042a123c1e98413048e0e5a033c22f0abe0d7c05c4063850e093a030c3c3070e1292016c0a7071e02dc2428267091e00b4246808900cd00b6053802d0912017c03180610386030c0f883c303b204dc25240c3829e10541ef80f302d212840378566816f029c22f82a100cd029e00e8487092609a40dc8484805b0074243802d090a09a42498259071e0fc400480c303d6019e1e184a4805b007424381a9005a029a02fc01d090e063402f81a5032e1214053848a80bf063400e8487034a065c0cf848509161224016c38f00cd007629b849d078614dc24e805f0912129407984a1008a011c01a8049006600dc00e845705fe0f2c24981d507aa122c246802d067e065202fc53701c500b60228047006a01240198037003a115c031805f032203a200ec02d094202dc068810304fe0072071c253093900b601a8037008a011c0248033016e1154183849d06020344067811107a6018c02f802d027e122421283d7021204140cc81a701ce038c24540b78716040c068820d060a0b1422182f502020d7405b808b04b5034601a8049006e011c019804502220f4c13f84890a6e127409384a1005a05ac24b402d83420344180802d0a6204220b5c537093a0c0c2a28201091e098c2498267090a0974132412784fe122429b849d034200d40248037008e00cc02281110aca1154068830102120fd409383d50796124a093c035009200dc0238033008a0f4c16083f305be07e41fe848d037a053c093816b0376123a13fc253060e1272132c10107fd094e1e384a107960d9424942398252010210ac06300c2076c0f840e381c61212097c12f041714dc17c4185878e11e2097c12f06be061410580270805082e1a18184800311e422d8000825f04bc0c2c5370a11050e1af82ab077103ce1e3849d01e60f2424940f3842a0efc252400582ae038c002818481e30964004407980f2094a06bc15702860dd205fc09900d902e60b7823880cf03cc0334027828a02e2008c207041600bc0088093012a01dc05f80d701e2009a12cc38f05460bda12bc2a1070e060a11dc24508c101ce0a6852b00e508be2af816f0765057614f82a30011021629b823a81070e2c2028259010a020c0ae419b82961182003c19b000e06f612b81bc8337139411782a90335001e003805509cd001e19a800707390156154833506ae114c1478041051a015402e406781c6117c07a806684bb0a8c042852c83ab0e240ea42578552120a0dcc1ad014d05c61ef819c82c30e6c0dc40f382c203ca07dc15702e10286144854281130aa405040518112014203cc07900a101de03b805081cb055c1c780e5010e038c0f580fb04b901f603e828b0a8108fe0be8239883a0022117c399072a139210ac3810a7d00f60a682bf03220bf401e4213829a034420b84588267053406883148107020c099421182020bca107c357025f0a841f1401d803a147409741fd843a0f720fbc1db02190156094812b00a907ce0df8289057a159a0f1c05900ae0d9a0eac549026e029625680a480db01b402841d3876a02f41d941bd888213841d284f28373078c24a40db81b60ea209dc13b001105e61d6822f0755025e2ad800880f701ec04b406582f2074c0ea8065031105c603d8170831301041d44171835605c20bcc3ab075a0d34020416f854a05e2070c0e102dd05e61538008821b0544205817882170c9411c832881770b3c107850f053e10140f9850e801f0e2c106825f0a1e02ec007813306120572035c4ab04c9003e106838b0a1e097c05d800f00d60624184810102ba084c1798031021a042c0b94189858a0c140aec211066504461aa82cd0a4104061ae835b001103960d5818481970a841dc400d805e003205bc0cb01c900461038010805706bc017831301be0bc408881010a8a0dec0ae81fd0055029e017845f010e06e405b80a682fb0ab41558008823f0084011817d08d1036e11582dc814b07b4004405d875a0a3c19b4055864e01741b781f704820882029c49f076a08fc1db405180aa014c0288008809b05640e683ab075a0cec032834d014a05d406d804c818b0a84292402d860209fa014c3a10861003612283170429002e0a7843e80130034004800b004e0e0c0c44027804e06f4006800b0012047c016802903120e1c157402d80160034004802907860d8a013c00b001a00240168027018a) (ReplayFast.packedGroup 6 0x2340e180cd03b600840de80d501c2013c02980450aca033c0c983fb07b214cc12540538586141a027c0e1018a091c05781c3037a033401680fd0425009e01a802706ca0212018c1b50366027404d831b022a00e41d882990095009e06680af03b600840de801b018a00d406a80dd065a00c423d804500fa0b0c07083110a760d9429e806705d20df416480cb03f2071c07180bd00a609ec123804f00aa10dc14b8419081e0cbc1d9824d036a009c031403181be038405781bd0036031401a80d500fa00c41ba837e80fb033402282c30a0e091c05e836501c500c61818434803700d4196803100360212018c0310069019e16580d880c701bc05f403b8742106c01d821f04d900ee20d84330232054c03340338076130407b8032807700cc1ac82b102c60442019c003011a04dc05e8033098e0e841d184c5011a0f2c26083d503aa091425e84bb00c6141c259831706e205bc15d82b701fe010401d819a80c702f412381f3097d00ce2628033023604f2018c03100fa023a018c03100c60d1403c411b823612f400184c7058602f41d081d506820a140c484bb003604ac25f82470a0e08ec259411b811a13041318111023612fa019c13d07aa0d04019413d811a04de1e384ca80671304046811104c600ca09ac14f02b5011e184804680e30e84038412984d60a52093c26b0441022e138808a824709cc045411f853a022a061c2810115004e1d08012802306bc0084071848e030a00ac01500e100160d58004805706bc015411d88e202ba088c369011903d60cf811c8033021c22f844902ba03d40c08111027a05141be801903ea0caa08ec1a50952068c0dc8104806700cc25f411b806608040f74111871e021c0d68186821314dc21c40358a6e00d205dc5370175029e29b80a6820b14dc0c740558a6e0152010c5370041000629b8000804b14dc01240fd8a6e1582008c537002103ee29b81e081f314dc1e240f38a6e1372074c5370a05038e29b833c81c314dc25b40dd8a6e116a06ac5370a29033629b84d6819714dc28c40c58a6e13b2046c5370991016e29b84ae808b14dc288402d8a6e142a00fc5370059000e29b8003041e140a001c3350756114c0018335008a0d5c15480b103ae04ac094805b003e0b4c2a5815e80070cd402283570a720eac1de8003011a089408e406b8a6e01aa004c0cb02860d84004401d8a6e116c2718515013e026c00e40c182a2102c16d40bd8552022a009c32100260c7a05ac14f013a10dc26140af8a6e138a056c5370a35007610f821b003902ae0d58157000603ec070408d876a089c1f0404586ae0cd41d58045076a10ec0e88379044e08ca045c08b09e214dc1e584f4811714dc046808b09a5025e12280c0811b14dc27a8177011a0f1c1e184f709f20f541a180c5016a103200bc3ef002d023629b84f505420f0c27c4077848a0c3c1b5402b8626037c03b80ad0055017e26a85370796135a027c3a1086e017a01ac503078a00d4053804f01130ea411e8250809f022427180b7012204ac027808d071212b411683b680b708c402d408d89ae076c148818f01aa1444264808d06c20e1c0be83b6811b0db418783170a1600f425b404f812204ac05b82910112013c1c480a50462108a027c0b7031e127c0468009045202f4027408d89ae0764264836106da0c5c1878309096e142c01e851081130f6c19c4035878a00dc01a404583d2079c004835f066a02242118237008a0c9a044c33506f20c94022c1b7075500de1c384a70abe08fa01ac3c50a06022404b849f006a00dc28a80dd008a0b0c288403785520cd41ab81d3006e0024169854b023501161e28089008a138c26481c309ae076c01082a909ea0e9427682470a8e140422d8515086e0232022c089078a140c06e8044812f0f141c383b707da05f2044c3c5009b0e2425684a7012d011626b80890a2a144416184ed078a0aa427a8247074209dc222850108b6138c010804503b610dc04681c1009a0eaa046c2470566017a026c08d015e02ac03581af0855008e22282a9009a07340ac83ab02f20e9c0118175035e033206ec0d5070a0d640e9805308420346106851e817713b4123802880a30e3c106830901f202ec028825e80ef01dc0b94031861e08041228063042e037401840c3843609e413640b9843e086c089801c807b053401e8522811f023c019407180e201d400e40b785260232019c2010066128a053c1bf0a05028618b8243042d022e27a83c303aa13e2044c3bd078a0d5c19a83ab0a7202c400181cd044a047416a823281070d1c1d74013822a044c0094079861e149a03bc2c9059601da02ac021082d00f601e8406803b015401c4001803a0002009c01d002607f2033c013003a062a030c013003a04d202fc01d0026098202ac0130799012e00e8013009500e600e8038805b142c2768511057e091c0164045805a144201ac387078900b627184b70a0e135a012c4fd07961442011c1cd087a05e2010c52909c5004e0228479004a0114009818508f9004e0228479002611a40cb80350042015401a828900460ce42354023806a0a241d4840707fa008c1b2834108ce059c2394023808a11e4011847508ca00b4231826908de0f0c07b848080ab047c16d846708d60734225402d8046012423a401380aa1204022847900be11bc009826908c5))) (q (q (ReplayFast.packedGroup 6 0x34032806b018a006c022802b01c2001406680bd048e03541d08053002602ba006c0250002003400080030012000405e802501aa0e840078015003e0d94035802f035e111403d8017025100560128365002601aa007c025008e003a004c001004a0024006c00d01ca01aa006c1d5000100260008003000202f4012801500ca01ac015801b0012002c1238263001a101c0a4401b80560c1406b837e802b000405e8025002201ac27584d10742065c00a842f0012047400c824704c603040fb807f01ce0c8c18b81af005e043c049809502da03fa00cc0250015005e11580a0802b00940cb8001017a13ac1d08009023a002c123826309f60b040fb80e701a1004e00080250045004612b8000801b13fc26a84fd09be0544014400b879613a2004c0370003000407c400783f6006a000c0250022003405680c500020cd400b8365005a023402b8045057e0f540578007029e070c00e824700160ddc07084010032067402d4001804a003406280ad002203540008013008a042400a83d5015e00ec0044015804a031400a80548013091c06a82c303be0e6c00480dd004e11741d8827d02a605542238393009d005606a8045058604241cd800906ca02340a781c3002a047c10c845f063e016c0b8842c801b0044012800d066a0d9400b83c30a1a13bc266826700a20f54258851309ce007400c8247074a002c25c401d8186047c01883ae802f0cd400b400d802200941e184ef001a0d041338051003a12c2006c3c3004a13bc28680130a260f540de84e706ca133400684b904aa0924005401d848a0c3c03b808706e6078c077813a8037034c01c401380a2004600880ad01f6004c19a801b002f0ea400b80c2803703341b2808d029a041418c8025018a00b402b8045057e0f540578007038600f4123843706ee07dc0608073016a103c20080ed01e606cc2ab809f010203241fc83ea8027004405680d5000214bc00880d5019a00940568013008a0f540578021003a02ec223804a8027004407e80ad01aa0e6c00480cd01f6009406280dd07aa02bc010801b048e10cc20b8377086e101c1fd8411085a0d9404681050386072426d8059033a004c04f835300c10046012801106ca017400e8017078613bc28984cd0a1a091c1ea84e7074a002c00684b8802f0d9419a83d5058e0cec1d48017007e010c020405d8022015e19a8355059a0c9400bc45304720172008c02507aa06c40de805f003a0f0c27784d90a2e139c2898197048e054402982c3082e0ddc25c810d01820fec20880eb001a0b5c1b284cd03860f3c02c819d026a06cc0348113002e0f9a006c02509de099c12283170962003401782070022085c101842900ad0076061811f0039017e1ea81bd0362009400d83c309de136428b84e7048e018c02f850c80c7065c16080c1021a01fc0738309041a14b4151821080bf0d0418182c501b60b8200dc3650186047c00a80570036143a02bc03f0105010e096810b0652010c093403d8186114a002c0ab000a0d2c0ff844c800f0e7c0034015823e0052012c29100ce00cc0f9803501ea029c031806d070e01340c1805f02fa0fb40a0813903b20344012803d0112015c18b83cb096901b601a83cb09f5019e0f980f880c714bc1428341012204b403c4059874a02740ee405786c202dc1b6404f87420c6400480dd063e02e4190404b8002058401dc2970a85009e0ef839b076200ec22381130726126a000c027000201440224027800201140208349051a009c162830305b9009e02b8001008a030c144804106920e6c01380c5048e008418c80fd082e0fec21b842d005a0334057800901ba059402581050392013c1a781010166004a027c34906da052c027405780820d240e7404b85f60c2c09980e080030d4416180c3051203141238041024209d41cd8319001203740258437081e10b418f849b043e0f5405781df0076045c14d8000809701041a481cf008202bc0a7802787ee023200ec3a9075a04c40458123044e028a000c0af01aa00241908115063e0374009821d003a071411a8000802b030c0454009802a00d4013804b04b2153400482410149012e19680270752038a018c45f04b202a415c4027806a009c00a804b006101561ea80ae8077091c1cd81df0762111c20d80710075012e01a829f004d00c602c80ef010e025a013c035004e00c414482a101c500c601a8027056a0a5c13a80d501ba0cb4062811f0542057415183a1048e02b407180410242051c1b78373069e040402282c3061e00b41988031015e077c01d826e804f005401a80f1002a00d402b845f012d005600a8027019600c61ea8034804f082c01b8014803707d41114015802a04bc0654015806a0cb400a80c3075100560578027011a070c08280cd03b600840de801b018a035406e832d048e018c0188045058602ec02a80b5026a10dc060810d084e0fec0378075081e01fc07680eb032603cc0d980cf024a026418d806706620b6400a803905da08140254067805a0c4403382e306fa0b24036403180c6040c00d80c5048e02bc013808d0386041406681db004206f401a80d501ba0bac07b80ad00fa0b941258437021a111c1fd840f032606cc09280c7066200c203ec0af004e02340e180cd03b600840de80d501fa0c742b281b3019e05ec20740638036031412380af004e) (ReplayFast.packedGroup 2 0x9400884d1029a02f427583a107d2002421780f50866105c21b8407083e0fec207844f0016098c0e584fb0722001c01b83e5023a041c0e1805900d204d2004c0050022000401980bd004a13ac03584d107420124004824704c613ec25a82c1042600dc0e1811c8013004400c40058002000c0048001004a)) (q (ReplayFast.packedGroup 1 0x3a4000c01100060004142852f0162001405e8025025200dc01f4003802200d4000804d0002000c0088001017a009400382470015001e00080050066) (ReplayFast.packedGroup 0 0x82570005000600080e28007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2233204 : (runProg 5 (evenMask 217) (s2233204,get4 s2233204 0) p2233204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h56 h58 h59 h64 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2233204 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1733 100),Z3568,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z496 u43 43),Z2358,Z3977,(R Z496 u43 43)⟩,⟨Z950,Z2662,Z4144,Z950⟩,⟨Z1369,(R u121 Z3026 121),Z1369,Z1369⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1900 u69 69),Z3776,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z628 u69 69),(R u107 Z2414 107),Z4011,(R Z628 u69 69)⟩,⟨Z1057,Z2722,Z1057,Z1057⟩,⟨Z1390,(R u57 Z3122 57),Z1390,Z1390⟩⟩,⟨⟨(R u70 Z279 70),(R u120 Z2045 120),Z3868,(R u70 Z279 70)⟩,⟨(R Z786 u96 96),(R u57 Z2493 57),Z4055,(R Z786 u96 96)⟩,⟨(R u71 Z1153 71),(R u120 Z2790 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1481,(R u64 Z3270 64),Z1481,Z1481⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u107 Z2221 107) u108 108),Z3938,(R u7 (R u6 Z317 6) 7)⟩,⟨Z889,(R Z2588 u122 122),Z4085,Z889⟩,⟨(R u121 Z1257 121),(R u120 Z2841 120),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨(R u32 Z1541 32),Z3384,(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1775 100),Z3577,(R u65 Z25 65)⟩,⟨(R u107 Z516 107),Z2367,Z3983,(R u107 Z516 107)⟩,⟨Z977,(R u120 (R u100 Z2679 100) 120),Z4148,Z977⟩,⟨Z1373,(R u121 Z3038 121),Z1373,Z1373⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1944 70),Z3789,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z673 70),(R u107 Z2420 107),Z4016,(R u70 Z673 70)⟩,⟨(R u70 Z1091 70),(R Z2751 u125 125),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1403,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1403,Z1403⟩⟩,⟨⟨(R u7 Z287 7),(R u44 Z2119 44),Z3898,(R u7 Z287 7)⟩,⟨(R u1 Z798 1),(R u121 Z2522 121),Z4060,(R u1 Z798 1)⟩,⟨(R u120 Z1196 120),(R u120 Z2794 120),(R u120 Z1196 120),(R u120 Z1196 120)⟩,⟨Z1487,(R u64 (R u32 Z3280 32) 64),Z1487,Z1487⟩⟩,⟨⟨(R u1 Z370 1),(R u44 Z2242 44),Z3949,(R u1 Z370 1)⟩,⟨Z907,(R Z2593 u122 122),Z4115,Z907⟩,⟨(R Z1292 u58 58),(R u120 Z2897 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1576,Z3425,Z1576,Z1576⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u107 Z1789 107),Z3596,(R u65 Z33 65)⟩,⟨(R Z575 u108 108),Z2372,Z3997,(R Z575 u108 108)⟩,⟨Z1003,(R u120 Z2686 120),Z4155,Z1003⟩,⟨Z1377,(R u64 (R u44 Z3069 44) 64),Z1377,Z1377⟩⟩,⟨⟨Z188,(R u71 Z1993 71),Z3830,Z188⟩,⟨(R u70 Z679 70),Z2435,Z4031,(R u70 Z679 70)⟩,⟨(R u70 Z1103 70),Z2759,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1428,(R Z3237 u59 59),Z1428,Z1428⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3918,(R u71 Z308 71)⟩,⟨Z860,(R u121 Z2529 121),Z4066,Z860⟩,⟨(R u57 Z1229 57),Z2817,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1517,Z3319,Z1517,Z1517⟩⟩,⟨⟨Z431,(R (R Z2323 u105 105) u125 125),Z3964,Z431⟩,⟨Z925,Z2641,Z4132,Z925⟩,⟨(R Z1318 u122 122),(R (R u120 Z2910 120) u128 128),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨(R u32 Z1608 32),Z3498,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1852,Z3707,(R u70 (R u65 Z62 65) 70)⟩,⟨Z580,Z2396,Z4003,Z580⟩,⟨(R Z1027 u5 5),Z2700,Z4165,(R Z1027 u5 5)⟩,⟨Z1384,(R u57 Z3112 57),Z1384,Z1384⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z2000 71),Z3841,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z729 71),(R (R Z2484 u108 108) u128 128),Z4047,(R u71 Z729 71)⟩,⟨(R u71 Z1144 71),(R u120 Z2783 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R Z1476 u125 125),(R (R Z3261 u125 125) u128 128),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u71 Z312 71),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z3929,(R u71 Z312 71)⟩,⟨Z875,Z2554,Z4076,Z875⟩,⟨(R u121 Z1249 121),(R u120 Z2837 120),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1534,Z3341,Z1534,Z1534⟩⟩,⟨⟨Z451,Z2334,Z3973,Z451⟩,⟨Z939,Z2646,Z4139,Z939⟩,⟨(R Z1344 u59 59),(R u121 Z2936 121),(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨Z1693,Z3522,Z1693,Z1693⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1744,Z3570,(R u65 Z21 65)⟩,⟨(R u107 Z504 107),Z2359,Z3978,(R u107 Z504 107)⟩,⟨Z951,(R u120 Z2674 120),Z4145,Z951⟩,⟨Z1370,(R u121 (R u107 Z3028 107) 121),Z1370,Z1370⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1901 u69 69),Z3780,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z667 70),(R u107 Z2415 107),Z4012,(R u70 Z667 70)⟩,⟨(R u6 Z1063 6),(R Z2747 u125 125),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u32 Z1393 32),(R u57 Z3123 57),(R u32 Z1393 32),(R u32 Z1393 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 (R u100 Z2049 100) 120),Z3875,(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z789 u96 96),(R u57 Z2499 57),Z4056,(R Z789 u96 96)⟩,⟨(R u71 Z1155 71),(R u120 Z2791 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u32 Z1482 32),(R u64 (R u32 Z3271 32) 64),(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u44 Z2235 44),Z3943,(R u7 (R u6 Z318 6) 7)⟩,⟨Z894,(R Z2589 u122 122),Z4087,Z894⟩,⟨(R u121 Z1258 121),Z2849,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1547,Z3385,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 (R u100 Z1777 100) 107),Z3579,(R u65 Z26 65)⟩,⟨(R u107 Z519 107),Z2368,Z3985,(R u107 Z519 107)⟩,⟨Z980,(R u120 Z2680 120),Z4150,Z980⟩,⟨Z1374,(R u121 (R u107 Z3039 107) 121),Z1374,Z1374⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1949 70),Z3803,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z674 70),(R u107 Z2425 107),Z4021,(R u70 Z674 70)⟩,⟨(R u70 Z1097 70),(R Z2752 u125 125),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1404,(R (R (R Z3206 u122 122) u125 125) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2126,Z3902,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u65 Z821 65),(R u121 Z2523 121),Z4061,(R u65 Z821 65)⟩,⟨(R u120 Z1202 120),Z2796,(R u120 Z1202 120),(R u120 Z1202 120)⟩,⟨(R u32 Z1493 32),(R u64 (R u32 Z3283 32) 64),(R u32 Z1493 32),(R u32 Z1493 32)⟩⟩,⟨⟨(R u65 Z396 65),Z2276,Z3951,(R u65 Z396 65)⟩,⟨Z913,Z2594,Z4118,Z913⟩,⟨(R Z1293 u58 58),(R (R u120 Z2906 120) u128 128),(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1578,Z3427,Z1578,Z1578⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u100 Z1849 100) u108 108),Z3614,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z577 u108 108),Z2374,Z3999,(R Z577 u108 108)⟩,⟨Z1013,(R u100 Z2689 100),Z4157,Z1013⟩,⟨Z1378,(R (R (R Z3099 u108 108) u122 122) u128 128),Z1378,Z1378⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1994 71),Z3833,(R u6 Z255 6)⟩,⟨Z686,(R u64 (R u44 Z2441 44) 64),Z4032,Z686⟩,⟨(R u7 Z1122 7),Z2760,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1450,(R (R Z3258 u125 125) u128 128),Z1450,Z1450⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3924,(R u71 Z309 71)⟩,⟨Z863,(R u121 Z2531 121),Z4068,Z863⟩,⟨(R u57 Z1234 57),Z2820,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨Z1525,Z3320,Z1525,Z1525⟩⟩,⟨⟨Z437,(R (R Z2325 u105 105) u125 125),Z3965,Z437⟩,⟨Z926,Z2643,Z4135,Z926⟩,⟨(R Z1319 u122 122),(R (R u120 Z2911 120) u128 128),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨(R u65 Z1673 65),Z3508,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1860,Z3735,(R u70 (R u65 Z66 65) 70)⟩,⟨Z590,Z2398,Z4005,Z590⟩,⟨Z1034,Z2704,Z4166,Z1034⟩,⟨(R u32 Z1386 32),(R u57 Z3116 57),(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z2002 71),Z3854,(R u70 Z271 70)⟩,⟨(R u71 Z730 71),(R (R Z2486 u108 108) u128 128),Z4048,(R u71 Z730 71)⟩,⟨(R u71 Z1146 71),Z2784,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R Z1477 u125 125),(R Z3263 u125 125),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3933,(R u71 Z313 71)⟩,⟨Z880,(R Z2562 u58 58),Z4079,Z880⟩,⟨(R u121 Z1251 121),(R u120 Z2838 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨(R u32 Z1535 32),Z3372,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨Z459,Z2335,Z3974,Z459⟩,⟨Z942,Z2647,Z4140,Z942⟩,⟨(R Z1345 u59 59),(R u121 Z2938 121),(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨Z1710,Z3563,Z1710,Z1710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1758,Z3572,(R u65 Z22 65)⟩,⟨(R u107 Z507 107),Z2361,Z3979,(R u107 Z507 107)⟩,⟨Z974,(R u100 Z2676 100),Z4146,Z974⟩,⟨Z1371,(R u121 Z3036 121),Z1371,Z1371⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1940 70),Z3783,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z668 70),Z2416,Z4013,(R u70 Z668 70)⟩,⟨(R u6 Z1076 6),(R Z2748 u125 125),(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u32 Z1394 32),(R u57 Z3124 57),(R u32 Z1394 32),(R u32 Z1394 32)⟩⟩,⟨⟨(R u7 Z285 7),(R u120 (R u100 Z2054 100) 120),Z3881,(R u7 Z285 7)⟩,⟨(R Z790 u96 96),(R u121 Z2516 121),Z4057,(R Z790 u96 96)⟩,⟨(R u71 Z1156 71),(R u120 Z2792 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u32 Z1484 32),(R u64 (R u32 Z3274 32) 64),(R u32 Z1484 32),(R u32 Z1484 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u44 Z2236 44),Z3945,(R u71 (R u70 Z343 70) 71)⟩,⟨Z897,(R Z2591 u122 122),Z4088,Z897⟩,⟨Z1269,Z2850,Z1269,Z1269⟩,⟨Z1573,Z3422,Z1573,Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 (R u100 Z1780 100) 107),Z3589,(R u65 Z27 65)⟩,⟨Z559,Z2369,Z3987,Z559⟩,⟨Z985,(R u100 Z2683 100),Z4152,Z985⟩,⟨Z1375,(R u121 Z3040 121),Z1375,Z1375⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1950 70),Z3805,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z676 70),(R u107 Z2427 107),Z4024,(R u70 Z676 70)⟩,⟨(R u70 Z1100 70),Z2753,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1409,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1409,Z1409⟩⟩,⟨⟨(R u71 Z301 71),(R Z2142 u58 58),Z3904,(R u71 Z301 71)⟩,⟨(R u65 Z824 65),(R u121 Z2525 121),Z4062,(R u65 Z824 65)⟩,⟨(R u57 Z1220 57),Z2797,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨Z1514,Z3317,Z1514,Z1514⟩⟩,⟨⟨(R Z417 u105 105),Z2297,Z3957,(R Z417 u105 105)⟩,⟨Z916,(R Z2615 u59 59),Z4120,Z916⟩,⟨Z1312,(R (R u120 Z2907 120) u128 128),Z1312,Z1312⟩,⟨Z1579,Z3488,Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u100 Z1850 100) u108 108),Z3616,(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z578 u108 108),Z2377,Z4000,(R Z578 u108 108)⟩,⟨Z1019,(R u120 (R u100 Z2690 100) 120),Z4159,Z1019⟩,⟨(R u32 Z1380 32),(R u57 Z3106 57),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1997 71),Z3835,(R u6 Z256 6)⟩,⟨(R u71 Z720 71),Z2463,Z4040,(R u71 Z720 71)⟩,⟨(R u7 Z1129 7),(R u120 Z2781 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1451,(R (R Z3259 u125 125) u128 128),Z1451,Z1451⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z2169 u108 108) u122 122),Z3925,(R u71 Z310 71)⟩,⟨Z868,(R u121 Z2532 121),Z4069,Z868⟩,⟨(R u57 Z1235 57),(R u120 Z2833 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨Z1526,Z3335,Z1526,Z1526⟩⟩,⟨⟨Z440,Z2329,Z3967,Z440⟩,⟨Z929,Z2644,Z4137,Z929⟩,⟨(R Z1320 u122 122),(R u57 Z2926 57),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R u65 Z1679 65),Z3509,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1866,Z3737,(R u70 (R u65 Z67 65) 70)⟩,⟨Z596,(R u107 Z2409 107),Z4009,Z596⟩,⟨(R Z1051 u69 69),Z2707,Z4167,(R Z1051 u69 69)⟩,⟨(R u32 Z1387 32),(R u57 Z3117 57),(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z2003 71),Z3861,(R u70 Z273 70)⟩,⟨(R u71 Z732 71),(R (R Z2487 u108 108) u128 128),Z4049,(R u71 Z732 71)⟩,⟨(R u71 Z1150 71),Z2787,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1479 u125 125),(R u64 Z3265 64),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z3934,(R u71 (R Z314 u69 69) 71)⟩,⟨Z884,(R Z2563 u58 58),Z4081,Z884⟩,⟨(R u121 Z1252 121),(R u120 Z2839 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨(R u32 Z1537 32),Z3373,(R u32 Z1537 32),(R u32 Z1537 32)⟩⟩,⟨⟨Z460,Z2336,Z3975,Z460⟩,⟨Z945,Z2651,Z4141,Z945⟩,⟨(R Z1346 u59 59),(R u121 Z2943 121),(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨(R u100 Z1722 100),Z3564,(R u100 Z1722 100),(R u100 Z1722 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 (R u100 Z1774 100) 107),Z3574,(R u65 Z23 65)⟩,⟨(R u107 Z510 107),Z2366,Z3981,(R u107 Z510 107)⟩,⟨Z976,(R u120 Z2678 120),Z4147,Z976⟩,⟨Z1372,(R u121 (R u107 Z3037 107) 121),Z1372,Z1372⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1941 70),Z3786,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z670 70),Z2418,Z4014,(R u70 Z670 70)⟩,⟨(R u70 Z1089 70),(R Z2750 u125 125),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1395,Z3204,Z1395,Z1395⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z2070 57),Z3882,(R u7 Z286 7)⟩,⟨(R u1 Z795 1),(R u121 Z2519 121),Z4058,(R u1 Z795 1)⟩,⟨(R u120 Z1193 120),(R u120 Z2793 120),(R u120 Z1193 120),(R u120 Z1193 120)⟩,⟨(R u32 Z1485 32),(R u64 (R u32 Z3277 32) 64),(R u32 Z1485 32),(R u32 Z1485 32)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u44 Z2239 44),Z3947,(R u71 (R u70 Z345 70) 71)⟩,⟨Z898,(R Z2592 u122 122),Z4089,Z898⟩,⟨(R Z1291 u58 58),Z2858,(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1575,Z3424,Z1575,Z1575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z1786 107),Z3593,(R u65 Z32 65)⟩,⟨Z574,Z2371,Z3993,Z574⟩,⟨Z1001,(R u120 (R u100 Z2685 100) 120),Z4153,Z1001⟩,⟨(R u32 Z1376 32),(R u121 (R u107 Z3041 107) 121),(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨(R u100 Z187 100),(R u70 Z1951 70),Z3823,(R u100 Z187 100)⟩,⟨(R u70 Z677 70),Z2432,Z4029,(R u70 Z677 70)⟩,⟨(R u70 Z1102 70),Z2758,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1415,(R (R Z3210 u122 122) u128 128),Z1415,Z1415⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3907,(R u71 Z303 71)⟩,⟨Z845,(R u121 Z2528 121),Z4063,Z845⟩,⟨(R u57 Z1223 57),Z2806,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1516,Z3318,Z1516,Z1516⟩⟩,⟨⟨Z421,Z2299,Z3963,Z421⟩,⟨Z921,(R Z2620 u59 59),Z4122,Z921⟩,⟨(R Z1317 u122 122),(R (R u120 Z2909 120) u128 128),(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R Z1581 u96 96),Z3489,(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u100 Z1851 100) u108 108),Z3620,(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z579 u108 108),Z2382,Z4001,(R Z579 u108 108)⟩,⟨Z1022,(R u120 (R u100 Z2692 100) 120),Z4161,Z1022⟩,⟨(R u32 Z1382 32),(R u57 Z3111 57),(R u32 Z1382 32),(R u32 Z1382 32)⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1999 71),Z3837,(R u6 Z257 6)⟩,⟨(R u71 Z721 71),(R (R Z2482 u108 108) u128 128),Z4045,(R u71 Z721 71)⟩,⟨(R u7 Z1130 7),(R u120 Z2782 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1456,(R (R Z3260 u125 125) u128 128),Z1456,Z1456⟩⟩,⟨⟨(R u71 Z311 71),(R u107 Z2214 107),Z3927,(R u71 Z311 71)⟩,⟨Z873,Z2541,Z4074,Z873⟩,⟨(R u121 Z1246 121),(R u120 Z2834 120),(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨(R Z1528 u96 96),Z3339,(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩,⟨⟨Z450,Z2330,Z3969,Z450⟩,⟨Z937,Z2645,Z4138,Z937⟩,⟨Z1322,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1322,Z1322⟩,⟨(R u65 Z1685 65),Z3515,(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1869,Z3775,(R u70 (R u65 Z68 65) 70)⟩,⟨Z599,(R u107 Z2413 107),Z4010,Z599⟩,⟨(R Z1053 u69 69),Z2721,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u32 Z1388 32),(R u57 Z3118 57),(R u32 Z1388 32),(R u32 Z1388 32)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z2004 71),Z3866,(R u70 Z278 70)⟩,⟨Z772,(R u57 Z2490 57),Z4052,Z772⟩,⟨(R u71 Z1152 71),Z2788,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1480 u125 125),(R u64 (R u32 Z3268 32) 64),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z3936,(R u7 (R u6 Z316 6) 7)⟩,⟨Z886,(R Z2565 u58 58),Z4082,Z886⟩,⟨(R u121 Z1255 121),(R u120 Z2840 120),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨(R u32 Z1538 32),Z3382,(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩,⟨⟨Z474,Z2357,Z3976,Z474⟩,⟨Z947,Z2656,Z4142,Z947⟩,⟨(R Z1347 u59 59),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z1347 u59 59),(R Z1347 u59 59)⟩,⟨(R u100 Z1731 100),Z3566,(R u100 Z1731 100),(R u100 Z1731 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2233204 ok2233204)

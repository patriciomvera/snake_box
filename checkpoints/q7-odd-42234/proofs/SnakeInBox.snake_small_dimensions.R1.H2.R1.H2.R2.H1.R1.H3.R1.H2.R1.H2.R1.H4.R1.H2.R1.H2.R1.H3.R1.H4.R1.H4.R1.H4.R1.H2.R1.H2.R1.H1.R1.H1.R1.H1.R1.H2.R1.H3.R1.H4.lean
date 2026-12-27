import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2388762 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (lf 58827831877675) (lf 12175328513094859710530) (lf 495452590436827174)) (node (node (lf 1695903) (lf 139269) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 101553901350691461298487312) (lf 1941613)) (node (node (lf 14631026843) (lf 10200743953) (lf 14631026843) (lf 14631026843)) (lf 16980123837) (lf 122060556427466) (lf 132507192058063)) (node (node (lf 7084274890716363292816) (lf 12885426234) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13356277955) (lf 53332690051105) (lf 8523726910))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (lf 7315267629) (lf 5436448837) (lf 7584161895)) (node (node (lf 5570224147) (lf 14630469637) (lf 5570224147) (lf 5570224147)) (lf 1548453) (lf 6107586579) (lf 110016382146554406048989228)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 34638576148527) (lf 123709890977997) (lf 62129856946257)) (node (node (lf 10773348923201055662084) (lf 131954281152576) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 15369576645) (lf 123710025113761) (lf 141304358904033))) (node (node (node (lf 7379454313395251101828) (lf 3162439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 1695823) (lf 132506789404901)) (node (node (lf 3691241495) (lf 139271) (lf 3691241495) (lf 3691241495)) (lf 35737953558553) (lf 51682952757318) (lf 139104127590573)) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (lf 139650795946142) (lf 1826911) (lf 132507191877809)) (node (node (lf 88859811084653856798556166) (lf 138553095848026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1035941177416278150) (lf 6778806307) (lf 3227907))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 14966972619) (lf 61030211084331)) (node (node (lf 7969714099905612644488) (lf 14630469639) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279256166205571098) (lf 15101272265) (lf 69826572574767)) (node (node (lf 53330676293663) (lf 126455112319016) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595545776) (lf 8523603999) (lf 8389492828)) (node (node (lf 101716168335525) (lf 139653412798566) (lf 101716168335525) (lf 101716168335525)) (lf 128107132035269) (lf 128108474179749) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (lf 10994736874783114616866) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 123709085556937) (lf 62129722712109)) (node (node (lf 6241361947) (lf 442385) (lf 6241361947) (lf 6241361947)) (lf 16980091037) (lf 122060489179290) (lf 140203773485287)) (node (node (lf 8265006124671490523280) (lf 15301640250) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1613893) (lf 436900847076180000) (lf 141304358887647))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 7315628109) (lf 7047274537)) (node (node (lf 10537345173) (lf 15301640197) (lf 10537345173) (lf 10537345173)) (lf 12416491669) (lf 14832672917) (lf 132507057873069)) (node (node (lf 14832607389) (lf 15704342545) (lf 14832607389) (lf 14832607389)) (lf 69823216705567) (lf 16980353243) (lf 508967238281003088)) (node (node (lf 15369347237) (lf 123158724870216) (lf 15369347237) (lf 15369347237)) (lf 4899528771) (lf 141302345441489) (lf 141304224686273))) (node (node (node (lf 368645) (lf 3162443) (lf 368645) (lf 368645)) (lf 3154468903) (lf 7449747535) (lf 132506789404841)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 3825655833) (lf 51682550005782) (lf 9298240007368015970476)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 292768064398032928) (lf 53332690034719) (lf 141303419314353)) (node (node (lf 126455112851590) (lf 128657893703776) (lf 126455112851590) (lf 126455112851590)) (lf 40136939708425) (lf 7181459523) (lf 3318163))) (node (node (node (lf 385041) (lf 3211631) (lf 385041) (lf 385041)) (lf 1450033) (lf 16040845519) (lf 61030076801099)) (node (node (lf 7969822190145161560200) (lf 15301640199) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088820228122) (lf 123159866572952) (lf 69826438324303)) (node (node (lf 53330676293657) (lf 139649252048936) (lf 53330676293657) (lf 53330676293657)) (lf 9445602263833815416992) (lf 123710025195679) (lf 141304224653533)) (node (node (lf 97318121808009) (lf 138554572243056) (lf 97318121808009) (lf 97318121808009)) (lf 128107668906121) (lf 127558718357668) (lf 3293455)))) (node (node (node (node (lf 172037) (lf 3326245) (lf 172037) (lf 172037)) (lf 15704899755) (lf 129207314768067) (lf 127558852591782)) (node (node (lf 1187977) (lf 442373) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 8265082710607389065360) (lf 68726792478765)) (node (node (lf 4093878293) (lf 12885426193) (lf 4093878293) (lf 4093878293)) (lf 35738356244527) (lf 53332555816989) (lf 140203773485231)) (node (node (lf 2886000675) (lf 16912449594) (lf 2886000675) (lf 2886000675)) (lf 11953832472922519257092) (lf 123710025212121) (lf 140754603065566))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 15906480331) (lf 62129454227497)) (node (node (lf 1237015) (lf 15704342533) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 14497120404) (lf 139104127639757)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 96114251527134608856825886) (lf 15101305037) (lf 508966138500743216)) (node (node (lf 56627600613411) (lf 131954818023496) (lf 56627600613411) (lf 56627600613411)) (lf 6912811079) (lf 8302034753247350751392) (lf 1157564759124345024))) (node (node (node (lf 9887797121271134814212) (lf 3211601) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 6375989319) (lf 128108474212521)) (node (node (lf 3246879172297385738248) (lf 442375) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825541145) (lf 6510288921) (lf 62129856929895)) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (lf 141300197744829) (lf 69825498701903) (lf 8892402629997261095088)) (node (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 3837319128084159971336) (lf 59930162274341) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 62127843434569) (lf 486447590205374506)) (node (node (lf 50031738740763) (lf 15704342535) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311931) (lf 51133398278219) (lf 110620845065368920025317422)) (node (node (lf 106113677910173) (lf 14630469686) (lf 106113677910173) (lf 106113677910173)) (lf 5570601027) (lf 140202699612319) (lf 140754468831452)) (node (lf 128104984289417) (lf 8560262138234951729288) (lf 61029808365639) (lf 3277077)))) (node (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (lf 4094009387) (lf 1679437) (lf 62129454243941)) (node (node (lf 1543675923) (lf 12885426181) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 745555) (lf 68727060930637)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 35738356211743) (lf 68725987057693) (lf 9372026984762365821102)) (node (node (lf 55528088969251) (lf 123158187999296) (lf 55528088969251) (lf 55528088969251)) (lf 13758931139) (lf 123710025179345) (lf 140203706269886))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 14832738501) (lf 7584161865)) (node (node (lf 2080579607) (lf 16912449541) (lf 2080579607) (lf 2080579607)) (lf 279253966913847318) (lf 6376022087) (lf 132507057823917)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 105565935485086) (lf 139103322218653) (lf 141303419363561)) (node (node (lf 56628003266595) (lf 125358956118106) (lf 56628003266595) (lf 56628003266595)) (lf 127007083520195) (lf 9445746396616225063072) (lf 3162371))) (node (node (node (lf 1286277) (lf 3277149) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 14027448519) (lf 1049465172316979368)) (node (node (lf 101715631349909) (lf 12885426183) (lf 101715631349909) (lf 101715631349909)) (lf 12416524441) (lf 6510288969) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744817) (lf 6376087583) (lf 811091)) (node (node (lf 3837174991453258285064) (lf 139653278580836) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 114912455614601) (lf 486444291670442020) (lf 3244301))) (node (node (node (lf 1302663) (lf 57349) (lf 1302663) (lf 1302663)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 130857723322538)) (node (node (lf 10404369013426501156891) (lf 16912449543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311901) (lf 423388948615217178) (lf 140203907735787)) (node (node (lf 106113677893785) (lf 15704342582) (lf 106113677893785) (lf 106113677893785)) (lf 6644359235) (lf 1144037465621381278) (lf 139104060407996)) (node (lf 8560118005452542083208) (lf 58829979623499) (lf 495453140528414758) (lf 3277079))))) (node (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 1695919) (lf 1187845) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 123709085573321) (lf 62129722712165)) (node (node (lf 1286173) (lf 10201735192) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 122060556427418) (lf 132507192058031)) (node (node (lf 8264866511433774596240) (lf 13422362682) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13624713411) (lf 53332689952801) (lf 8523595838))) (node (node (node (lf 188423) (lf 3326251) (lf 188423) (lf 188423)) (lf 4094009381) (lf 6241787981) (lf 62129454243913)) (node (node (lf 369309464572100627) (lf 14630821978) (lf 369309464572100627) (lf 369309464572100627)) (lf 1548437) (lf 14832836805) (lf 132507057873125)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 34638576148511) (lf 139103322218715) (lf 62129856946225)) (node (node (lf 11611218085) (lf 138551351017536) (lf 11611218085) (lf 11611218085)) (lf 15369609413) (lf 141302345474265) (lf 141304358904001))) (node (node (node (lf 237585) (lf 3211591) (lf 237585) (lf 237585)) (lf 3288719399) (lf 5436465227) (lf 128108608659657)) (node (node (lf 84022336846697872777953286) (lf 1187847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362543159) (lf 51682952757270) (lf 9298240007368016167116)) (node (node (lf 3468267126628559306774) (lf 119856968712216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1581121) (lf 6510338139) (lf 141303419347177)) (node (node (lf 88859811120685952352403462) (lf 139652607492186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1035941177349128326) (lf 7181492323) (lf 3252619))) (node (node (node (lf 1679533) (lf 3342687) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 16040714443) (lf 59930565173323)) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088887476266) (lf 15101272217) (lf 69826438324327)) (node (node (lf 35736342732825) (lf 128654135607336) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933595545760) (lf 105785658228184424664121374) (lf 8389492796)) (node (node (lf 92919941079177) (lf 131957099724906) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906181) (lf 130307497435301) (lf 3211535)))) (node (node (node (node (lf 13020217476) (lf 3195173) (lf 13020217476) (lf 13020217476)) (lf 129204361732267) (lf 120410416439491) (lf 130857454854342)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 132504104607919) (lf 132505178579145) (lf 68726792478821)) (node (node (lf 2214830101) (lf 1187894) (lf 2214830101) (lf 2214830101)) (lf 1135012671898615964) (lf 1810525) (lf 131407411994831)) (node (node (lf 2617548835) (lf 15435874362) (lf 2617548835) (lf 2617548835)) (lf 55530236715075) (lf 436900847076114464) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3178809) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 14027432139) (lf 57731273269289)) (node (node (lf 10537345173) (lf 15301910628) (lf 10537345173) (lf 10537345173)) (lf 12684927125) (lf 14765719748) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 14832853149) (lf 508967238281003056)) (node (node (lf 1026915284316102788) (lf 125357748158536) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56629748359235) (lf 123709622460577) (lf 141304224555201))) (node (node (node (lf 630789) (lf 3195211) (lf 630789) (lf 630789)) (lf 4228243499) (lf 5302214727) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 10201653272) (lf 18143619768329) (lf 18143619768329)) (lf 35737953443865) (lf 1777753) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 292766964886405152) (lf 6510338127) (lf 132506789224625)) (node (node (lf 126455515504774) (lf 131956428636256) (lf 126455515504774) (lf 126455515504774)) (lf 44535120437257) (lf 7181459491) (lf 3326211))) (node (node (node (lf 647185) (lf 3244399) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 8781650092566125297862) (lf 495455339820105802)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 1794139) (lf 69826438324271)) (node (node (lf 87045020344130017658339344) (lf 475190) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1597507) (lf 140202833862863) (lf 141304224653501)) (node (node (lf 128104984289445) (lf 139654083887216) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443769540) (lf 129757741613220) (lf 3326223)))) (node (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (lf 1417261) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 1089590) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 6241361941) (lf 12886089792) (lf 6241361941) (lf 6241361941)) (lf 35738356244511) (lf 68725718605901) (lf 140203773452495)) (node (node (lf 6644129827) (lf 17046683706) (lf 6644129827) (lf 6644129827)) (lf 11953940561512599404548) (lf 123710025212113) (lf 140754603065534))) (node (node (node (lf 40134926082057) (lf 3309887) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 14027432133) (lf 7047258185)) (node (node (lf 30238247673875) (lf 15704563818) (lf 30238247673875) (lf 30238247673875)) (lf 34088619008038) (lf 14765555860) (lf 139104127639725)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 96114251522628260181950494) (lf 16980386013) (lf 132507192107241)) (node (node (lf 30239724216359) (lf 138551887888456) (lf 30239724216359) (lf 30239724216359)) (lf 6912794691) (lf 9445746397716005191840) (lf 1157564759124213952))) (node (node (node (lf 1286289) (lf 3342673) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 7449731143) (lf 132506789159081)) (node (node (lf 3246879176145877778440) (lf 1105974) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 11511056563710617518104) (lf 729161) (lf 69826572574827)) (node (node (lf 12819095703) (lf 11274731560) (lf 12819095703) (lf 12819095703)) (lf 106115691389105) (lf 69825498701855) (lf 9445818464107209818288)) (node (node (lf 26940786663433) (lf 128658162139236) (lf 26940786663433) (lf 26940786663433)) (lf 3837319128084159954952) (lf 486445941139456068) (lf 3326217))) (node (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 62128917192783) (lf 495454789460115498)) (node (node (lf 50031738707987) (lf 15704580202) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 51133398278171) (lf 110621361578709332567638062)) (node (node (lf 106113677910169) (lf 15033172022) (lf 106113677910169) (lf 106113677910169)) (lf 6644342851) (lf 1144037465621479630) (lf 140754468831420)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 56631493189671) (lf 3162391)))) (node (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 5436448843) (lf 7047274597)) (node (node (lf 1812111379) (lf 12885991488) (lf 1812111379) (lf 1812111379)) (lf 1548473) (lf 680003) (lf 68727060930605)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 69823350956087) (lf 12839366271999406604316) (lf 9372026984762097385646)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 15369543875) (lf 141302345490649) (lf 141304359002353))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 15906480325) (lf 7584161833)) (node (node (lf 3691192343) (lf 16912523388) (lf 3691192343) (lf 3691192343)) (lf 34088551759894) (lf 6376022039) (lf 139104396091597)) (node (node (lf 6375596059) (lf 10200989720) (lf 6375596059) (lf 6375596059)) (lf 139650863194286) (lf 16980353229) (lf 132507192074449)) (node (node (lf 56628540137507) (lf 126458467762266) (lf 56628540137507) (lf 56628540137507)) (lf 127007486173379) (lf 6913040483) (lf 3187075))) (node (node (node (lf 1417349) (lf 3342685) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 14966989007) (lf 1080992019110232232)) (node (node (lf 119307817394325) (lf 12886007872) (lf 119307817394325) (lf 119307817394325)) (lf 106115288604825) (lf 53332287234073) (lf 62129856897103)) (node (node (lf 1318945) (lf 119858042454056) (lf 1318945) (lf 1318945)) (lf 141300197728417) (lf 69825364451407) (lf 802898)) (node (node (lf 3837174995301750325256) (lf 128658296356966) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 128107668906183) (lf 486445941139210276) (lf 3260685))) (node (node (node (lf 1433735) (lf 1105925) (lf 1433735) (lf 1433735)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 16912539772) (lf 120407194837147) (lf 120407194837147)) (lf 11658630518499585654812) (lf 414381199000682522) (lf 132507192090831)) (node (node (lf 123705863938201) (lf 16107044918) (lf 123705863938201) (lf 123705863938201)) (lf 5570650179) (lf 1144036915530023070) (lf 2089087)) (node (lf 8560118009301034123400) (lf 58829979639883) (lf 4058752127208773959718) (lf 3162395))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 1089553) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 139101174472861) (lf 999920078253801626) (lf 140203907735759)) (node (node (lf 8265006124671624773776) (lf 14630469690) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13624729795) (lf 53332555735073) (lf 69826371108926))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (lf 7315234853) (lf 7315529805) (lf 62129454243881)) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (lf 1351829) (lf 14832836757) (lf 139104396091627)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 123709890977949) (lf 62129856716849)) (node (node (lf 125905692598437) (lf 139650862661696) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 123709890896033) (lf 141304358772929))) (node (node (node (lf 368657) (lf 3227975) (lf 368657) (lf 368657)) (lf 4228259887) (lf 5436465223) (lf 128108608659625)) (node (node (lf 10201784454) (lf 1105937) (lf 10201784454) (lf 10201784454)) (lf 31339772715033) (lf 48384015122454) (lf 9298240007368016167084)) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (lf 292768064666533936) (lf 53332690034767) (lf 141303419347153)) (node (node (lf 127005338443943) (lf 125359358771296) (lf 127005338443943) (lf 127005338443943)) (lf 1646665) (lf 6913024067) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3342701) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14966972615) (lf 59930565173291)) (node (node (lf 7969822186296669536392) (lf 15033171975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088887476250) (lf 14564270233) (lf 61030076833871)) (node (node (lf 53328528777241) (lf 131952670539816) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595480224) (lf 123710025195727) (lf 8389361724)) (node (node (lf 128104447402149) (lf 138554169589866) (lf 128104447402149) (lf 128104447402149)) (lf 128106595131529) (lf 129757943210180) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (lf 11678351531) (lf 129206509461699) (lf 130857454854310)) (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 132506252353741) (lf 59930565189677)) (node (node (lf 4093911069) (lf 475153) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 53332555817037) (lf 131407411994799)) (node (node (lf 2885984291) (lf 15704342586) (lf 2885984291) (lf 2885984291)) (lf 55530505150531) (lf 436900846807679008) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3195197) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 13758980293) (lf 7584161893)) (node (node (lf 1253525) (lf 15435874309) (lf 1253525) (lf 1253525)) (lf 103366442385556) (lf 120960776175764) (lf 130307900350669)) (node (node (lf 1302559) (lf 16107044881) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 139103053766861) (lf 508967238280806448)) (node (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 5302198343) (lf 141302345441441) (lf 141303419248833))) (node (node (node (lf 368669) (lf 3342667) (lf 368669) (lf 368669)) (lf 4228243495) (lf 6375989323) (lf 132506789388489)) (node (node (lf 3246771085906328846344) (lf 11274616839) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 4362543145) (lf 6510288969) (lf 9298240007367613317292)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 106115691421881) (lf 8523620447) (lf 9445818464107210014928)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 3837319128084159971396) (lf 1876069) (lf 3350935))) (node (node (node (lf 647175) (lf 3285391) (lf 647175) (lf 647175)) (lf 62125695688745) (lf 1712209) (lf 495455339820105770)) (node (node (lf 17044376608787) (lf 15435874311) (lf 17044376608787) (lf 17044376608787)) (lf 35738222026797) (lf 52233044189267) (lf 69826438291535)) (node (node (lf 87046200935750735069642768) (lf 12885426230) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4765294659) (lf 140202833862815) (lf 141304224522429)) (node (node (lf 128105521160357) (lf 139654889193596) (lf 128105521160357) (lf 128105521160357)) (lf 7969930299079227113608) (lf 1062977070777794724) (lf 3178773)))) (node (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (lf 3288703019) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 1450129) (lf 475141) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 6241624093) (lf 13422362641) (lf 6241624093) (lf 6241624093)) (lf 69823350956091) (lf 68725718605853) (lf 140203773452463)) (node (node (lf 441375855776923683) (lf 109964048269376) (lf 441375855776923683) (lf 441375855776923683)) (lf 13490495683) (lf 141302345490653) (lf 140754602934462))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 14832771277) (lf 7047258153)) (node (node (lf 1677910035) (lf 16107044869) (lf 1677910035) (lf 1677910035)) (lf 34088619008022) (lf 120960776175764) (lf 139104396091621)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 140200686117039) (lf 15101304989) (lf 141303419363565)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 6912860231) (lf 9445746397716005126304) (lf 1157564758318907584))) (node (node (node (lf 1417361) (lf 3178845) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 7449862223) (lf 1080992019110461640)) (node (node (lf 3246879176145877762056) (lf 475143) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12953526441) (lf 5973286937) (lf 62129856929871)) (node (node (lf 14966579351) (lf 11274764328) (lf 14966579351) (lf 14966579351)) (lf 141300197744825) (lf 6376087631) (lf 9445818464106941382832)) (node (node (lf 26940786647049) (lf 131956697071716) (lf 26940786647049) (lf 26940786647049)) (lf 114912455614661) (lf 486445941139456036) (lf 3178765))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 10404224882845128286226) (lf 16107044871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 423388948615282762) (lf 110621361574202983892762670)) (node (node (lf 123705863954585) (lf 15301640246) (lf 123705863954585) (lf 123705863954585)) (lf 5033746499) (lf 1008928926708908190) (lf 140754468700348)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 61029808136231) (lf 3211543)))) (node (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 5167996997) (lf 57731273498697)) (node (node (lf 5570207763) (lf 13422362629) (lf 5570207763) (lf 5570207763)) (lf 1515685) (lf 679955) (lf 68726792429645)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 69823350956079) (lf 12839492372788972978204) (lf 9372022478413690945710)) (node (node (lf 10773096719422698307588) (lf 126456722931776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758963909) (lf 123710025179297) (lf 141304359002337))) (node (node (node (lf 6198790635083801870468) (lf 3293509) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 15906611405) (lf 62129453998121)) (node (node (lf 30238650327059) (lf 17046683653) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 5570617367) (lf 139104396091565)) (node (node (lf 4228112407) (lf 10201022488) (lf 4228112407) (lf 4228112407)) (lf 139650863194270) (lf 16980353181) (lf 132507192074417)) (node (node (lf 56628540203047) (lf 128657491050586) (lf 56628540203047) (lf 56628540203047)) (lf 927851487757353094) (lf 7181475939) (lf 3195139))) (node (node (node (lf 1679493) (lf 3162463) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 16040730831) (lf 1080992018976014504)) (node (node (lf 119309428007061) (lf 13422362631) (lf 119309428007061) (lf 119309428007061)) (lf 105565532782744) (lf 6510288921) (lf 62129856897071)) (node (node (lf 35736342749209) (lf 123156577386536) (lf 35736342749209) (lf 35736342749209)) (lf 141300197695649) (lf 69825364451359) (lf 2072701)) (node (node (lf 3837174995301750308872) (lf 131956831289446) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 128106595147913) (lf 130307766132933) (lf 3293453))) (node (node (node (lf 1695879) (lf 1089543) (lf 1695879) (lf 1695879)) (lf 91882494649641645491191824) (lf 101553310987325458780586000) (lf 129758144315562)) (node (node (lf 10604478619) (lf 17046683655) (lf 10604478619) (lf 10604478619)) (lf 12953559213) (lf 423388398255423514) (lf 132507192090799)) (node (node (lf 123708011454621) (lf 16912449590) (lf 123708011454621) (lf 123708011454621)) (lf 6644392003) (lf 1843297) (lf 69826438225983)) (node (lf 8560118009301034107016) (lf 58829979607107) (lf 468430992672604198) (lf 3195163))))) (node (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (lf 10994520702001000833058) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 132506252353743) (lf 62129722712141)) (node (node (lf 4093878299) (lf 11275477032) (lf 4093878299) (lf 4093878299)) (lf 16980091053) (lf 120960977551514) (lf 140203907735727)) (node (node (lf 8265006124671624741008) (lf 15033172026) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 111063963566275) (lf 436900847076180048) (lf 69826371108926))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (lf 7315365933) (lf 6241755205) (lf 7047274569)) (node (node (lf 1243008891726479364) (lf 15033475168) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12685090965) (lf 14564237461) (lf 132507057873101)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 14832853197) (lf 62129722499121)) (node (node (lf 15369314469) (lf 119860189937736) (lf 15369314469) (lf 15369314469)) (lf 1630279) (lf 141302345474209) (lf 141304224686305))) (node (node (node (lf 630801) (lf 3342663) (lf 630801) (lf 630801)) (lf 7449485359) (lf 6376005711) (lf 132506789404873)) (node (node (lf 10604437638) (lf 1187975) (lf 10604437638) (lf 10604437638)) (lf 3825655849) (lf 51682952658966) (lf 8855504637150434525356)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 292768064666533920) (lf 69825498701915) (lf 141303419314385)) (node (node (lf 95668787273862) (lf 126458870415456) (lf 95668787273862) (lf 95668787273862)) (lf 44535120453701) (lf 6913024035) (lf 3293443))) (node (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 16040714439) (lf 59930564976683)) (node (node (lf 7969822190145161576584) (lf 15033491552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32989308600346) (lf 123709622395033) (lf 61030076833839)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933327044768) (lf 140202833862875) (lf 68726725247036)) (node (node (lf 128105521160359) (lf 139653681234026) (lf 128105521160359) (lf 128105521160359)) (lf 128107668971721) (lf 129757943210148) (lf 3260687)))) (node (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (lf 15704883371) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 132506252353737) (lf 68726792478797)) (node (node (lf 6241394717) (lf 1187898) (lf 6241394717) (lf 6241394717)) (lf 35738356244535) (lf 68725987057755) (lf 140203773485263)) (node (node (lf 6644080675) (lf 16107044922) (lf 6644080675) (lf 6644080675)) (lf 55530505183301) (lf 436899747296051232) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 14832738507) (lf 62129454227529)) (node (node (lf 1286293) (lf 15436128358) (lf 1286293) (lf 1286293)) (lf 34638441930775) (lf 14765719700) (lf 130307900350637)) (node (node (lf 2214846491) (lf 16107315312) (lf 2214846491) (lf 2214846491)) (lf 96111964126363120197550110) (lf 139103053766813) (lf 508967238012370992)) (node (node (lf 30239321546787) (lf 128656283091016) (lf 30239321546787) (lf 30239321546787)) (lf 56630151028807) (lf 9445746397716005191888) (lf 1157564759124345056))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (lf 7449468967) (lf 7449731147) (lf 132506789388457)) (node (node (lf 3246879176145877778452) (lf 11275395112) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362543129) (lf 794713) (lf 1957999)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (lf 106115691421857) (lf 6510338079) (lf 9445818464107210014896)) (node (node (lf 26940786663461) (lf 139653010145376) (lf 26940786663461) (lf 26940786663461)) (lf 3837319124235667931144) (lf 57731139018789) (lf 3178761))) (node (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 53331750412361) (lf 495455339819909162)) (node (node (lf 50031738724379) (lf 15436144742) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 52233044189259) (lf 69826438291503)) (node (node (lf 87046201075363972919820304) (lf 13422362678) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5033730115) (lf 140202699612367) (lf 139104127525053)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 1892455) (lf 3227925)))) (node (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 1712273) (lf 1089594) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 62129722662957)) (node (node (lf 10805813403) (lf 13422960712) (lf 10805813403) (lf 10805813403)) (lf 35738356211759) (lf 68725987057741) (lf 8855513644349823500462)) (node (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (lf 125907571876035) (lf 123710025212065) (lf 1153061708313116862))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 15906513101) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 16107217008) (lf 30238650343447) (lf 30238650343447)) (lf 30790016876566) (lf 6376071191) (lf 132507057823949)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 140200686117023) (lf 139103322218701) (lf 132507192107185)) (node (node (lf 56628540153895) (lf 123159932829786) (lf 56628540153895) (lf 56628540153895)) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 1157563658807279808))) (node (node (node (lf 1679505) (lf 3195229) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 14027448523) (lf 1080992019110461608)) (node (node (lf 88520954912905) (lf 1105978) (lf 88520954912905) (lf 88520954912905)) (lf 12953526425) (lf 729113) (lf 62129856929839)) (node (node (lf 14966841503) (lf 105564391079976) (lf 14966841503) (lf 14966841503)) (lf 106115691323553) (lf 8523604059) (lf 9445818463007429755056)) (node (node (lf 3837174995301750325284) (lf 138553766936676) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 128106595147973) (lf 468429893160960036) (lf 3195149))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 62126769446953) (lf 62127843418185) (lf 130857723322570)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311917) (lf 423388948615282714) (lf 132507192090855)) (node (node (lf 123708011454623) (lf 15435874358) (lf 123708011454623) (lf 123708011454623)) (lf 5570617411) (lf 1144037465621479582) (lf 1153060608667254972)) (node (lf 8560081976655523119240) (lf 1663051) (lf 495453140528414790) (lf 3227927)))) (node (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 7315497035) (lf 57731273498665)) (node (node (lf 1812127763) (lf 13422862408) (lf 1812127763) (lf 1812127763)) (lf 1515669) (lf 6107586627) (lf 68726792429613)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 69823350956063) (lf 15101305051) (lf 1974385)) (node (node (lf 10773348923200854310916) (lf 128655746220096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907840344261) (lf 141302345490641) (lf 141304359002305))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 8707854109071898132676) (lf 7047028777)) (node (node (lf 3691175955) (lf 17046741118) (lf 3691175955) (lf 3691175955)) (lf 35737953558569) (lf 6375923735) (lf 139104127590605)) (node (node (lf 6375596055) (lf 105563317338136) (lf 6375596055) (lf 6375596055)) (lf 1144019871287591070) (lf 9298167940976811278492) (lf 141303419363537)) (node (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1035937878814244998) (lf 6778806339) (lf 3219847))) (node (node (node (lf 1417373) (lf 3211615) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 13893198023) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 13422878792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399019) (lf 5973286937) (lf 69826572574799)) (node (node (lf 53328528793625) (lf 125355600674856) (lf 53328528793625) (lf 53328528793625)) (lf 7121298999747529801888) (lf 8523604047) (lf 68726792364093)) (node (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 119311039013061) (lf 130307766132901) (lf 3326221))) (node (node (node (lf 1433759) (lf 1106053) (lf 1433759) (lf 1433759)) (lf 91882494649641645356941328) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 14631010459) (lf 17046757502) (lf 14631010459) (lf 14631010459)) (lf 12953559197) (lf 122610379350219) (lf 140203907735783)) (node (node (lf 123708011454617) (lf 17046683702) (lf 123708011454617) (lf 123708011454617)) (lf 3615931174303144902723) (lf 53332690051153) (lf 8523726942)) (node (lf 1400875) (lf 12175256455500821782594) (lf 495453140528185382) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2388762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13940568af503b207740db8277115a22d43238afb15e52aae2698a6483df2aac44e81ef15fa2b2444c4af1815a138c0714ac99592134c5738889002a004c0078af095fb2c1c555889d09a607bc5738889002a004c0078b0b11322b24578ca6507a622b42368afd09c6229456988b5052619243ab8b0d15e12bf656484d3002a003c1e784bf15ce222416c80b1015a038c257815b02fe142c57e4b0b95ce2224555889d03de224458584e3114a134c00a8013001e29944568ad3116a192458688a90c66176c1e9868108da2bec3a64b0d90f600340d385e90736002a585cae711120b640588883001a02b407184af0962056c091843900ca068c15682eb112a2c16187834695932b9c4448639159222d417f817915052bde2a08aec9593220c00686170c6618e44548ac911692ace091843d15652aae573888909ca2aaa578c6810bb622a2555cae711120b6401d8af086b70a340fe41ef83de2c1444881ef058622641578ae711120d6c272889d09c6229457b8ad3116a1e8c555435b86b607ba584c6cf0f010d6e15e8ae7111202c4441800d015a038c25884af024610e403281a3055a0d6c44c8b078586224257bc4cb03de2b9c44484d3113a2bdc01d8b05911a2c0e163889095ef0af4573888915e302c4545c0ad01c92a1634085e48b4f1b3c3bf41ef95ee185c5738889002a003c0f784cb09c61394452889d14ca0f3c56988ad074e22d439c8649111a2a1425bc1ad0c2907be57b8ae7111202c4441887b001a02b425b8a8b01ca038c25883e5113a010453281ef115a12bc15686490b4e1db41ad87b69517185c5738889002a003c16b82d9112222644468af115162a1445a88ad035a1ce4323889d079e0e9c30a44b795ce222405680b1099e134c25b88a5113a2c0c07280e307ca169c25a4b0395ce222416b82d9112222644468af115da22d43d088bc95ef2bdc2658ae71112138c27288a5113a2b4c45a8a65115a224444a8b01117a1e8c37f88990c1a0c3c0d682b296030c945544aff91621a2c4544a65802a003c3138a6495ef2bdc57388890162220c43d800d015a03940718aff008212c4257850b0872048c03281a3055a0bac183876511712bfe5738889015a21ec00684b1072a002a57ec58911492bde5738889002a003c16b82d9112222644468af1116a2bdc2658a8b115a2bec2728afc95ef2b9c44482d711320b64446889115e222d400a800f15ee2a2c45680ad15f62bcc57ec89d0c7e0f3c54283a70c2706b43094afb8d9e1bfc45e8af986361e02579caf3115218d454281ad0c192bde573888905ae226416c888d11222bc445a84cf096e22943d08aed11792bd631a88a915e70e842584af18026003c31d8ae88e5b1a043964aef8a9a2bb618d878295d7004c00781b70c560762574c27703b92b6e56d88ac95cf02ec448483180e20cbc3f3886d106120b643b882c95cb0c543c14ae38b8618845094ae1834e193c35185e6956b111c55a4adf85aa2a72541c2d515052b760b480d490bb21d442e4ad3802a003c31c8ad2951706dc5454adb94ee22a256cc2d505260d7a3f5c0710f9a1faa56bc47b0b192b5624c854309ed2b4e23d83d295a31adc0324acf8dda1dfa566c6a30ea12b2e34087629593069c5254ac787421792562c6b70ead2b0e35d8ab2958316ec2fb4abf8b7617f255ec7130f212aee3778780957309840424ab78aa2163455ac4490efd2ace35e80648c031b8c3004ab1873a12aa3fdc8750ff52abe2a08782955b1e0c22a87808ffb21dc3fe4aab917a2aa62a68782954f0c343c14aa586021dd2551c4c108a61dfa550c6df0efd2a7e2ab8782953b0a4c1b34a9b855617aa54cc1a70ca2179a54bc5c30bf12a56178876495270e642554a918d820192547c5410efd2a3637f8792951718a45424a898a761dc2543c5470f052a16009800f03b12a0e14983689503147c2814a7f8606019253ec2d5034e07d253dc6d90f0129de2dd8a7694f31a4c4544a77802a004c2eb4a758a1e1d92539c3af0bed29c6440800110f201c40e187e514df21cc40b4a6d87420fd2535c3b5098211542fb4a69874e1302422c8731089299e2e1875a94cb0ec41e74a638dc61e02530c7a70ee1297e24c8555076a130252ec6430c21296e37f875494ab00540078a5494b30c041b44a578f3e0c043b94a55879e11141e94a538b8a294624d875a949f16ec2ea4a3d885e28f2120c241040d29364248875106d292e2f485e708761ae40324a4188ce2902524c71508ce0212523c5bd0d0619b2522c6f70cfd290e2de868b0cd529061328084947f1b444e34a3d88621dc251dc7050f361e4251cc6830ba528de06080bf140d28d63688728946702ec15a4a31836e0aca517c52d00c928b633c867f047610c403247e38fc628ae0288a298f7e1f5a513c6d10bf128963dc80049447104433e4a21800a287e0288a1d8f72286e43a87d4943318b42ea4a15942a1f8250bc849142b21d44274a13876217da508c6b30d620192507c40f141b15bc2804a0b864a1e02504c40b070d281e0dd81bd140b001403887bd10ee1f8a501c7e300e128061c1867693ff1da425949fd854a002c1cd84b093f702b425849f992da0b344a949f7899612ac1d089f5899e134c4d449f393e6274431089d493e7186c31689dc93e3133c4e249ef8032046407e807300c9) (ReplayFast.packedGroup 6 0x2ec4854b43871e174a50fc38b07520f3a50ec5bd0d16174c40b838b143a287a59fc49b1449287e2de868b05f2174c3b0842700a1208e15e84cb01a2074415b890a8bf703b4483819709962cec48182d10bf60ab4052890b01760adc0e880d08bf703b4483892b05d617ec41189330d161d9a411cb3b12060b441808913121e242c3dec0bb0f9117ee17580ed120e2cec4818635125616f428588230602244c48782cd143e17ec3df85d3125e1a0453087bd123d2cee049809100e6231c05680c701bd17ee2858389084e12cc05280ad0bf6240a50fc49d0eb5208e411892a8bf70b440cc819b0996230c4418087060217ec489891f09c2245c019838b01aa00140b18a1e96630e242594b058d021de2411c933102f1a2c3b14813836e17f23e4c30f05691ef60b48b05121517ee175830112260b440b4834b03aa035215cc927167e24ba076c5fb124e065c4958095012203b43de81f7035a07f449585cd0f7a1efc4978b3f126e0af448582b90f92244c3e6c31b05651f2616d87c38176240a15cc2bd05720c6c59847bf8b7a1a0c31685d28f7b16f430b86490ba61a0c49740ed8bf624ac3e6892f01da242a2e7c3c901a1050e43b87bc81db1f2448f85cf0ba2249c0e681971186220c04a8091010e208c0d6818b03ee07cc325891709d20e3c1c5847b05b61cc43948913043a091c36a81c11026205440b87bb0f7e1f0c3ea87bd0fca0144002807102ce02fc076854f0632050a411c5d1104602ec48180b105b22cea5a0c1670fc71f8c0384b3b8126024450dc0ad01bd208e04a8093056e0aec15e82c3061a244c1af82eb06021d8c49947c98996173c2e88927039a208c3258917071e0e2c2718903059202ec15b80bb1186220c043818b0f9213141e383c90e621ca406880d3043a091c08581c100a2286c40947c99186220c24e82b5000a09343e381c10f922062411c197012a02440fb81fd035a2cea3e6c1970bf6249c04a80910c9207dc0fe81ad12161f3459d891e8f9b24ac2e68b3f126e17442de8097012a2d043e686cf0eaa1ea457789128f9b19b4335877f0f02282c10b818d0496081c1b7841d0aa2151c41183ff0f9a21325a0c92b0ba216f42e68883012e0254043805700aa24cc36587610ec614643a8842704461b3c028866d0f02282c3ee818d0496081c3e48820967f025c04a805700aa1bfc52d86cb0ea12cf6111821d06952cee15e84e316672cb448147ed8fda029a596c0bb056d17ee49585bd0bf624bc34186d10c32073444185d30bf217dc394872b03160db421083c7043a067440787c9107a0e422fdc1970c3617ec59647d78ce619b420f83fe8bf724ac59985bd0b9a025c04a809100ae015416a891312162ce449b879b12661b2c34587d70ba6245c1c4865307de07dc2fd875096731b8c57c47d792160b5448982bd0e3e07342de88c31106021c34587610ec6174c21382f905ee014450987d50fae1b8c37386e50f761efc49b87e1104e1e84038827b123e2cde0b0831906912cce2de8095012207cc0fe81ad0ca62cd448b4b2d9256025c04a861b165a1a043a987570d9e194c48b861b0b7a284a596c92b0b7a2cb42e94a59858629644894b2d925616f40cb8389165a245c04a8091166607cc0d68b34966724ac2de819707122cb448b838b14262ccc59ac3b10bf92cce265890b166a0b545994b358bea1b8c49b86e50d9e230c44180870f2e150451b84c6966701d4039833896630b544894b2f9186220c04380b3016e281a596c097012a0244329875503ee0fbc2fdc6cf035a0e9c2fd4b2b835a17e2594c54d0efd296e04b80950f36296a593c64b0c152c963ea805096470bac3b245a78b4e1d52512c7bb14492c8618682eb06c92c7e4938b1d8762130258dc68b0ec12c66316892e962f1d5c58ac6810ec12c4e3678a1296231a143b04b0f80e21bc43f4886110dd0ff6100820509ee13d407780f307fa0fe45104a1d943a0012424c87510912a263d48b0d14fe1aec5444b0d8eea1dcc29e8ac2958b12345624a7f860a29fa581c4370866179257acaf515f714dc35f877095eb2a443b887730a7229fa579ca3d08252b2621e80650a721b2a31bc6371592256431889aa959318f4317895e94e31c0c3aa4a5580aa015c04b86cb0ead18de31b89d4945f28bc35f86c114a9299651786bd0d7629561ee8065060a1dd2517c7710ee60c0c1ee48798066035231bc9b10c6e25921eec52f145d07be38284850ea900060f7888d160600020e1c4e70b6d0006573888915f607bc44683dd113a18fc058800d10f6220c0208ac911320b5c05680e509c6229402488810026003c000887903b207745328a5515a6090c13e88250f761f8440980710182070a1eecae711122b2444c8afb15ea139416b80b1015a038c0bf88a502e6056c07281ef111a2c344568013001e07640ee81ad04860f7445e8ab714e22aa21eec3dd0c2a2926441887b0e2a1c4c04243dd910621ec52483dd15e52bd60f78af511192bee564889915ce222416b80b1099e2294578c17f15e129c609e82b114e12b2644881ef1592223444e863f09a60b34009800f03ba09dc45a8015079e0e9c53288ad03b206b457d861495eb2b9c44484e5015a2bd2586cae7111218a453b88a916170e84583c4e513f52bf6323860c959307bc44682cd15ce2224009800f1122)) (q (ReplayFast.packedGroup 6 0x2ea624c8543099e130258fc5a71236164404b80930a162c7c5e5891f09b22f3258fc71f14d2246c2858b1f0a66247a58fc9370afa151c5d687b494d317642d3891b0b22025c049850b0b6e247c5d4892f163e29b4534891694db025c0488a6c9753025c04a8ba8963f2c7c4938643122e025c04985b7123e29a653489370a8e2de258fc097012616dc48f8a69126e1b645e24a69812e024c2db891f012212642a184cf163e245c1d08a6907d92e8e1d889fd88f60f322ecc5d9125e1b3c2d38591012e024c048807500ee27f434087690d5616dc38c8717123e2f3c5d189170c860fd25e7c3a1122e2e8e5d187ec979b024c04b8bcb123e12642a18b1e97971e742db49fd8bb2169c48d850b0a66247c4fe8917125e2f1e2a18b7893fb221c46383a113fa17aa2ecc6cf0b4e246c2c880970126176437c8937178e2f263d385b68bb31ad4367891b012e02542ec86410dfe1d5c49b87a7178f247c5e2c5470efd176635a8097012a01d403b871d0f361d5c30b864d0bb2245a5e0c1a70c8a17a25ddc3150f012e36495868301da16f42ea4b8b856217fa597c2b5146e0aca3f2c7e500e1169e48d8bbb0aae24dc2aa85a70932168c26585910a161384271853312062cbc49945d98d9e1bfc5c585d8965f245c04b8095165e2f045c64b2f965e1e425e1c3b109892cbe48b892f162224ac31c86cf0e12249c1d88a530bfe1314597890a97831b3c37f8b8b124e2efe3138a12977b19042f24bbb9236126426585a71767138c5db8902974b172c3ad45a78996246c2c8805300ae142c48f853f1776139448b84990a86169c49b8b1f96f224bc3cd8b1f0f21169e2a184e5122e03242858bb3174a142c26584990a862aa409e877f04a2230c04384f509ee1304225809f076201c449387e70b4e21b43d487f912262bb406145a78996025c04a85a70c2e190449185870efe13041e386cf0ea61a0435280ed0bb5169e04b80950b4d2c7e37f8b1e96cf025c04a861716cd2eee481891f09962ee624c8543176f2d7c4854bb58c9e241a5b2c097012a024c2858b790b121dfc3c1892f02d21b3c18689130f522d925d9c54709962ec624c84c2975f1b3c3a94bad8f522e925b2cb650ea52eae371877e97531ad43a94ba7864a1e0a5d2cb79125d2e8e30b86270c72249c52d892e97430254049830d061e0d9c4894b9f8932150c2614b9d88f6163a5cdc3ed122d2e5e285876097231d844994b898d26174a5c3c2eb0a161d9258bc1a712451f0e3e182b48b23242c58b892f171224cc5c88913173216444818b870a82142c04a809316be0b2405d84990eca1d8415a891b05d61a04342830d09fe2e5a5c0c09501260d7c3c683688b232e444898b17125e15042858093012202b416b80e90b2213945c04b998126024426584d7120602b416b80e8972f24ac1b287890ced2dfe5bf80e097232e24499850b17212c5e5c48933170e142c58b8b958f462e4e4898b91952a243a58bc50b170e2e244998097012a2c5c5c6cb150ea52c5e49986cf0dfe1be45c5892712562c5c30b85f70ec20ec45c64b17962e24ca5c7c92b0df21d4a5c6c68b122e19344914b8b8dfe1be449385c312552e2603b80730a5214cc2ba4b8780ee01cc2bc851f0af52e065c0891e962f025c04a8b16970b02b40744b838d261d825c0cb79122d2dfe25483ec96fb1b445bdc5c30bed2de623d84d90b0d2d5e1d38b5696ef0c3439586cf0f252dd626e8b6296e7069c0fe4b71812e02543aa87690ea12dbe34085d296db1b643bf4b6b836e17e25b4caa706c919a627a875b0efe0fdc33486cf0cee24aa52cc09501260af452c4b678eaa1d5c37f86b5124e186c4914b658ede0d925b1c1690b112d8613b81da96bf02ec2614b5d812e025437c86a50ea52d6e13b872a96b3159c2da4b578d9e17da5aac6d30efd2d362de86830ba90ae615c8a1d815a240a15cc0ed169a287415c484982be16322ecca13124d0ae6499805700aa1734365892b0b7a0ae449b85d50b7a220c04b8095010e185c316892f0ea21b3c521866d0efe176440b876106de107410c84ef089a045402883ff10921f525a5c2c912150ae649585bd0b9a175430b862d0c360ae250ecb4d01da24ac2de8b4b143a1e6c50c892e96972d2c50eca1d094a1dd25a8c5230ee92d3e0b48ad6969724dc50e85cd00ae01545a7891b16a2247c2a38b550d8e2d2a5aac7a916a7244c576890a96a3015c02a85a316a12d3e50e85cd00ae01545a7852316a31e9c3638778969f2d34076892b0b7a025c048807700e6015c2ea85d90c2e186c3198389124e245c1f785790772129420a8500969b287449586810d1624cc5a5c4a50ef12d2620a8508968f1e6c3b94a1d92560bac50e86810d161a0c499892f0602243c4898b47126e12945984b47859e025c04a83150f020d1c36781690ea61e9c48f4b318f361dc250ec0ed125616f415582a70baa025404886170c6a07f448348238dc617da3f6c47b0e511eee23d87308f730c9448745fb8dc617e2076c4cb01da241c31a85fb057a06640cd892b0b7a230c44180870f72240c05682d709ca242c48989170eb6243c24e8499061e287448d82b5056624cc25e81d10a522cc41e747b9899603b448385fb057a066449585bd1186220c3ad890b0936127405d82b7000a208c0e887b901a61eec08587ec968b) (q (ReplayFast.packedGroup 6 0x20d40284005906a0012408c83510211f4e41a87d280e3218403847c790c21f1a3edc86d0fb51f2e43687ca8f8b21b43e247c190e61f02406c87310191fde43987f68fdf21cc3f747d190e61f4240dc87710ad202e43b884a8fe721dc40e47e990ee202a3f3c87510351f7e43a87f280e31fa403847db8fce01c2028c7df00a11f663ec80508f971f6c02840058f9600123e3c7c700091f163e280048f831f040024c678c42185c3148965034e189c4d88c65874217a2631c2c914652ffe2698bfe946f008c51b4a07804a281a559c093156529963d48a6497d316ec5f44a55812a2952571c6d115c518062e18600981718646054b678f362d9a569c4d915a509f6046827c84f7023413d427f811a09fa0b5c08b02d505be045816e82db022c0b640a78022029a13cc08d04f1067e009819e833b004c0ce41a180260682061c0230185070601281c0837f00940df43b7804e0eda1c8c015072111f6047847c806f003c01b4035801e00d2240c08f090111fe047847e8073003c01c4be3812e2f8a566c64115992d763cd8b5c878700bc1e143bd805e0ef21dfc02f077d0f0601783c0808300a40204497812e125a248c0970921125604b84948927025c2494297812a0a5a14ac095052906060498180830f024c0c3403d805200f20c4c093031100fe014803e8483085412041838126060a520c02f1481031601580c4838f00b40e340c78056031a14cc095053106160498184839300b40e441cb805a072a1d2c01d074906ae00d81aa9837024c60d4bd9885a2f62630c4d716bd317e3698780987b0ec461e4c5d8d4a1dca62dc46908b61d5262cc74f08ba1d5a62bc40f0e1619da62ac40f08d5314e195878098a315345aa4c4f807603a2626c5570efd312e16a836095671dcc559877498931a9c3548064988f1a0439547e18fc201c260ac3b118292dee1d88b7a87270f441e9836d07253116128824f0565310e1968c418aa61e0a61fc54d0b191f7602888610fb930f62ab8c3b8932130261cc6810bd530de3428762986b1d3c21b875498670e241e641438286001241ec861107930c62878b10945309e40288a29104d20ee439883a985f091412182b2907321dc41c4c1f832e307a615c6cf0efa30aa616c54d0d9e30ae26383a70c1d30a62248730984f142c2c44c258e121e62611c6cf151d30860dd85c70bf1285650a8070983f06b40f94c1d8a1e2e0a60dc145022e060a60acc150bed30661758762982f143c3b04c158eb21312609c7ad091e1d52608c6810e612b4634086788d8b1ae456846c38d86018c3624c0f84f201c43f08824908321d44204c0d8baa176c2df8390981716ec36c85f8981318c45ad4c07864a0b92602ca0b0f02300e18a896c9803018402f86c6867b140411d811b147a019219dc33d00fe0cea5ffc3b1098d2ff605d84c697f714643b2810d0b112fe61968bf78ac21e0a5fac0bb09aa13125f9c53d0a76019229bc5370a7201925f8c54b0b1a2fbe22284c097db11ec368862317d71a143944be98c3617f25f3c98d05e2267a5f2c01d0bd12f8e21b849097c30c3c1594ab9805a2ae25efc2890e0e1d525eec019003a12c25edc5bb0b7a276a3f0c8750fc12f661c1841497af00640928ac297ab006400e84b297231bfc49747d597a624cc491850b0faa24bc3498b908fab249c3ea893717a624cc2c8850b0dfe2e543c847d5869a2ee45e989331246021c441850b099e15343b287610b0e16245948aa9021a089c349868b0d3a2ad412880510de21f54433c87510cd2f4e294834c8ff301c406187e710da1fe252cc79f14b2242a5e8c681179f09dc3984b9b812e02441d383b117352f3630c85d2959b025c04a86f715992f2638487909773147c48f4ba18b861b8c5b54b93834e17aa5bfcb210f012dc60d381f296cb0c945d0830f126e1e7c489405380e6014c07e48c7910e231c0054a5b85b60d7a334c30d0691169e368892a869b169c48d80970126024428586690a66247c1a6892f0932150c2678b791772245c48184c109860e9c0588b7e869b19a4299891f0b220d345b889371236169c04980910932150c2678a5b0c8e245c5b28b9296e31e6c37f879094b719a4299891f1236150c1a68b7114b61b3c3bf8936869b19a4299891f0b4e246c493834d0932150c26785d9163a245a2ecc0970122231c03b83f307ea0e541e1434d8bb20d325c9c903098602c43dcc0ad01c11766334891b0a161da43cd8bcc869b249c3348533123e246c2c8834d0f7224dc3c886cf0bb2248c2dd861b0cd214cc48f85a71236025c04980910bee0e9c26783b11772245c48183ed095203a23dcc5470efe025c04a86cf0dc61d4c352892a869b242c3348533123e246c2c8807500e61ee449b87950f221ccc3b9834d06711ee62a387b90f0519a62c880970b4e024c02980570a7e16dc48d89330bb2248c2858b83125e1e843348936963f00cc0ec4b1580660f3a534c03307120f3a2ecc591012e169c049805300ae176429f85b71266142c53489370f4a2e4a534c5d91266246c2858669962a19a22ecc5a71236164404b80930bb229a458f892f16e22f24320864d0f36247c4938917126e13642a38bcb89322c7258fca690ed2246c2858b1f122e2f2c5e6c9370cd3155c24c86689797169c48d8591012e024c0488bcb123e0e841f68bad874e) (ReplayFast.packedGroup 6 0x14a425741939b2e05b2008c193002136c621487289b5f09e43984dad893613026d5c2730d361caa6d4c08f19950de61bc83b69b37366c2804da7874219346d2c6a30bc9368e0a18d889b431f9c1044d9d8a22367266bc5890b0e04c40b5847919ad367e266847b16f2043c2c6468788ee1a1c3944d9d81de13da6cdc1510a0d36660b58d978fb6201a6cac58d08461622673c0270042339c46e4d938d561de26c8c3a707a1363e3e7803507a13636047808b0b1d362e179876304360b8a6c4c329064e280a6c3c46f075a0f42469c69f11a536163c1832706521d943b085871a9e0bcc21287e29b0710ac2484d8185e235fe0b483469afb048c07440058802213402888c1000904de09b809f01ed35ee01980d29af304f409980d29aef05042a58a029aeb16ec30f85d69ae7146c3e588589a0f145c6834d71898e130405080c29adf026424e84c28ccb28ac50185511a9e2ad428b8cd90b1900463328208801f00440078ae701a135b61d085ec9ad70e842554d69893a027c2614d67873612aa6b2c1330b112a8e2af8aa29ac7157c5674d4f8aa2353a697c5290eea34bc19e4d618eea1dcc36083dc9abf114c2604d5d8b8216fc0a14d5b8dc627226acc9cb0da627226abc9a5061e25fa6aac089011a07726a9c247049e075a1b9c3730eb535461c485ea9a9f2ad42c34d4d8db2267245bc8ab0d561ad445986d3116d352e4ea86d313a535264cf86d31341351e395872904da332a6a2c161068d350e0a583649a8300240164d3f8066076a69ec6a30cb534ee336841f0ce534e635785ea9a6f00cc1e94d358c82179a699c69508f21ca2698c92b16aa24ba697c30514fe28f4696cc9b0a0d0cf63ba8771067a140a695ca110ee534a62308bd89a4f171c5024d258dee182a691c9c70db2272a690c6d91415347e689875b1a3b12843e04d1b86521e0a68cc47b0da61ca268bc92511da1f8a68ac63f1355344e2e48d11893e1d6a687c1b503622812686c15f1a171f8441b4d098a1a341e23a858696072c0c2484d0584ee0d12681c841106d340613b88da95e71aac5798bf30ee133fe4f1847b135d2bce3608773046e08b42f586790cfa0e6c2318af299fb11b42c343fd87fa0b8a67dc49914cd33e623787e299ef0c945184cf5864a0ad2679c63b04ee1eea678c39b070d33be19483270fc533b624c875a8fe316f43ad47c58f8a1fc2675c315155133a60798a2099cf11ec1e84ce5813e13f2671c08f01161632670ccdb0a7a14ec5088a7f0ee5337e4e285431371246e48d8009109503d6098809f020a03d266ec5bb0b82211a66dc7710eea0c145084cd982d6335e3e58806908f009c22583b7000a211a66ac5bb0eb5334e401816a99a333442a68557136d33464e785431385333e105867a999b0c3c1788344999711e423987e2999326344cf830f05c9331e1ef83e30ea13316436881710f5330e661895305a224ea661c2c9058e24e2660c9790d1625d265fc2d10066077265ec9cf0a1e270a65dc9d90c6a25a265cc14b030532de3628065074617aa65acc490ced32ce0418461196319fc117820c995f191c3054cad88ca11841c34cab80ba016429f8bd4995301e403e857497db25344a48bed1281329e4c68ba712f1324623283c28bf7170c2fd4c0398063242652c315064a25b2601c783174e300a64ccc991947279c34589d899432e9c4bd8b5512f1327e4f389eb13c23276368866a9937054407e4c9993ce31fc4ec4c9780ee01cc2bc42b98572248a64acbdb19271a2c2e94c9193022bb44b54c8f90f621b463fc5bd0ba531f663f89e30d1627525f2c01b17c9204e00388eb18f915de4ec896913c225fc2dd88128ae715dc0408572991b01f403c857899171ce43a186769913322426c84df128932264d484dd1281321e1ce83ec990b0e541f64c8382aa031a51fca3f139132060d582ac808302440204c7f8d0a1a4c4e94c7d873610442598677045e141c35689ee98f7271428789b898f3250c05d897098ef133c26b894498eb31cc29f84aa98e712c409384aa91d7164429388ea98e308a433c4c6f815a038a636c4cf110d31ae1c1839911dd31a6306861507b619725c6c01b00320ab257ac02f005a185247fc5bb11f706dc3ad88f78bfa23ce25e82b691df19dc11786cc91d713fc295822f00c9239e18782bf0689238e1cd88df88220e1a117c677045e19fa46dc16905960d2a46bc30f057e28c2469c19b149d233e3d58af4919718b45c648c58c3629da005c8b7001522ee44d88d69147224c469489f9176233a443c8a7119521fe45f88c490f722cc43d4877913e21da43ac88b10e921ce457887290db22ac4364861911e218242bc89710ad212e451884a810b221c0424835910a20d2014c0170051007e43e801e903b003440e4041802e010201ec017007900fe00b803e806f022401b4035811200d201cc089007100de0108036806b008401a4039804200e2042c87f010900260048084801723dc00548d791b6002a469c8d30015233e47d800a9197239c00548c591fe002a43dc8f3001521de46f800a90eb232c005487391de002a436c8eb00152186467800a90af235c005484b91c6002a41ac8c5001501ee03d800a80f301e4005402f805e002a016c02d001500a6014800a803f007c005481d90f6002a03ec07d001500ae015800a80a3)))) (q (q (ReplayFast.packedGroup 6 0x214005888510fa003423984791b522c940608e449cdf09bc622872a8493001c124889e9cdb157c5504cc58176033a124c2491cfa1d82655c30b114d2f9645f8bdd864a215a185c007003a0064259850b0a660c2c44f4ad1800e021400586170c5a39ea45bc89b0b470c3c42b430b8ec2092600380850016007400d8e6c810b001c042830b113e1ea41248e83117d0c2e042801d00320c2c4538bdd0b4612ca459c00711270b0c451430b9d0239f412488bf110a21f400687650ec239fc175822711561a746a7830b0aa6225c6ef8a2b19de280c5c6878111260af4622434f865631143c0430b9a9e1dfc3c1888510fa00343be825117f63a242c442499cfa02143d1889b000e1e6c737889e810b2f944558249116e22fc3c9879102ae001c02e80850ace15ac4594085916e22fc003830b113e2f9412487930f22055c745889b195615bc042825d112e0bc43b18ad119890c2e1858249116e22fc3c98893057a0c3415981ad056a1e442a08007110a21f400680bf01820d3c6368e8f09820e9c30a8873037a06ec72a4e8f803a0064003849910963a3629484b2869f2f944558249116e22fc3c9879102ae001c02e834f0ace22ce042884b0826097424c867f0fe222ca5f2c30b049222dc45f879311260c3415e8007003a006c2f4864f0c822184518887294770b640038733817621d2124ce8b1136001c12488bf0d9e2eec42b42498d9e0c2c15e8007110a21f400e800d00361bfc38387050df221cc04288b30b8604b412485eb1156186c2fc85f70e661e541868893184206f415a80bf1ca91cce0038a3a84931c1c3828085025a1be445980070dfe21cc36786810e662f94455861b191e2f94455861b0b8617e4527818b0bee221443e800d0eb619b433583710492112c20e8d1f94061f944058d1f07fd3a2e1858007116e22fc5ea86ff0e0e1c1437c8873010a22cc2e1833714761e525eac0070f260c3444982d718c621d245bcbd5116e3a0600e8019099612c273fc01d000e006c2f586810d6a1d8444f4e7b97ca22aa45bc007061639ec44f85291d02212c3bf8e7f116e1a944598e878b7a33b273fc29b0ee539ee2858007003a006c3b087650d02089c2f588ab0d161a7443d8e7f1d0e39ec3bf4e878a16221443e800d0d9e1df4128867707ee3a1c45385891a9e2fec744c1330fc53a1e28580070a3e212c742c49909e939fe00387831cf739ec28f8557109539ee2a688a6947715c473d434f8ad628ea0a9c15301bd0c2e02d8059171a0d3c45f8e7f06163a0e6018e81803a006400384b30a5214cc4258547114d39fe0038b8d05d60c0444f87651cfb142c5ea434f9cfa001c4498019002e0d3c3ca87910e0e1c1404283370292054c44d80df058628cc43a434f9cfa224c5c680590032005c6418e7f18c6222c07280df0b3a39941a787930e0e1c140424e7f8a82001c00c80170ada15c40a58c6d1096037c24c8b5f10e939f64498897000e0c3419288bf0f261e5437f87070e0a1be44398085116615c42e18e7b99da212a73cc809033939de2df85c11449239e13b88e69ceb0ec45be4e7381d203940a381849ce31a4c0054e6f952a215a736c6810d2617ac4554e6b82b61622734c4610a0d399e0c481810b3a05243ca4e6582960612731c54d1805398635786ad00c9397e0db85c5056e02fc3e04e5d80c2017c3654e5b8762396631585fc9caf0ec45fa4e5587660ed45024e53860e0c240324e51891e0fca727c38107853936268854b17f9392e0a285b0840f09240c882069c93069c2f34e4784ee18ec3974dc788fa371c4284e45856a38e418c87e09beb1d8c3b082f905ee108c6fa4e4382960602720c41d072138fe34f8762878f16ec30c86d9078e17da605c0271c7d0f1e36c877f08a20f1c01387811816050430c85bb0d26380c39487e1109e174c22884210a9a11f271fca2b1c790f1e36c86190b761a4c39483c70ba5302e1268c0a9c7b114471dc141140538e615a824d056d38de24d83a90989289e2e18a269c6b177c2f0843e9c6700240154da387520eb46d14e318ab62b3a717c6f70c1938b61c484aa977b0e8c5de4e2b811e02241e989149c53156c3bf4e27891a16e2712c29106c9388e26f8d369c430a443a94e1f8f4e1dd270ec5330a3e270270dc62d12bd386634987309c2f1a4c3944e1585c619843c04e138a2614546774e11974e25ea707c26f068938360bf85b29c170f5c1c083a49c13147c2574e07870a117c1de4e058a721dd266dc77f16aa1b644ed430399b614e41814e03811e02343974e01864e37fe370878095231afc5484dfd826205ba6fdcd5d0eb537e66fc8093012e16442dc48238b86208a181ccdb1a560c0c29b4df98126025c2db4df7804e008c26240378f9e00da6fac47d1be701444294df189a635c26f7c26906bd37b62708deb8a3e35aa6f4c4cd1bcf0ec46f2c5f70eb213026f1cdd71bbe2c946f0c5170d321d826efc5191bbb0bd43b24ddb84e61cc26eccbfb1a0e2c926ebc2f31bab1a6c3b14dd3848e093c0ed4dd185e61d8a6e7c2cb02d20d220d8c5c7036217e26e6c4ab1b970e0c6e4c42d0749371e41c8a2b033630326e2c54d16f1370e3218ac69b830ec41e64dbf8b0e04d42c74dbd862235da6a8c1971aa136ee2e4875a9b730ea46d64db78b7627826dac24503b536ce24c84f69b2f) (q (ReplayFast.packedGroup 6 0x16c5a3c23b0d8e0e743b7c2a3096504e6003802b118e1da43b78bf30a5214f469586c1109621ec743886c8057001c09c800b168e14cc4438c6d00fa14ec24a85291096142c015802f005212642a18b790b1221dc0ad8eb71d7a21d45af88a29d7b13940704b47800e04e40058779118e0a8c259838900f6359403e8b471d7619f443d87bf1d7a21b275dc42d08253596116820c846708cc14c4d1f800e00b401786170c42347a5a3c00700f21de46b288c7054612cc7298309085a34b209cc00700f201f475d81390ef22cc45a385791ac935fe1678d7e9acb140c675c11b01f92d1e00388c7151222ec43f83fd110e2a1c42543fd8636228a09cc0071d76221c4638a891176007c41a881d0a162fcc294821310960ff45a3887f0a8e31b424c84f709ea1e0c6a785870b1204e420d831d020a1f8a1fec007118e3aec4438a891176215c1fe8ceb10fd0ff6003807d0a7614a420988c717e608b433e887b10ae0bac2858ebb000e212c443801f106a207465484990a86359418683fc9d7b001c3bc8e5305460e8c2594ebb8a66298275cc693149d3ade25484a507d93ac63678a0a9d5f08ac1064eab800e3aba68fc61110e5165e2cb87ab110e1e7c43f8eab1145165e0038eb1060201ec2cb8d1f05aa0a5c11a87729a3f001c2cb8eb1060201ec4638aa50ee6016c11a843d052e01943638127034e0ab22cbc3010eea001c180859706d2231c68f8d2b1d6201e43b98a91087a1b1c11c82ad015a14cc0c14597800e0c044638d1f1a5621ec2cb830d1d62002c00f8835103a0af416a82d710c221d445187730d022a4443685bd0c761d6c2ea85d306e20acc15a81cf033206cc05b80a10e561f0436a87e49a3f001c463805f17e62a922cbc30106c20d9416b859702461dd22cbc0071d620c0403c88c71a56060c3b98a9110da347c43f8aa50b2e1e52758c3010f523ac475ac6bd0ee53ac63d483011d621dd2759c11f06c93ac600388c717e53ab6091818296e30b545b84e3b888e38ea68fc00b10f61b4c340801f106a20742de862d16aa1e040a08729156a17542e9866b148e0634210836f0496347a02dc007118e284418486a500161aac436868110ae228c756877500b621fc19287811d5f1b3c36c8af510e5016e00388a310ae18b403c807b003e20d440e879d0f3e221c45d8339061e0b0c73782b3056a016c3678af50f3221cc2a085bb0db617d463685d309820dc4597405b8c5a040c00f881d0e521cac13a805a9d5b001c463853d14213aae58088568607001c1814ea98f3a1dc2753c007005a00bc30b861b10e63a9637b860e9d47131422884c29d4302e42618e9f826a033a181c7ab060528860cd819914413a7638487929d371a7c17b87629d33155c5aa4e978f521dca74ac3b11d2712642a184c09d230be4747c5150ec93a2e2ae87829d130f1c0054e7d893239f2741c2690ea13a061e587309cff09a41a24e7d8aae130a73dc4870e9939163e780349acb1e6c3ca4cab8df619da647c50118c711a433b4c41826604d43c14c278f321ce43ca4be5849a090c1a24bdd84ee11ec3974bd5843a0d125c6c6490c192d4618d8b0895a3157c1d684c0828f051c0634a3b8b7621ca45fc31b146522de18d8a7a9167150c63048af838e1852455c68b191d229e25f85fe91371ba43f04897865a0ad409f8782911f109c3b0488b884636ba442c0b7056921f61928c628e670dbc1ff45a38932318223cc54f1ac90c2e06084c2849306dc59641f78f9620bc17d40858ae2140202cca6710e5007612c8296801b0ca46204007800e0034451401b985e1cba00cc7ab16a100361248007001a22ec180847900b20ad45c682d70e6500360068caa802f0d240868344801b00741a1800708f2016415a82b3010a002c43e800d003211ec43b80170036016e0608da880370164003847902ce0d1c1778856802f06b402d8017003608fc0d981bd0532223c457864b03ed007602c800708f2021400582751cf60d1200cce810492007400c8007096614a4285884b0a86161a02cc007061622fc1248059061a1e543cf88b68617001c5ee405d8dbe15443bf40598a82016445f8783000e2f9402cc4790492001c042800b00b6007400d830b0d0217ac455868310f601643b8805d0cee19f4388820c80bb001c02e888480b322cc17585a3113611e4003824900b2006400b805d0f3a1e244538e650cee118420988970ae20c3c14d80c71afe037c44548b38492001c02e87730ef21e2433b888588c213fc20945a394ae092223cc249000e0af445988bb06022e32185c00715a20214005888510fa00342d1830b061a1e3c15a8479113628ec737872b0e620d241a284490262043473d87e11b52200405d816c94771e3c23c889b002e006c003830d056606b41348085001609dc44781f314760ad223cc24906022f545c6430b8b46001c2a0824915a2021400587930d9e1cac39482690616229c7408e4508f222ec1808e7d0eea056c6134479800e30bc042800b04ea11e273ece7d0491391612480071c8a056c0b388bb1cfb0c041b24e459d0239122d1c54104921e7c3ce889b114e3a042d181671c8b39f42c445a3800e021400582490f3e226c72282751cf6168c1a24e7b800e0bb442b4e45800e02140058ad104921e7c44d8e6f0f3a229c740854108f239f42c34479800e) (ReplayFast.packedGroup 6 0x3ba461581ad11e6242a5a2cdeb168a2e6c4938641125e210c48b8efb1de2130a77dc50b069a147c6e2891e9bd701d403980770932246c6f5854d17723bc26f5cb9b124e2d14039807500ee126448d8641125e191442189171bd63824257891f1df3142c5bc4deb920e029405689031b470b4401980d0968b185c4218b9b124e015c49187d51de21dfc36784c709861d6424e8b45120e192449786d3125612ac1c483a516de28025a2cb9b0faa3bc43c184ab122e248c461808711060e242eb81991b46243a421cb9b124e230c04b809111060f146f589230faa3bc477c86170c96191c483892f168a131c261877f074e1d6424e849b0dbe0fb41db83891086175c0cc8142968b02c40498091168a1ee63dc89029df32e6c6f587d51de2025c04883f3074e131c0588ef912062ff44854ef9812602443dc4ef1812e024c2a0854d0b62247a774c09301220af45a58b85120537ae5cd892714db190c5364b9b9dfa3bec6f58ee9176a2e6c48b4bb59186025c04a808711060ec458e84c71bca1d6424e849b0d9e1b6437186ed0f0617f4497892b027a1a8c6878bb50ea13ba66f589231df23ba42858bd3123e3bc44994b9b8bde176432683a1125e2e6c36c8de49bd71dec04b809300e601dc26784d3123e245c77489231bd615ec1a685b09dfb17bc04b809100ee185c3138e4f122d3bee2a6891f00e601d403b85571236024c2a080970a3e16c277cc9231df23ba67748df89df3248c3bd807300ee15e4257807500e601dc779891b1def015402b8ef593de140a779c5bb19d93bc62a688c3010e220c5fd87611652358c554869f0d3a1bbc23c87e29ddf135c4818eed815a12ba774cee91226025c0498eeb0b622bde57b890a9dd7147c1a64e4f87e6393c1fa4ee98f561eb449983c7125d3b9e4b68ee585e225aa771c2930e9d39863228e609dc30c1409c4edf8d0619aa6e4ca011b913b764b589931742263268fc6170bce17a435189dd0c72347c1cb89ac9db71fac4384dff848a37fa76cc7610eca1a6417a8b249daf10f409480649a3b127c68e4ed582720c243ba4ed3891e13842d74ed18c923b3e0e2860c96871a745a14ecd9a0e161c2c4846f021a1f8a765c3370f293b263cf8ec58e2a0cd43c94ec1921600244514ebf8eca3af62c083469d6f268c4c88be112f939a65618cb108620e0c1c2860b0c2a071c5e08e618c921b32729c48f0f5a16e200ac0150026176a719c05110ca1a8225bc32514160acc36784b69b5b39a42814d619206002443a4b6785660ad40db80bb129101663ce805896332d9c58c4d4184ea1f8a697c411118d34ae1c484b309ba05a40528b63968a033a25fc36d1b590f261c483c9014a12ca1e4c36d09ba05a44618883019e035425f80b507922d8c2138391106e20fc51287d3033200e2670c6810e461de4175834a800f001c7294cb7800e38ca548c007152132d60038e609953001c6954c8d800e338219ec007067931260038d6097e7001c6a04b59800e34ba586c007196d2bce0038af280f7001c03d4af5800e3232564c007196923ae00388ea80f3001c03c407d800e01f2016c007005900be003802e9587001c57a4ab3800e2aca544c00717e51b1600386c48a6f001c29b4a7f800e3122532c0071619292e0038ac89477001c5614a2f800e2a22516c007145d233e00388ce9423001c53f476f800e29921eec00707b91d160038a4a80cb001c032459f800e28b209cc0071421016604b809316b100ae003802d005e00a4463802b0d0204e402c886d19521dbc30888731d7a186c2cf800b147612cc1f78bd70e8a1dd22cfc00700b221b4016802f0ede18444398ca91d7a186c015868100523adc51d83ef086e167a75ec1390056016476384b3015e001c016802f0ede18444398ca902723afc3ba805910da21dc30e802b0d02231c5618a11001621ec75e86d10b363b043944ebf800e04e401580591d8e12cc43b802d005e1dbc3088873118e3b14092800b14222d1e571887a8edf001c6548059027200ac4638ebf0eea1dbc1f184b317ae04945088b468edf04e475f877500b200ac3b78ec788760e92762c6bb17ae3b0e1d284b29d7f001c654805910da00ac3a1800b1d7a166c44384cb027232343c4879f15ea22ec32a84e507c621d42598169059e029406780bb114532a6003805910da04e401588c709560e246548ac31422002c3df887a995304e405784ae8b3f001c02c886d005601f43a2800b092a167c75e4059800e01f401586ab0d7e10544638a91027201647618ebf074213842598ca90232141a761c00700fa00ac35586bf082a231c548813900f212bc08c81250a0e1dd4654879d0af53afe0038877027200ac35a800b0d5621ec016802f1d7e12cc2ee861115c621ca760c47b110d3afe0038139005601644638a91015604943ba859b09d10166003813900561afc35a800b00fa1aac20a887b118e2a44016802f0a02212c24c805910ee2b8c43986110bba3afa02cc007005e00a403e8d6b0742138424a83ef0c86016275ec0071a3e04e4015868100fa231c2e68ebd0932212c2818501086210545088119096612bc51d83a49d7f12cc2558139024a02ac08c877509d2140c3ce884b10fe3aac6264ebd9d7a1fc443d4ebd80b600aa51dc007005a00bc1c483e30ba6184451d4eb78b9a1c7c09c802b0eea))) (q (ReplayFast.packedGroup 6 0x242c497847b035a24dc64b8615074e0b241e8865f0e52093c77583cd071e38fc4898087110616342c780cf0a820d3408987910dea1e7c4348933121e37445154eeb80b2247c4618087016e032c2c6834d1db73b6c37a4e3f8e6224dc32f85ef00b2247c043888302d209d42c6858f0a820d343cc86f5061a21a47758346992f0cbc49b87d5122e016448f86cf0dfe1c24497892b08f6232e34187288fab242c05d82c9035a0cbc49b8afd125e016448f82b5061a137464b85cd0bde1f5449588cb1c5a1efa64bc7090f3218542a083a717f92d363168b4c95fb1bfc57e4b998dde1e041268df8960b11cc36f8728894f0bcc71f432f894e24cc19789130ef6024c64b892b102e0bac5cc86350c5a241c4978b0515b12e66253893312561a2c2de8b990a1617542e980ed1c59325e02c891f00e601d403b84a712662e64287891b0a161dec7848c970a013c2602c891f094e24cc039807500ee2e642878f3497330cbc4898b99094e24cc02c891f0ec21d9434e869f05d6353c78482bd1216243c02c891f1886230c04388831bbe282c5928c450fc13c261978913012a024c1af830d00b22aa448f4b0580ea01cc1a044a7865e244c1808bd30ef6129c1c48f36907b20f441444a7865e244c5e9877b1e1224bc31680e706022c142e985db0b76065c49384a71e6f0254049807500e612cc14f834106bd129e18084a7055a0af4463890b121e0e0425b4b0597a62c1279acd2f12353cce110822706953cc621484250b1d3cbe10f827a9e5b154c78bc31f0f053bae08a8a2a9bf316ec2fc4c6b80b22ca448f4bb98a1e2c6a57bc69716492bbe3528770865f0cbc48547b983161752197c05915de247a02cc32f122e13845dc80931dd6025c197891709c216c42a0809100ea01cc03b85671236126402c83a70982132426b80b10f71016657b87a1125e024c7758097065e245c27085b10ace1e2402c809100ee015c1f68c8507120e84209892311de1efc4954bb7821e0d1a197c90b065e2edc02c8933121e3334487832f061e2edc02c893305e215f404388830ec6088454a82e5146610a408487cb100e0d1c097816c976f024c04882bd059e240c5b1c4e317090cbe269832e964314542898a2a95430e6c635432f95ee244c3d289371dd601d4039807701ce166c19785571e26246a197caf712261e9449b80e709c6240c2cd87ad125e016449988c3010e01d4039888300ee1dfc3c18aa10dc22c8448d84991e2e2d7c3f0807110660cbc6eb8e131db12c867758f1295ef3bac02c8933012e025404985b50a822edc2b38937164224bc57b89130efe1e0c367830d0ea60d945a9c68118312bde04b80931dd616d45db856715ee24da590c09701263bac2da8bb70ace24dc2a08b5300b224cc04b80931dd616d45db8567126e37e42a084e31206132c3c1830d09d615f404a808711062c841b38365057a0bac3b186990d3635cc089810f16c52ede6fc807300ea01dc48d8499012e024c77585b509c6240c2a084cb176d3cae3c18f29827a130a793c56114052c8604a80930eca2c843c14f2585ee1d8c110834a9a8309bc6a04f238d3609d43954f218d022e4a78fc4f50ec20fdc78ec6810ced3c6e1868b0898a71b846294f198fd6218c2b14dd585ee375278bc0b90ac2130a78ac69b0ec6087c3954d5f88aa357a55dc31d15752ba631e803305962ba2542c38915093c4e02985029e1f243c785c2f10ec53b0e17b8344869b111c22a872880b3024c1a6809700b21e743d38f0b0a8216c449b892f00ea01cc03b855712363c3c49188cb0a0210447614f1193de12ca77bc197149d2ece208850080b3025c049834d0b6a01643ba89370a820c045a9405980e601d403b834d00b2246c24c8097012616d42a08df909962eca5bbcb7706893b0e049834d012e16c402b84e11dee3b0a787c7ab122624dc4978f0f1256242c3698af89e1f0d3448989370d56364c175890b05860c6c1a28277120e2be436c89271e1b19147244f0b8f56244c49b8f0b0636242a1a6c52306993c2e3c189369e131ea45524f0784420d12782c79d0ee93c0e34087230ef20bac1a24efd812e024477e4f0188f6245a77fc79f15493bf61d083ee9de305741a34eef8d3a1d82774c5130ec137ce34585d49773039c49b4b9b815a13a25c7cdf308fd2d162698b1c94db025c04a86810d162e3a421c6f912551f36049809100e602b406380e081cf2e6c49380e709a6245c53687d51ddd039e4858b9b124e2ee47748641125e19144838b450162210c48b88c30126024404388830176030405f890301ce1f347788db915423bf45024ef197722e6c4938ee90c8224bc42189171df63bc23e6c2c70f993bf619586e10f091f360d787cd05ae244a774cb4501622e6c04980910faa3bc448580bb15da240c48982d701cd37ee05f8dfa9773210c5cd892700ee2ee43ea8ef10efe1b3c30583bd070212aa5dcc8431736249c5dc8ef10efe1b3c6b38077077a182a5dccee91266210c48b8097012a142c3b0868117721dfc36787511df624ba5dcc34d0a9a2ee2774c07500e601dc77486ab0d6a24ac4978b550aae1534778891b0a46247a774c5e51bd70e6c4634b45968a210c48b8097012a37ac285834d0a3e14a477d891f126624bc2a6877f0d9e1d8434087509bd72d145cd89271de2130c263877f0f06) (q (ReplayFast.packedGroup 6 0x24ac2f585e38136248c34086ab0bc5220e43583c50cb6026c58b486b924e0ec402c891f099a185c04d89230e3e193c3e6890712160b1c46385eb032e06dc46188830bfa17fc3ac85c30b8e357c6a986f31cbe21aa463c059123e133404d89230a9a2ed2421c54d098d1f3604d89230d021ad42f1c0531265160631e8d18879328ac71d432f89d212ba15cc551159d014e02988c6810f05a466240538136248c1cd805300b22e5c25584b3034e02b42f4865109d101de24c854309e9014e04d892300b2247c03a807300ee015c48380870c2e18a4493863f0c76245c4978efd159a0ee420a87610a16143c48d80530a0d021e4838059123e230c04388830572249c48581b7058e0f242fe87630ec2171c19785170a32397c3ec43c992160b1c0db8096865f088c10f81d6812f0e9c04d8923012e02441d8891707420fb42728b3285731d843ae82b9126e0cbc04d892300b2247c02a80570d9e1c2437f86c9125e370c7808728865f01d404d892300b2247c0e3890712160b1c30686150c82190c1d3892f122e0cbc26c847b0f760f440e982b7027a0aca197c059123e241c48582c70a32230c0438883065e351c6228059123e241c04385191186220c6a38517145601cc03a80770a1e246c2858a030daa24ac0298d2f0a0d0cbe6eb890e8573241c4858059123e1d7446180950126021c441877b0ec2310c3b185170a320bac15c892f0f5e2c146298a03145609cc17b8731122615fc5b442b980b2247c17585190a2e241c48582c71886026c49188c3010e220c3208acd125631ac37586e90572280c4818a2b09ba088c10f81d7017606b461642b98ef601643ae809b1246025c04a86cf0eaa1d443d980ad0f9a0b5c2f182ac81db133c5cf409b9216243c197893701da0f243cf891305860ae404d8903012602445b282b50162286a15cc2b9065e24dc07683c90f3e244c3cd892f17a6026c48182bd121e242c18782b30b020b64483458192160af44898059123e230c043888311ce09dc0d982eb05da0bbc59b877919962f421e4c0ed00b20f2438f87b712661a4c04d8903065e24dc48f807500e601dc16b8b830ec6142c28782eb12362e0478943c9925e24cc076809b12060f24345892b0b02322c39c87430b9a210c50e850b0f9a372427284ae943b03b41978b95126d210e04d8a1c8f9b142c2ecc0ad096516061e4832f126e025c04a86810d16210c3a843c9865e24dc07687a31e1e244a15cc09b120618cc48b84e50f9903b6197893701da185c3168b19079103b604d8903012a024c15c893301da160416b8c1906d1160648980ed1e1d0ae62c08917057224bc197893717a6026c48180931dfe1dc43ba89130d020bac2ec890714b30b6427280ad189d17661978937059a09dc5bb458180b2247c15c892f065e24dc5e9847b0ee21a042c089071dfe2f3c48945818136240c16c8b3a85730cbc49b8b5d125616f42e68bd30ee21a0415c43c98b0224ba076c32f126e1a4c536892e8137026c49385bb065e24dc03a8055079224bc2ec893301da186c2ea86810d1624ac37c85f481db2d2c2ec8933065e24dc0768913079224bc3d1809b124e29b404a80930ec60bac1b28a83061a241c518890a94ab1f841da8e4c81db17644998f0f079224bc197893701da1be403a80550d0217d610686788b0b0d1c1a5824504f503b62ec8933125603b42c2868b172d16162ec893312561a2c1e4892f0136249c2dd85cd012e024403b85f5122e2cb452a85810c2e16142e94a558bb224cc34583c9125e026c49385bb065e24dc3d189130c36174c52c87608beb1764499892b0d16173404d89270b7617d22ecc3c9125e026c49385bb065e24dc2e68bd316ba1e6c3b886810bb2245c2fac61d0573174c1c482b88bb30cbc49b879b17a61dc43408b5d124e1764076861b149d17662ec85cd17a60cbc49b8b5d165a1e6c3b88681124e16ec04b809100ee185c52785d301da16161c483c307d9160619789370b9a025c04a87550df229521e4c09b124e16ec1e489330d2618642e9838916962e0c28584b3014a016448f84dd121602ec06785810b0a318426387290bea23ca52cc2cf00b2247c2858d2a87930cbc49b83c9059e296448943c980b2247c04d8927065e24dc5e986190b763bfc4898169172217dc1e486810ef20bac1a3890f061e242a1e4c09b124e16ec52783c90ba52e4602c891f0136249c5e986190b7605a46708d2b0ba50f2602c83c9123d2cb61ca82b890d3185432581c68137026c48587d585922cb215cc4ab057212ca198c5410f21026e1978937035a1f5448b809b0c2e18bc5c8860c8137242c1648059123e1f5448b84db035a325c30a860d074e21a43248907035e06cc01983d1079e11bc23a838b0662026c06943319186021c44180b70166281204dc059123e136c019832f1186021c441816902be059450180711456050c419819b016632fc06882b5043e085404d82e7066121a60d68c970c1a016448f87d5122e17bc2e6892f08f619740e6886912561a0c5a687290e621ee410e824f038220543f4c7e9033921a63ea81ad192e185403b88690d0219dc71fc385077921a6197865f0faa245c02c891f125e11ec0d68c970c2a0e9c48585ef0e52093c434815f1c9a38fa3dcc5c10f7138fe46180871db521a619785ef00b2247c3ea891709b6) (ReplayFast.packedGroup 6 0x14a462487710d562a4408d81251ec736b42838bd909653d863a9874d04a608a432782948387123c0e14a858e522a141e6483383460ab2199c83306653d7e3498f0a9ebb19143064ce981de33a2682c2cd1a093d6e13081c69e0f1e6c7834f598c8630b27abc95d0c76272a7aac8290b0916562cd859509552e3637f8b8c9ea7249c3084f5184ae1d4a70fc7711c26387a7a7c00910fd3d361c487be9e9720343ec4f498dfe1e8c3cb4f47882232ca090c12103013d16342872a9e870bbc6d44f418fc21f3c01c4f3f80ca0e8c2554b1f85a22c7a118c231052d3cf62718ccb095d3cee17882e49e7327844b48bc113b12f462b48bd091371bac44d4f37866e1e4a79ac2ff05fa0192789c22f01213c162998f049e1f3c2449f82c312753c2616782c912d9390e2dc8e430b5d3c1e5328e131e031dcc3b8853b000d3bf631d87289df714d453f4eeb84ee373a770c7750ee2384e35d8006964338045908e131dbf1b7c7144e138652375c70987e11db12c867008dd70f062ab42ae87e114062c8476c4ed78a2a1f8a59bc30f166d3b561788c369da314cc7544eb98e2a1e4a73ac7470b650fe61fc87e2968b155c5a24b0f8f022ab45874e6392c2252452c89ac9cb3089c7834bd584462f5272ace5512be18a44e84e558c3618d44b0405380a63b82720c0531dad38f60298ed48607014c181400780a6001a548c053152132d60298cb49953014c6544c8d80a6323219ec053067931260298c4896b3014c5ac4b0d80a62c32579c05315e52b260298ac88013014c0044a8980a62a22362c0530d8914de029853694ff014c53f4bd780a62f5a532c05314c9292e0298a4a9477014c51d4a2f80a628ba516c0531459233e02988ce9423014c508476f80a61dba1eec05307b91d160298744807b014c01e403f80a600fa520c0531481019602980648b3f014c2cf413980a604e271dc22703ed37ce4e08a9f13d937ae02988ff001200bc3074dc78b76186c2e94da18d4a19ea6ccc0530a56149c0324bc389a62f0a6c3c5bd1be5360e21d843d0965354e4f5831b1341351e4b981b7138d2cde1618b369a6308ec11c82ac9a5f02a416b8c809a570c3c59b4d1980a604e433c4d1780a601941ee8d0f880a1402670c053001221821d7c3af08de0f4266ec6110c16098c0e34cd7895e12cc27083a49997014c298853500c932fe2668b1c996f149c283478586361e12659c67d0cee097c1064c9780a6002442b4c95861e0b0c5974c9384ba0832635c0530a5a14bc0038ca8989f014c76a8770985b014c1d08d6b0bca17a4639843d047201925f9c1b71cb12f4e22f838508252f46029840900ca149407d8502979b1c543cc4bbd829a03f25dac11f03012da60ab8b68972b190430648598b7a205c3458b1b0dd617545a1811504461f2c51588591406154c2ae851a97230c34557492b8ca624aa5c0c29318252da60a7850296cb1eb47714b5d836e06ec0ce4b4b88ee0e3c1e64b41964a39bc3f04b3b82fe16da59bc2f1152a3c2c6eb82b305ca0b8c21481090d0a2c945f281911b412cce3298756965b115c6c14b19864a0aea58bc22905292c162de8c928c3b0ec430e8ac0959b10bc20a4ab98a12140408e80fc94db263c349898894430b041878d80943b014c65b4a1b8b762f3249bc45708561252499c7110f2524be0298009113d24ae01d81fa924f098c47fc05317e5187e30f88fe92470d0c73148bf858222fa48fc65f1929245e30c8eb89227023c6e3490f99c6335a485c0131441241e3148b6a9207009c72a48d3804a343a463c08b1b31230e4568d16910716f476f46b78d6e2ef2423c4cd1b0d1f361ba884686fb0df466e45f588d232ca2f1c63f197d177e30f88d28b4f1c0c768421b811e38ea04dc0271c79025e3848614812b0dbc720401184360042048c25b041901d6029800910e501ce02980091175016602980091585015e0298ab880ab17141d985f680a7014c02a8907058e242a02ac053057a01cc48b809b1246025404881a70ca207f2029c0530136248c03989170c9a24bc321892700ea015402b86cf0da224ac2f185f480af014c30b809b124601cc48b8643124e1944483890b036e025c2ff405380e6245c04d892300a624dc1d08059123e153404d89230bca1f342f18d3080a7014c489809b1246015402b85df0bca1f342f186c917a63bfa073c3250565014e04d892300e6245c02989330b4e0e8407345a79216026c4918073122e185c328864d0c86241c497892704ee06dc0eb85a71185014e485809b124601cc48b80530d02220c30b86510c9a190c483892f124e09dc0db81d71187065c1d085ea9107014c3408073122e026c56389228b4f1a042f185a70e5521ae3da87708f8705845a0407380e6177e04d8deb1245164628785868b0300cc16581dc80e701cc02a80570136248c2f287cd0bc61b24073cbd30bd2024e15284b280e7016430b83c50136248c43586450c8224bc2c885df00e624ac049893701ce13a477d85d8812701d402a87090be901ce4838093012201cc2c086851266242c16382a5053a243c06380df16ca1f0a2c0c0530b0224ca2c8c61710d6026c4918645120e1904497805500ae17ac34085e312561b242c0c059123e11ec3948bcf0b021b3c48989371dfe1e7c2c8879090d7185c04d8923124e21ac49788831cea))))) (q (q (q (ReplayFast.packedGroup 6 0x409e7fb876516362f9a812d0250db21b4c4ed502593ba1b8c4f1446b8aca11aa811c25d04ae08f2810c99f0d0a268280fc9d913d62e244f6501d8c9e194c1d250078a9a272262ac56f0e1e31527f9cbdb13f917d637c867886a725e4342897a867f0cfc7f98fb906a6373c2fa815700110d4e1a990071fe5400e4c38aa913250d4e7f9833f06a621a627f878f0ced0d4e19f851f067e3fcc6e78d99095221a41d08fb9087240741a9865b2026400a1a9c8691fe63ee42f086f90cee19e4207822d1f9a0ab41a99002a03b1914384802f115d406e1638a309b9f10446e750178a4a01927f9c8690736405c19f851f1fe6055c51c8578a02f0cfc6cc84a910d20e8428f8ff302ae10e43c7856f1fb6015c7e686150f1e1e340ab90170cb6404c80cc07b0671405e0ab8e211ea20ce251cc08114713fce19f83511fe5405605d893ca0273cd47025011935237044e3500f913e40360059005962221ea7f9cfd10a1121a619f8869200a055c27f8ff3201a28042348008a01b21a419f90050a3e2bd43c788eaa00b21a419f8ffb072a4014803500990da402444f500780f23ee41a05005867e21a47fd83950a520f8421c8e0b0a1640148038337066a4034387900aa01b3154805c92f10da40265c1800aa00f14a428f87b70f2209948015005867e21a47fd83e10df228046cc90050f463882802cfb9200701e419c4fff92fa277c51889669fef262454a899a9f6b3efc7cfc7611ef521a630b8389061a21a419f85291f3e3ed27a8c2651ea13ed67da88691fee0d027fdcdcb1b9d28e6041834090d30cfc294851f0a160e2430b886902ae1e3c2b78fdb00ae3f347fd856f0f1e1e340ab8a391f9522ae00488aa9473095c51c4ffb8c2a2f6a434c33f10d20e0c6e748699fee0cfc6cc852908720e241d283d707c23ed47fd850b0c2e0ce47ff89fd17b61c4c4345001899e27327ffc7a30e0a38827fec765139a268c6bf894e9ff72f646e74ff78102053c5ec85089f6b0cfc295808300fe2f6479dc0fd0a11373e1a8850894731d4c4fecfbf0ec228e21a8c11d029e03f219fc33f07360e845b48f3b07120e8c1a8830d1fe22da479d833f1f720e241cd83a107460d442fa8877005e015c30b878d0f1e159c04b86791f9a221c03a820d07621334114875313fa002a1a8cfb90c2e140c7d980fd095e017c08b84cb192619e41a08877005a00bc280840f0f16025c37c80750926002c1d885b513fa221a19fcb691fee373c3bc87711ff20d443c6833e9b9f2da47fc85411e762da46e7830d1ff60e547da4ffb9b96141c07e805f1965373e7fb8f3b16d2283c4978f3b16d23fdc507800910da015c017809700ea16ec18683891ff21e3c3c685671f9a37241f1839d095e002444386170ba61a4c00587530ca609a44308eed015e21d40328dcf1c4201ca6e4cdc90ced3fe628085031b963ecc7d64ff79e760994500807a9feb25d416489469fe7099433b4ff1955e21fa7dac78310fd3ebe4f389b513d62b8c4f04f3b9f5e0e6c79d8fb500f60d027f7c9e513be3e644d94fe7935e258c4ed8fe712953fb64f2897d13be2e844b34e5b8b86396a76ec98b1dba255279dcfaf07420e8c6d68fb51f663cec19a8faf0bc23f742b7878f0ace01647e68f35055a38141a9865a9fd7272c4e389c912e63f244ae4f3b9e760cea7f4c9e513da2d544f44fe787622c527f2c00f11113f8e4c68685131d3f864f3868513d53cee7d7830d073636b40758fe10f1a3d9445d889f1e76215a7dac08117b23ed27f0c5030a02053c5ec8fdf81060ce27eecfd10a01396e0db8e5a9fa32f641c1807c9f5f2da47d787791b5a1dc47d983511b2e0f8c6e585010f1a166c19f80830af13f061d88ac09f5f3f4418683891f5e3f027edc3d71fa93f663698be69faf16642cd87529fab0e041de4fd393ca1b8c4ef4fd18712185c6d6814f1f8215bc3c7878d0ace015c7e68fcb04ae1d4c03d8381072a185432a4fcf931a26243df898e9f9b0f8421984909f8336b40a78fb30a0210b41c18fc09f97002449788ab90f622ac4364fc9836e289a7d7c5411f5d3f1e0cb81f29473275c4f28a3913d13f1663e87629f8705f40324fbf98fa3efc4eb4fc19f5a0e927dfc9e50d0627a27dec9d913ce1efc4f54fbb8f061e047c586d91f193ee6132825d0cf13ede3d687529f6b055c0a785049f67046407e4fb193c22cd44da4faf8c2e3e727d6c3e3095d3eae00387789f5327a44f2896712fa277c7d3c6d11f4b170c4834fa39a8e25727d0ca110ef13e7e2a08f9d8f063e5a7cdc9d313a226ac7ccc3b110450d4e1aa83530ea53e5e64c89ec9f2b274c37189d09f271e842d74f918bae275a7c7c9ed0a9a27327c6c54d138d3e2e4f5854d13952fb65f6894a9f1327741d889b097b72f6c4e985c313a13e1e26789ce9f033e044e54f8593d227945a689d69f0715344e24f81938a1efc4e44f7f93d226cc4ef8ae313c93df64d08995133a2b8c4cf4f7b93d227943df89d69ef3108c6b94bb58a3e3b4c270848f0f5a38245da85b09eef281c1594e899d1221b27bac06508122b220a6c14d018d2cee3d68b3a9ee7186c6fc4f718c9a2b1a7b7c3210646280a702c1a705aa0ab2467c7ab1c0a233a7b6c1b51ed71b9c2fc4e278f5a389a7b4c6930ba93d9e149864903f53ad61838eb49b5b36b45ec85069ecb) (ReplayFast.packedGroup 6 0x14047a58de7213d41f683e80649bcf283c6f38fdaa13f159c838509d92de25ec4bb8ae312f13d2e2b387a11e96416e37c87969fb701ec0f8cc97125e01cc760800b103a20d459b401d83e20074507808507420e8c19f861714921edc6f387891fb619e483c905b0cb537064b7897308f6370282dc02d00f600a4106828d16e1379e2818c251f66404c32d4a499d3a1e543c985410d9e1c444fa80751bce21da0f8c01d010a1be43278641067e1e4c3d1905a803b02141d0833f1b5a3ecc257909d1f6641c407e805f0236045c2748a49029a007432d82db01be07c41af401d8c8a2b0c00e90098f120d92524c56f0f6e1e4c804856f0c8a1c545248ce1192e24bc0398ec1059a002c41a8d2aa13b02141d08dad1f6612bc19f84e90c9e01043208fb301fa046c08b814d01be41643d183650e7a1e4a82cc2bd20b1426e4b78b1d12ed37064b78dc112ed424e666890c9d670494759508f80be419a83dcce3123941961b0836505b6306a804c07b0e2d3d2e5ec8fcf0ade1e5a725cf4b033932de4d0830f12f502167258529010a366c0408bd908123eaa62bc0bf120502167258529201202143bc87711ff2166c704906307af102400340859c9614a404283d720ca19521ebd0091c9614a4042833f18ae32dc32e8ff907ae41e42bc50099c9614a4817900920a2166c3b84d2d9a5a3ef280fc97512f21efc4bd5009a012392c29480850ee21de418087b4a013392c294902f0ade2f642838ff399d61de2725d0090a3e3fcc2b4903b0a060f8c1f08e4a9fe702147f9900920f6185c84785410aca424c1c48e89203e424284cc67704be19f2849cff3201241ec84785652126325c7a790979fe2425619288a2a1271c34848c6790416419a847d0090a3e3fe2846c989141625d283dc51f0ace40ec28183e307c216c40a28ff8a013402483d8af4a117421436c897b21132e9c4c7508593162e9c4bb501f8d9e1dfc6dbc9d91b6e407a744c92f00ea3a247a7507b871202147f9907b196e195480483d707c231542b89084a10f1c44667508580f6414e497807510da002c3498dc6a01302148049052a107264460289eca1030f9453d507f80fe1c6a83ec711041619e265bc64b1b960e9465b903aa0f70214804907aa0f341e4612507b9fe6021432e865707ae0cfc829907918ae01e42bc507998ae3a742b88789012e19e412d8058a0ef1c540e28614a0e31e647e785009fe702141c4861720e23fcc8178dad20d605441f183a500c203f283ac975078e25ea839d0250efd3fce2858439074a192c7f95071810a19741f1906b2013142c804506ba05e36b482784ae9f9f118c5ec4d2d99423f3a39cc07901f9021639c85291a5a0212170c30f05c1021604290610e7214a4832c779073a001a80ec9811b930c6c4b54a8f8efe282c2a689728e7337248328a8f00f210e479a83a50c8e3664148901d0a3e021419f906b0e720d941b082d71d5941ae21c8d99095241ac207867910c33cd4105822b1e9e01d464b82ad10c20af467b88a2a0d7333c6584fc382ee394a547c0791a5a37240428fc30d9e1bf437d8f4f151e3fe27e1c08520c20f841f190651b920e747fc84af20c6103c2bc87ad1ca638847e150659b92021483284391b32147c1d2901d07c201e43d990710df621fc44f88bb10c2215c443906b05e20b3418a8ebea0e331c43a94d2da03a194c030842d1a5a40ea832cdc920c941be4d2906d96522662832d0530a824192835c6fd20d33d3c64b8ae500e5419e03d820ca0cb21fc45d8ae510ad418e280904f0a0d41866e586590dee19da82fc33f184d372604286f9067e372482ec7a30f25414e03c8ff89b933724329833f010a414c82dc8731176218442b88d71145416643988bb10c2215c451830f1461372604286f91b91415e4ef8b1d13654156187897ca0a7191c74e8dcb191541264e4902b155102160428529205e41241f1852920a336b46cb904f82a23eca824c0850a5240bc6e583a52087141c0308c9aa0730e245824f9d89a62502582c541028f185c58240e98e060a2c7db408581d2150404283890c2e3e7432381469f3b372c1d28cb780c2326c65b41479f2e410c0a38782960b3e5c7ce814707cb2644192897c828f40f41928b0481d3021481c903b0c8e194c81d83e507c60e2430b902f09523e5c82482d701d2051c072504997b6412281fcf97207e41364c8897d129e0c946618a32a07f330c715903ea0970f8c1f085aea093330c76e8fed207a411e5d38cf5208b12ec3ad50439322277c4f2897d20831b8c505503f9fca40f481f8b05960a262281ed03d12e940fe1928c07141633d444b8d8b155a0bd462280230fc52c16582898ca07b25e46608c7ea07340e428f902ea05b262418a899a976b3bb4280902d176940e604283890c2e40ec323865320723e5a81dcdcb074a10e428050399dba40de6018ca51f1a2aa453189c8a06b264418a89a2a0671b8c5dd502b931a0c544cf4085810a14a45984085810a0f8c1f08653067e0e2430b902b0f46309c7e5870720630a2c3a94fcb8ade15c47e5502ba05640cc2b88fff206236b47d984aea0673ffc81790318a16409a7ffc99112ce25f44d182c7061e3ffa817c5011ff240b60408bd8810b372c1d28061087232dc04280fca057191c37f8dcb074a1e640308cb70ae203f2814c30f1335)) (q (ReplayFast.packedGroup 6 0x2642804c6f9140111e623c90d31fe719541ca801c9f9b1a2c4cd4479839214a4869851f0a16185c23c801d072a3f3481390589f9b280436790831d6241bc766c76505e2264a23cc1c90a52434c28f8d990536142c19f83890c2e00741c183950a1219647668f9720b21d847cd868b1392153423c8aa89d9b0a445118c8b045a419273ac22d0cf939964c18959135a25bc46b89949993261c54a8998990741cc4f54b0582663b323a4cf3506c90a6e3a4801d0392142c1c4839b0a523ed43a481c90a5200741cd851f1b3212a429584a3072a150428583890c2e2c142b78fcb1f9a40c47328c8319920a6c0718c6299933324324804101c2318a664c65903460ab416c8c63a04e27344d18b75129d2c161cd903888f33e5c4fa905908f21d923a4c01d039213fc84c8c63001215c40a5874914021b3c5118541067e3664294822d04522c143d783650efe4292582c01d039213fc84c8c63001215c42948a231b3208a4116814b14021b3c2a0850b067e322c1b28b050efe264c54a89a4960b1dfc4f647498aca15a4004428985160d920e4c01d07060724280420f9cea16c20e4c01d070607242838d9b1fe5079e2148762839300741c1833f1b3638ac582856f0ace00240e481e70f6e3ae41cd83950ca9079e1c18d9b0ade00242838c9b00be083c08b8ceb03ce0e6c1ca865c83cf435c143900883932c142b3856f1f9a00741c18d9b001238ac2838c9b00be083c08b8ceb20c60e0419f903103920e5438387490512099c0f281e705591d2607586590c2a06b40a680410712185c83584e901be0af475b903d204e0acc3a48cc90ec631fc5f34cc98ebe1a2c6644749a05226220e4c7070c82193c3c987490392099a582c389003a0e0c715839b160943664bf8b5f12a1435e143835f03ce099a3c2c785133d435683b865c9aa71e0c8688b551aa5434e1cd801c93f327e416182c712ad43464cf8aed12f138ae6cd8c8f2132002223ccbdb1c563e6c3bf85d30bae247c128869f0ebe004c47889af08f22722818c7070f4640c2830c6470c924182866c46508d218526a9cd5312f5429e4cd868b133d41e605d8bfea0b33fbc4f64b4790ee21cc5a3800aa01f01ec03e8fa380f2414a7c9c4d313593dd62b38f929d131be47ba471b8cee426438d4dc580f601f403c8e889493418c6d68bd901023eca491c99f12f2276c46b896290c3235c4bf45e1933a0c3c4bb40858a0e366c07e401d803a14a443080850bc2190400e86430a3e142c43f888710ee37140054861867e00742f080850a1619040179079201d1786524801d087202142f08617214e193c254850b1b32147c491829110c111e623c8ecc90c33cd443f823d00f201f44308fa29247416449150a79492007421c80850712185c1d0865b0952147c85350af8db22eea853d01313ea38ac7a5887f215e429a524c33f003a021486683a11b3212a4295850b0bc2185c524864f21a2435436786f921a62c8c4ef89b316f62792869c2910f460d948698360a1ab1e8c710879708b63f32869c2d71972309a868cfff20b32c8c82c82ac94930cfc00e8085219a0e8425484390c2e196c24b90130f6e0efc28590cf18aa1e542b88a48a19f431c7bf50cd8a3e0072863c7650ec22f9c34290b5931e2a544d041f180f207c27ccc98d13063e644c54fe7980a25544c7898112d60c6c682401d810a00747eec3a31f55379e46985fc803b007404286171bce3f7432686410c9e0e2472d8fe71f4742d47d190c49fcf42fc72d8f9d19863f9c76e90c7219725dc4a490c9817633d2863c82314c60c941d8896e9cb7279c4f08969136a396c4bf50c5931a258c861ccf712f140ce4e38987206626627cec4d71f3943064c18315132942fe2718eeca17b043c1a550bb8efe1e0c81586e321553f766f3801d10fe3f747edc541194332847ed898ca14b24d445e899313d642944f650b993d6279c4f089691f4e25fa85bc94d0d0a252a85acf8d21093e8e2fd86e316523e8a6abcd57132542ae4c5831513394246812909d1416423e855898ca0cf264c4f689a51fc23c2a7edcb55131d379e00e8085067e379c320864f191e01e47ed90910cf2423c2819067191e15e2833c7ad20cd424637e8ec100ea325c7a78cf719c13f6e03c801d1fb6379a833d0671c4208b41488ff18b420d927edcc8f1fb619e443f908f0a0642440398c97062a3fc2847d08f01f93f6e36786fd00e6325c5dd8f4e9d6341bc5dd8b29130d1cee39d85b49bcf00746f3887f1586215c75888a29b9337243c04de7803a02146f3865b07463f6a84bc11701f93f6e6478fdb00f242d4281909710fd42d67d99012a16702ac79e4c8f881e323a141c20b050608f267bc2c719ed42c6845877ea12f425c42b4c63881e318a857cf8d1f163eec36c906f062a42b62a689869a9b35344d04923939a268c49189eca14f300c45e8993214a27aa7edc0791fb542964d28b3712fd379e1d08084803b00743bc90a51bce33ac85350ab9306262c571898ea153277453389e2a14f140c283856f17b1429600e87790ee2429c3c490a50ced429e00e87790a0242962168006a1471f9c84f50a196be2522170c98713320b844b942218e5e0884394509f85ce0b941258208803b01e400e4f4b93d227344ef8ba31365379e2b8808117b2140200ec085067e0e8c1d0801d0ace) (q (ReplayFast.packedGroup 6 0x1bbc50187e11456209413d8016a18b05a426e8f310b1e10846e34b87970e16d2835c6a7003a41aa85cc47f0b1d42962a88553140628ac848c51905f21d92845c1b50dde37e2840c4290ba541ae353840920ab148421f4bb785f22edc3b2488f8d3a223c6e34ec3804e00942fe4c49881210fa138c2711d852ed609386590e3e2f6c62489d312c62ed482a8a2f21a141564f289db0efe1bbc56788b111e224a41e285df16de2c1c4a58ff3139213745fd90331ddf145c777503380a228ac4298a0308fe31042c64ff389c23fca5b7c61707122dbc23c4fe7845606aa5dacc49024e19642a08bb5200d31260938617189225844e88fe720aa277c8198782a0ab22b447689251b0e247c58d88170336109c417c1150f9620bc592877f0f061ba444d8cef063e0bea7f3c9d10c2e13ac7f389df1c3e3e3281bc1670b1d387e29187a71c3d40ce3b790aa9fcf22b447689251b0e247c58d88170446109c08a8051164a21347f38a430ac2226a7f3c44d0e6531260938bdb0c2e31227d2cd87123e2c6c40b88231732298c1118427022a302a7ccc77f114e208a624c8230dc6229c3bf4bb589c2147c5da84aa988f05fc0e14a2d8f4e1dda339c145022e0602297c2070ce514b628f8ed287db2c6c82a8a42841f2a0424784e10a3e3b4c1078743028a045c00e818107da035c256427d93161b8c4c64127824e4384297827d024e14b451687ab139e1dbc4f589e121c2185c4f386d1188e19440d389b508f617ac3408728988f09f4093852d0ede42e2296c12721c214b4297c6ab07ad14b613e852d0ca214bc7d7452d84fa14bc4f589e113ce1b444d2861712d209dc623827d0a5e27ac4f086d1134a25a44c9865b078a170c47e8935024e185c62482eb000e106429687710f6a15f47238f6d16fa3414222847d06262852297c27d0a5d21867cc8fe68a5f27843278969134a21844c9427da1c2049c29786ab0bd609f47d283011fcf06a41ee8d929f4b1aac6248f99846e1aac00384091965315e4f189c919fe1ca2297c27d024e438462b8b9315221afc2978f99202604647ed850298931de462485230f69315e13e812721c2315c548830918923e643d590251f4a409459c8a0b12f231444b94f99a04a298262bd02518ae1de417583011fcd315e0a383dc9673263c505897a94c3301459c427d824e438435a827d07af17ac0d483dd19660f5c6c9471b8a9a40ca13ec12704fa1dbc3268617206e3e6213ec6b50a462982093c27d0e3643848528c5720d6069c2f586ad196a21fc8098411024e418a62bc71b132625fc13e89ed13d6278447e88bd126a196c4b482c714620c8c1908c570db61f846f18ded139d315e4f081b7058e264c30b82b714620c8419188bd126a308462b85fe9fdb142408e8cb49deb132c4fd8c76914f12e43ad471b84fa438430b8ef50ca21c6c4534d3b81520ab238dcd3b0e36277c4f48d2112f91c6e7f686cf0e3632d435790408e371c6c2f5867920e701ec7574fed94161e043bf895311a22244484897b1b563fb43b187610e520d3417a842319dd3fb6340871b1145229e4c786eb114d34ee8128fed1f4a409483990d7141625e44688891121225ec4bb83530b8630dc1a68d3a9f4b262c4aa898d1f4a25aa77ac27d21c2185c32d9091218a3bd44ef908113d13bd60d38d390bd61ab434087611e16142c86f908b1dea353286fc77f180a3bd62a08ef52025229e4c5895512d61b640db877f114e0ada869c11d0a1143164c1898b131e25ac36c87811717134c1d88b8b182909f6870827d0d4617ac0d48cb3081241860329041815e4182240c7eb10a6120272fc7e51cb7171c72f4db5836a36d2240c3cf07a21084240427d8c9a193c13e8e5a9fdf058c3f1427d8c9a185c13e8fee9a8f147c85f427d8c9a193c38f85cd0c2e09f269dc2f305ea0b7c69d8cee8dd72554163896a84fb3b7482090c5124a23b44d689db12ee0b1c192889714160acc6c5889b035e20240cf827d1c2a1d8a13ec9db12ee282c476892520820b1c44b889b104a1bac1928d8b115a0bc417a827d21be2c942f190d31292142c28b90bf1a8d43168628ba10dc62dec4b750e18bba11e2820c96112c641044a950df924a23b445689db12ee1a3c44b8a0b11362c9286ecb9721b726cc4f487ed1399435e8128780a1a71d847f650839b32140a506cd9917350cfe19f8a0ca0df1c143a9506b8ca23eba38dc411070e19dc233871aa0c33664259505f93ca2df44f450558a1641361fb8500a07f150483945b39f1e1dfa1f3c5b507ce16ca81cc8eb1735405e00484d310ed403629090169957103c6554b058a1636643b2858904262c127f9c51f09552e6e2558b9b09650cfe205807c8537102c00441c99cb21d8a0a3c1a90bd500760e48529067e11e414d8147184a1e647e787130f2a309c5e681c90872434c00e80090422142407d80650a3e0e543db865d051a2ef60d18ff2894740344974147839214a423c829b039210e419f90d3003a0e0c284811d01fa01940a281471402288c83086cf045a08a428f87af06ca3ac485241478706142408e8bbd01fa0514075850b0712185c25184a90a3e0e547cb89f51f6a192402080e1028e3e0c81f8eef209932966528d56967326344c9898b13022ce44b54e259c4a01927f9cf35047911e68698ff308f20a6c82f5029a0aa) (ReplayFast.packedGroup 6 0x264c6a18d1716de177c2598f97015e2d5c57a4d4393b22784667c5bb16de3fca428c4dd16ea05a428b85190b1a28ac428847f089243a25ebc5650ad23d3c28584ff0a4a40343a38bd6842f085c3b78cce842f049c08c89d913c216ec30b82171a86194c5b789ed183f2e6c2dd850b0a56307a6a1c119042e264c4f6812713b227842dd86170cb225a41e28d1716de177c25980af1a863e5e4e789ed1bbe22f449a8ca31f2e1d8428b87d910760e441b8875a9a8729fc6a14fb189ca3bb268bc127023227b44ec89e10b76185c285852b16de307e58d89e716ae21fa10bc119199e049c3d6852d0cb20a4c3d6852d13da276430b8d4705aa00fc68b8217194627842dd85d5183e3ec268bd0f520c205f407e8a80999f04646679059060e0c2468b887ea0b3333c2948f638eea1d0c3bc4ecd964a28ac3f0885102c242e2667c11913da26940938ccf13263c2c3408ca31a8700748754ccf93da26942858ecc97af27b46518760956f094c3a94a7782ae350a532c52914ca2986577877114762f5c08d8f62842f085c79a47d78012221a3a3ca7f0dfa333a107c2d5034607ca08cc20f02321f5c3a3482f9756274a3ebc541145e42ea3a3c119041e14a43a38a2f067a1e9c7c690ba8e8f083c08c87470dc628bc5304747841e04642948a2f067a1e9c82442078fe6202c10387d6841f046429486a5003a422c204843f0e8e1dc208cc617024e083c3298119156e41647cd8bdb14ee249447688ad135a276c5a18cd7163620bc40b4a77a0ca2b3c26983b117fe29dc7aa8823157e36e451b89788b0b043c2c25065975626ba66bc69f0baa2c161118762956f049c55b81190c2e083c32989ab13a2248445484d307622ffc5678b1d1b721d642fe8a3712e92ade66b8119041e194c30b877f0f06094483289f520f62c1483588ed115a277c4c589c715ca00346ef84a71a0e230c3328453108e2adc06584c6a0d716ec5b78b9a960b41ec3bf878304a22c143bf878304a216ec53b8ec3159e41ac1f24b0591da22b44ef8b05138d41ae6cc82130a1641ec4478b0521be1d92832c119041e421410b877f0d9e16ec5b78fd78a3e12ac25980af14fe0194875828f1fad3e9609e8bfe9eab023c04483b107a1335e08c820f0ca626cc3298983135a245446e889d094e2b3c3c1830d2182335c4d489f51bbe438c28b8d849d3f00745cd4d0f80e2043c7aa4cd7842e1a3242cc4a721c51a3614982d50f5a114679a8360842f12348354119824e083c32981cd0c2e13ac08c8bdb042e248447489d11f2a26ac4e989d70bf6208c531824d08a2026c1d581410fca1fcc4058a6f0fae06440df8325040e1a4410c8762842f04640938bdb041e194c0e6861709d6216447c893113be27944d98fd30bf6208c531824d08a2026c1d581410fca1fcc4058a6f0fae06440df8325040e1a3410b85d490b30464093820f17b62dbc66b8d990ca6185c820806510b21504687887a99af185c3298b6f0e3e0a3c10981a310b224a447888b113b626344478b991d3e335c2a885531bbe1f8a74fc9af13b607346a3851f007e12cc05283b1157e06b40f982bd05aa3a7a42cc5410d160fb400a86e30dd22494476885913593a7e49488f11162276c4d7902b133e252c4478aad21a2137c09f8e9e99af271c4e488a5123a3e9208cccd714fe1aa42a08127041e194c6cc90830a0204646e584b299af335c00e85411e233664841850108123c42830c7ad1505335e2a0812720c2335c7c150618a82049c66b90611f1d2d5e208838716ae2b22830c1270a82335c00e820f0ca62e6c2a0820f0a16049c66b828f00be007430b8b2320c210446e783871916142456483a720ca1b3c56090f699af018c28f8a81176601e47d98cd6a0c3068c03d9060a1f70b6c0bf8368a1f3104411750f793162a544ce50f58f5a05dc54150f3930643c654a8994a0c3215c03c807d005200b454a81f305aa01ca429c0070ee921260288a2b10a621225dac6ed076a17da424ca0308fe2122427c4bf0721083e0938659176a41841078127109e43967c18989174e25d2107c1270cb22ed4793820f0a52422e3528faa841f049c32c8bb5041e41863548a7f1f5b366482080af1f59083e10790850c2e049c38f8659176a3c9c107801d109e422c4b3895d120a233444683c5160e24e426e8bfb111e2e64567903304264182845c1270e3e1964107884f003a0f1458385bb0c2e29dc761908b0f060f9487790e520f6137448050e58bbe223c56790e5127a13745fd9032a1df261c5d38972a1af2dd426e877f0a32145c37686ef1d3640ca427c01d024e3fcc32c420f824e19645da8f270a82083c4278f8c9e4f1a9c204848b073a149c21f484f976a150442786a91b32420c4f785bb16de12ca427c1270cb22ed42a0820f109e435a453c88f1d362e64852484f803a16ec0938659176a1504107871f0c2e213c3be88a70bed213e84585bb1d8629dc2a08b0721d6142c6cc82131f1e213c047808b123a43bc480484f955a0f1444787651e4e154c50187e11456213c6ef810d08fe43bc49e4f27930e0bd45158f26a1df13742c750ed811602341a450eb8a062ecc25980791f65083e28f8ed317661eb4017820ea1d311142fb50e7891610fa872c88f0bbe377c5678cef0f05438e6ef8ceea1bf261c17a8ceea1af15344ae50d18f02)))) (q (q (ReplayFast.packedGroup 6 0x149c14787910a8215bc631849105b202b4698875288f311e432983c51a8615040938bdb0e3e185c813850b1f6231dc83d88510a16185c5b78db709660fdc8314479824e2f6c813850b173611e45b786811b93266c78589889a8702140938dc90ca62f6c813850b1a8627444af899b1312235c4ba4d438a062dbc2598d431f653726813850b1a1714046e58b9a94a30214093879b0e8600743d08bdb1a1627945288dbf8ca63ffa528c99113462e6c4be830f14a1342e0428d0b0a82049c3a1801d0f422f6c38f8617204e142c5cd84b31dea0f143298b0720c60fdc83d8db710a322a44e8899b131227144e989471e161a444284db7a0f636fc6db868b123e361c40b8a431e160054338842704460bd44ce899911b224fc10186e5109136de4ed88b1133e27244b18db7129536fe44a898b1302261c4aa893d1b6f177c4284d0b9a1602143a1801d0b3e140c07e8d43829e309a68bc99f1392252c04389789a17049c042879b0a16409c4f287a113be36641098743003a2f6c613830d1dea294481389e5139a26444d189d7126223e445c871f0c2e0f143298b0712ce253c6318ffd1eda152c17790c51d9929464d189df126223e445c850b0c2e046450986e512fa0b0c5288b2e917705f42da43e39d6612cc25783e309d219640bc82db06cd221e2818fb309650f2600483c890e71be43c845b3882238aa093c0850df2049c3a18a7f0d52167c7d68dcb0cfe324c3c94127810a1be400e85b30b3e049c3d184891d120b542cf806303460bf47eb8a83055a02b40c1459f80be4102093c653003a021409384090a4e1dba093c6f900ca3f5c5cd828f0df2049c2858873045b08b42cf4873834608f41058cb108220f222d9c01d010a1be432c8f271fe62c1c434805f0b661e8c2448f35052238840c1848506d20d9415e830d066a3b045b38ce090d33eb403245b3810a196400e86f90c2e084c43985b30f2621a43c84873960e3fcc1e281270e3e12cc87590631dea1504208907b117621d444f881d110e21cc43685bb10a116ce04286f9024e16cc4758c268b67142c042878d1b9e0f261e4889e89130cdc2b887968793215c54a88ba824f1e6c2d94119a1e626ca042c0850c2e049c08c8657039a27842448343079227ac4f386d113b21a0c5a682430e56289c10e827903161fa441342438dba37e4121872a8ed71b743908dbf14050f262448085024e27644f085bb0792046432b861706020b5429487790d021dac2ea4489891204641e48cdb8f6a31aa453c7ab1549122609380850232195424489e713d627647a68ff289130f2409381190caa229c2918488999f04c40b64c6b8a521dd43b88007087610c43b7d063096502160938119010a1dba00cc30100313126405821a980b24dc24a845d0ced2bd612d81ca8e3730146e48980810b0f2409381190e360c0400c8af517b6409429487790d02300404283f70cd6307e8038ca096af02b41564af587921c6c1808127023219542948779114f04e43598fac8ed7065c3b548598712176a3b5c301055a418c20885968e370f2409381190c2e1dac3da85b317b62164824871b19b51dae1e48127023219542708e091fe602bc3b58bdb16dd222e82688828787100c20283c28ed7148c09c8489803a1de42918c4f000e1dac2448c4890b340944ee8f9913c516ce6358c4e87930f2430b8127023216cc32a89cf13d627644f688bd126a0f146db89931bbe375c5c185170fb220ec43f836b072116ce1e489ed024e27644f0811913d6245c30b8db70afa1a4c45e893509d61d8c3b08223022a109c6b943c98232049c1e485b313aa274436c8f830efd16ce09381190c2e19541e283c9114e16cc1e38693124a23b445689c711161e0c02e87610a2e21644c545b38b66277a453c92d116a23d44f489dd13963e2c2dd84cf111e2fec66b8bb5173240ca445c9df138e1a4c2a88553170615fc28b85190e621ca43b18247043e230a42ac3c713950f261e4812702321dbe4e889d50db242321e4c1270232195c3b788a7210a277c4ee857d0686073430b84eb0ac2157c34988ad11da24943b08763022a0f2437087e1104a215428d804f11150f2608a872b0e521e0410f8dff08460f22453c119024e333c32a476f8232049c32a86170ede229c4ea89d113361b643bf86d9138a275c474892111523c8c3c0831d1bc24292530c5170ec1229e30b88a713ba277c4ce89c714c21a4c74d87610efe01743c185170a321b8418f88c294c3271c4ef88ad11da24943498e9b0ec215fc28b87290dc24292453ca61078e26844e583c711ea22d449685bb078a185c45390d716de2c1c4a64a6193d216ce36c85b28edf04643d881270caa138428f8d471c1212ac05783e11c8509164f489a3215e264210bc93d127e2a544a7411995ea14a47b182170e8600743d381190ca62e6a10bc52914c1046657a876f0232049c10b8af50cb2387c4e783c512d215044ec89e10b7623f449a8617134a0b345b7852909663d8c25580a505d63e1c272895102d235fc46d8d950b1a0354067813d048a07540e985d70bf212fc2248d0b07212bd6093811913b227842dd861713da2bd43298b5716de307c4ec4bd78dca28da5abcaf50232085c32989b513c215040938bd717fe42fc4a880bb12fd2bd608c89ed042e049c4ec89e10b76185c32c8969078a) (q (ReplayFast.packedGroup 6 0xf6c870808510e61e6262ac5030a163152439c51f11f512b6401816c892f1e9476543e787b60d5406c90e11bda125a1edc3db01b212b4766871700fe0f9c367835521c2221c43989df12ce27942e1890712f93b361ed83550102118c8708ecd110d0f9e1ed80d9095a0f9c38b807f06aa194487088870a1631547bf43e781020d5432884ad21c2036444383e71efd12b61aa83db010a1c4438790e1095a3c4403c892e9e2302141aa90e107b61c447888fa90a0a17ac757867d081206a443444ad895a1abc69c822b14453ea64438d991e8f06a469c4f1186aa438406c8497892e196a282c681196a19d43b080fb0a161412256c41117663fb47a344979e22069469c43db86aa036425683db092e19447d4449781b212b47bf83db86aa438406c849707b6196a790c5c50b8e050c4818d7709810f6e7c883db110d125e1aa90e10ca2125c1e08f9116de221a62acf210ec1125e041840f1116083433f43bf892e0efc62a44ad810a03642568b2f8f6e1e42256cb2f06aa021487084ad0f3132762e18c9c83ef24340fb43db9f2235ac1ed8b6e9f2314ac6cc8cb51a7208ac33c44ad91f60cdc19a852b0a4e12b439d4b6f91c601e21f3d0e101b2142c1f38d98965f0d548708081110e21ce6cc850b10e5222e207822e90e71d843408146895b32d443943e78cb6069461c876086ab036432a83551116147c540904b07ce0514256488b9116264406c89e90cae073432a8fc70d9e25f44ef89d70b76273449888f911720f1430b8b6f1a6637e42fb83b5076606f47c88323165e0b247e04f9193ae24c447c8f910fc21a5c41b83911b8d3f1e1aa879101093f06583894e9ec7103c477488b810a03641aa87950f2209947e08f63066e053c44585029f831c3c2318fbf172e14027cbc98905e2266a738c8a9124227544c4899b166e25d24fecc9700e60f84785488b8a1620f67fb87610eca29b434982f113410f86738886c86ab036432a83550d8600747f980d906aa2f6c32a83e113d2277c4eb89e50da2222c4e689e513ae27a47df83c50c2e13ac28589fd0cd61ca46998443012a293439943e181b20d5441e8f970e2e01fc1f04f9781b21edc0428f971f670cdc3cc4f9781b20d541f0cfbf172e0d621aac0d90caa0d542708a810a3e3e5c0a285b107c23fca7cbc51f06b10d5641e80d90caa0f1432b81cd010a185c3db835513d2277c7cb8fb30a06140420487990d9e1c44497812d01f601944be82131f213ece4ef861713d20f140e68d9904263ecc3678711125e04b44be8f91939a275c2dd85f707660ed46998df9126223e461081bd0fc2202441b8391033a3e427d9c7991f2f0cd419b892e86ab021406c8657107a1edc30b83551f2d3eb6146835e9f2f1e643888f631f2e3e665d980789f2f1e643888f630a1636641468f97082201e27cbc76505d614240a282d506bd3d8e004886d00162e0c2858358981f303c39843599ff2221a1aac7b7066a0cdc1ac8355001201d447f886d0052002c2dd8fc71ed13d363b18be70cd61b44791c98f1e16268241ec0d91e461b0c00e86550cae185c04084ad17b6221c285883d13ba27445c189de907b1edc1a18fbf078a07342858d9913fa084c3b089e913ae26444f286d10cda1cac441820304f220f404a44ad8a3e2a042708fb309593c8e20780850102283c766c5091c5714ac07e4a658e0e0cd43cb40d9810a299406c864d21c238aa744ce2120620832715c5670b3e283436285ea9c3f159c37c90389c1328342f54a65810a29946134dbf8a0616d4655c145212d28360d48a0c966b1be4351887294cb036487088fb0a56366406c90e10d8a051a47dc5030966053c7d948739f7219e475785ea8c3f103c09390d3141d11e63cd8872824f29fc65540d9810a11e43d1812717b6185c70480d913a2187c2b3851f0a5a14044d58dcb09a623ec19b88868c3f187c4e248fb924222a43d18b7b07621b3c37285fd0f2e15046df89748c3f185c30f89ab0ca6257c4ba8875858e23ea30fc92111522dec1d886e50bfa25d41f1c75b0936127451b8a070a9e2ffa06cce09010a11e43d180d90ace147c29685011b9602143d18a650c2e38ac4ef89b31c3e2dea06cc127010a11e43d18a65166a19645ed8b6f01b2277c4b38b07129e0b4430f897c81b3021423c87a3024e2f6c5b78b350cb2382458d88171c56142c175856f0ae2036403a800919c22c1c45188751986092206cc0850f460cd414583e306c20d9465c80d909652cd6704808508f21e8c532812717b6185c3298b6f166936fe5ff8db9146d2cd65cd8dbf0a1606b458d89df166a26ca715cb1b0a16387c1f64e09810a11e43d181270c2e274c4ed8e090ace147c2968501135e372c7e08e1f8d9e12244434e09824e276c4e98bdb16de382432c896313a62c1c4a582d10c3e25e2704c08508f21e8c0938bdb13a6185c5b789db0ca626bc1d885fd035a36fe14982d51736366417e81a3041e2a0c15680d7007d36de4928f551229350e004886c9693281c2fe4a51933627144ba8087128d21464d189cd12fa021c4a74479810a294423c88511662384c7b148519d6a0f7239dc0fd00122d2223cc08508f2159c528851f150214b42808dcb09663ecc0a781450e761e5a23cc4791b7e049c5ed847913ae185c0428a5116de277c32c89b314261b3c5cd850b1b32) (ReplayFast.packedGroup 6 0x45862b38b9a8947159c2a084a322a645848b2c50b0a52457a8a9d153073644da8b1c97317c226628b0c4a30ace15c42b79137223e2fae1c08b9a8947159c2b785710a822fac285852922c2128c2a0856717d6142c294807b22c3457c1cd915f1d3e1d84704c6811c11457e7df87611d3f27a44e68b7913652fae30b85670ade15c474f91470fae3eec005887b08f6456c2b785710d9e1e244658d431eca2fac4974e9f8e2a159c74f915d15853a7e8af85670d863a7a8afc5670e6641dc32e802b22bb0e6c5cd47338e660e041c290631d19456e2b7857100b10eee1dd8008867f350c4978b1b10f50a6e14d83f7067e21ec56186cf22b3350c521892e94b705cc52d515789221d428aac6330c6a25628a9c567141b28342f45151838a3d728a7c52917354136826893ca26f15bc2b89136a29b05a44a3514b8f32053c5668509070a182a8a4c71320b1451e2b78571001145161c0903aa28700240144185830a047c09184ae87cf0f9c64b501996fa0f044719018858b02ec0db82c4a03301e480c514191be01ea89fcdcb0cfd44f64a389750582262289dc94913160b044bb51398d023d42767c70d1d9d3d8e3858f62a26f0ef488f5135a23a0e1488f513388222ae2898c70d0cfd04762848501023a0f6a26dc4db133d44be38a807b0772182a896c46508d2182a895c25904aa18326a5cd4b13b144a6561841111dd449e2de86d30cd5290688f805714821832892c6d31105448e2de866a941300b4017861087770eec5044f539ea62b0a890c3b919b935666ac89cea23f1844493860aa23b118c22f860aa227444c4a7511b8b8619b288cc4870aca1d541488357201a16d2133c1ff04cd3f36660902b06363f321e3c9891316264c4c783c71321445e01f81fca22b44442f2843100c9444e4a4894d078e251a888c5e90472179283ac97f20ea25da887c2630cfd443645888f112521f8a885c8a911d224843f15109930e26644b988d712b9189631289dd12c218f44d64acd8a122b3428144db9392278c4d784db1295441e4ba89790d0625ea882c45f0a11440e4d2816912a144062458756a1ff018402f86c8a1fb017c0d48744a1eb3e9c49c50f38bd600742f350e3862e09bc1a450e188f6350439750df82ca162281bd0371455435e30c85bb142617dc69990d387660e42868cea3076d41d683a897c9d6b29fc7db4e13834e07f40fc825503950f763cd8eb507ba384c59850c5826e301a828c94716be25d27fcc75517c72f8c3a74933866a24ca7ddc00910ed3c863ac8f209db3375c76c4b8b8c4e2e2a5a7c77b1f75136e26d8b4e9f533ea47fc4fed8a5241426d1c4df1b452c7e31f8b1e9a5f0bfc6974ee18e3e3fb2579cf6515e52bee3d38eb50a6e3b82467c7ab119e2bec5084f77856a030405f8f76968300545a04d8599c63612424cce31091244e00a89129beb023c6fa50538012414a43ac62910e942e63bd8d529d631dec7584c0d802a303268fc1a71a3d090e30c8242a15f22540fb5051a0a24262850c1b7056d34be02f8d2e9edb186c5cc43e180120f8230fc56f0c3d29262548a489ed3170c7b64b4b8c5a3da2317c62f16951d1e02f8746892f15b424b420f851a083a7f6c5ef1fd9373e6e78bb29d2b133474a4a658f46299284cc52909551cce23283bc883b10743994ebb87063aea720c23b1c8106e65158b25140606e45124d458626351284bc6ab0bcd42362a781610b1106e636e81b90bf1422e36d8a02a1071b9c0de8a9690c31aac43085e6a1032f6c3ad507fa14225da315c75718b2124207bc7fb01ed1896312862b0c462592312c9b10c4a256259fc49d167d41ae84c90659d5e19f282ccb7d0f31413649f830f12750b0616087bc90ab27344e289c710aa273a825c96919ea254a820c43d086a1d5a7ebcfd7131d384e7098774a07309840e55033810241fa817c43d0d99401e03c807d00f61cea7fed08d13b13fb681286d113cd315662889c490e73e544ec43d790e61e5a1aacf1109110b1616282b6828b0d5404280d907ae3b340a290e118aa3c4420a4467931e119c4aa4c5586aa0214766814518aa3fb27fcc4b30b3e2a447fbca9b0ef13fb68708fdf91f61e627ebc9dd134225ec46b89649f8f28cc4a54fa987ba1b040a344158a52221a19ec5290679051606c83d7028a3c4462a835887d326845a6899a828b036432b83d70caa0d540428fa918aa40bc77a81448467267c1618978828b1404281902f078a07345ed861706b212ac2598fb1010201fc0a283e9014a3c3c68b8fe51f8210543bc82eb05560a9c11981f3035a3f1c513897717c226727e3c9cb134232dc51fcd7f129910561fb8681086219ac20a836b1f8e327451f8e6392ee26740438e629f8f24b447a89dd134225ec3728c949f83261c4c0896b010e24f27d4c79f0f213cee600877896fb02047ef440b876a2df21edc08108163cea1ebc35501b20f6c32b86ab21c20f5a11bcd930a0608dc08d806487b70d541ed90e10d562e4a766c5230f3a0cf262ac52906a91c5e213908087b70f6c1aa43e780e60c3c76043db8a523e641ac435586aa0f6c06c83e71bda196a233cb5b13010f9e1aa80d907ce19447bf835521c203641f38ecd1e2219440d385eb08ce1c5c1e0807b070e1014364805f01fa3152233c46708c60e1c03e4f11810201fc38b4ecd86aa))) (q (ReplayFast.packedGroup 6 0x22c449489e3133e2cdc84e4c579efe423c62b85c31e9a1a147be894d0582427262bc99d1daa27725ebc3b101762fd471b8c150eb2127436d85fd14660c64503462b8f422a0428f8f750b6a138c339461f83521ae42f644578c3e149c5eb852901fa04640a28d990a56142c62b87a3052218ac34086c508ae1b3c3b08b5888af1e8c3aa8ff90912115c55c4c579efe1d843408fbf17d706a42f34bd781fa04640a2861f0a522f5c6138bea83470a3c0d181fc984f366428590fd204d2fae07e861f0a52277c4d989e50b86189c1d889cd126222e450985fd0dca0f8c4be4bd78a16433a5dec9af0c3a274a5acc9df136627943998b7a915f2f645be90708e67186c31389aa8c3f046428185010c3e2e6c5248dcb085a12bc0a684e920260b5c0208cab01bd187e30f81190a022e6c7e78bd901020ce43cc46e78f3e0cf230fc1190a02020c5ec8b9a824f05846a04119824e03f406c85670ade187c6cc89f50ae2150408c87a305222d1c3998ff88233049c07e80d90ace15bc30f852709223664109852b0a160f744fa85410dce08fc38382850ea21b1408c46e78ace15c42b78541228e01d47dd87d7125e01cc31383b110f6207400f88351bca376437286e7211a1f8230fc12701fa03642b389f50ae215bc2a0861f168e451c03a8fbb0fae0ec4313887b103a20d42e18de50bfa1b941f18ec08c3f049c07e83dd0ace27d430f8b9b149236b41cd84af09d203242b385710ade150403d80751f76287464b87d7228624bc0398cab17fe0ec4313887b103a007c41a80df05e2170c15e8d451bca17f465f86e50dce0f8c24e87f88c3f049c1ee85670a8203f44fa8b9b071236b4075861f115e27444d589d3133626241d8862705e23794785866105cd22be45789db116223c449489af131a267c30d83b11bca0f346dc8449192a40f2457c68b1b8e22bc4d6461f9262187a5a3c7070f460a2c7fc473380ea3eec36783b10e6522be319891e8c3f2f6c4ef88b9136627944eb897d0762189c5ff8a131b722f5c55f412781fa15bc1e081270c3e13fc6788b46902722b4492899d166e277a399c6271bc9187e2b3812717360e6c07e8b46824f159c2a091650ae203f48b083891b5a187c4f98bdb024d187e6758f3b19350cfe3cf8b58824f3efc2e989d113aa26ac57189d281fb03f4093851f0ace2a045078bb3184a053c1de81e180ae025a093c0fd0e12078419f87330a563e4414d81271faa187a399c0fd067e30946e78709141e23ec1de861f8bba182a19fc0fd0e12204c56141e181fa1c240f08c251b9e40ec19f861f077a025c3058261094719240e3433f984a23ec14dc7090f2230946cc852911160d643db833700b1078607e87090ade15c48ad88eb03c20a6c5f5913685371c2414d8411077a025c02b825b1d3a1d0c33c429ba262322c12e8e9c83c315bc2b880fd0e1223ac8ad81e1077a1ccc20890432251078686a911e81fb0cfc14d81e1094603f428f8ecd0c6e1402251c6ff184e1e4207ec4a303c20a6c19f86370a0214242958d9901fa44441cd80788c6f44745ec85e521fe4452251c29b067e14a42808b9b223a2f620f0c33f03c2147c766850107ee372c47d87950f321e843d2916683c30a6c19f84a31b32149c29486371b9645147fd85090c22182c3ca8bcd1956084437f87b719ba1b0c79a81e08c6f128c29485271b3214ac285833f115e1b3c38987150dfe1cec7df8e09177a18dc62b4bbd8d860a341088bbc9c131edc3ca814f0a120fdc8a94cf98c7226aa457c4a30a520a6c19f8791115e309e3d18c270f3245245204c278102452a457c7990f220d643db8337077601f46f5446793d218b44eb41e1851a0d7c0f0823c85370cfc30b829b0c8219142ee84670a56149c294851f115e147c70486cf0a3e14a486e48af86b21e6445781c70e7603f4882861488cf0a6c2ee86450c82185c19f84eb0a02140c47d888709561e6407d84cb0d9e01e42028065042645742be8ecd092e138c0d485eb0d023c3c2338fe519f2309c3b18f0b17ce045448889a1132a1a1c6b94cf993d2259c5ad89a2984f431c10b8c0f93460b044be45dd8bba007214dc33f05361bfc1ee8c270c921e443d087a30e8600745cd850b1b32084c6078339115f02040a78acd0a120e144574c0f8dfe1e443d087a3184e0c343248cf9204e27944eb8967134625f42de82cd208a0ad214dc6170536142c294851f1f7e303c3678c578ec2436a607c33f053614a428f83590c2e142c8af85271b32084c295865d039a1e443cc87b7066e0d0c39d844115720fdc7df8c570ec224c447c89e9139a26cc4f2854f08f61b5c60743598e2a2f343c883350f6d0a6e19f85010a060fdc6e584a31d9a0d6414d87a51fbe459e36791539f7e342c7e28be714863722685c9e913ca220c4eb4c5798ae19ac2de89d513561fb44e2429b8f2a053c14d44a3867e342a1acc07f06b10cfe251833f0c82454a19fc4a307ba1bfc2b385710ade150419f8deb22ce142c6cc821319f1459e25185710ade1bfc19f8deb0ace2fac1de860f04aa2e6c1d28ec708661d425f5cbeb0c150cfe25183dd0ace15bc2b8854122ce142c6cc821319f2451c19f4cf993ea08fc8b481198232409c83d88b911f227344d185890b0e42340b3847519f145a63d18ec4a2cf128c1ee857122c200746d68e5d01f9) (q (ReplayFast.packedGroup 6 0x3ec4787893707ee029463b8541078a3f945288d171f8201b408c8039039a021c223c385192104668838683129a0b044d040399e1e04642de85d3193a12fc4e58475007101b62de83c507ae0a8c3bc86810ba619c410285ef18d200ac0d6875b06d6458c23a8391106e2cfc036844688eb109c2108586888f210459f83b70046131a1ebc64b225d0efe4f285bd13ad0d561dc8386846f1edc3c940878cae00f41f740399e1e04647878c7f0baa0e4441f87d3102200e4043811b92e624ec56e896c810f046c4e5894d010e268208dc6d1144e1cac10e8b5c8233398c4e340fd8236046407e82370df21e843c8423781fa147c08c811b176601ec08c851f141e046c280840909262ecc7668dbf0f4a07c2114c9830c3a262207ec11b023203f411b86f901b208a41aa86a31b4a179c33c900920e508a60408f990a5636642938a7f09221d441148a2300f10d5608c811b06aa0476207811d00f90d5611b80fd01b2046408d84790df20efc285852b0a4e29fc1aa849107921e8c3a6435582321be408d83550f310efe5d9903b110d0d566e78257207623ec295852714fe455a11bc0fd023208dc31289f31486347a11bc119023603f40a2823713ea0efc4098aab025a0f043bd850506aa26c41eb8b6f13550f8e05d82c91c7229521ebc69314360ebe4718b8286ab27d432f84eb075e0d541c48a0c86ab17346db835507c622d44e5898f1f120f5c6ef83cd0afe11d43b2876105e638ca1f1c3e31746375c6db88a511ca40441eb844708ee158c42f886310ba28ac3f58ed905ea042419082e487c72e8c4c343af93ea36dc2a588f5116a272c7c489d512f62afc2dd83e3036e06ec3ad83af1c9a2cfc722454b93ea1d043178ad31bc611ec4fa8ce707620f341c48b9b0a162de45c1854b12ea1f8436e81bd0bfd18be6eb88a5138a0ec43498b830c5e1d8c17a8d728e83261c46a874114da26244b583b10a961eec1218a4f157e1f9410e880d16b914164fa80fd0232046c11b83bf10262aac096814510c226b44e389dd131611ec6ef8dd710ee2cbc28286cf1c921ca43978a8512c21a641d6826d11852cbe7d9812490ef27445c1850b10ed2aae0a28fbb0fae01d400483b1001611ec52183cd0712221c2858d990ec244441f048138232046c07e814510c20efc4fa823713be24bc45c893111f227344d989e9148604b423d83b110263d2c1e886cf0db61b741c487e50fc22e6c4be87d10a1636647c8858f0426275c2dd862f17e62c940b2803490c314a44308877976640ec5cd485b8c3a2712409c9cd136627a41d8861d08f62a144eb43bf8236046407e8a0f081e047429383be846f046c08c8711046e0cd43cc462b8ec2277a11bc1190e22046c03f80fd028a08dc59744158fc2378a11bc529082a2ecc81d83a3046e425a08dc1190236159c4fa80fd0ae215bc2a0862b01b22d1c76091471f7601d441a881d07ae0e2470f467b8f3e3232315c56713ea03f42b8856f0a82204c5218db70c56451c3eb8fbb1bd2207400583b117fe2c746dc86db1d821d6424e80c1169118ae2b389f51026290c08d83430a82046411f833f10b618ac33d850b1b3213fc3b08681210d19ee08d8119067e1c442b38b9b154221da315c5410ace27d408d8343102608fc5218119067e216c38880fd0c562e6c2858d9909fe1d8410586810cf518ae1c48a430c551d0652189f5130e1d044c748e38a16219e1c48b9a90b723e44e689b313d237a41d88bff1b3e11ec36d83d10b1a04c406588c69027046c2b389f501fa15c42b785410232197c3bd88ad124a26b44e389dd00ea2de431c847b047e142c19f898b13be2fec28b8dd71bc616344338b9b07120f341d688c30dea04cc09787290ebe0b9208dc0fd0232159c4fa811b0ade036442d83890ae215044098aab177e238c7dd8db7103a0f5c7604bbf8e66189c31486a31c922562555c0fd0ade15c403a88e380f6204e07e81190ace046c1ee856f0df20364409885b07120f042d988e30d022aac6e38dc913ad2aae4ce89df1e16262a42dc1190ade159c08d86f901fa03645cd88138a56366429384ff14fe124422bc67b04521d4208dc5670a82046c22b88130a163a7c6648b792169204e2b38b9b023615bc2b387b71026451c0f84813823203f43888aa10f26406412e8dcb1d8e19ea3a0c3b108f62de4285851d98662e6a22bc89d136226cc48a899513062cdc4b7412593ba262c40989768237046429484571eca1dc43ba8139023604942838dcb1d19115e294875d0ace27d407e85710ade150408c865f0ef613ac3c48b9b071214744f98dcb08ae18ac4d889ab1e3a286a315cdb715560f5c1aa445791da24944ce89ad138e277403a823f08ad14762ee886088af11ec31c8b79079a367c2c683ad02c21fac42d88710a3a1bd46d843d78c4e0ec45ff8db9163a0f346f280a101821d642248b4886ab37044bd411988ae18ac3d281190a3e140454080fd06aa03641eb8fcf195636fc443848d0e8203ec19b8065177b0bf41b243d78f4a147c28083d70f2e44645ec4b5989c638321aac457023218ac3d2851f0a0203f41aa88871f9e1e42521c6210c4e26c2315c11908ae147c28083f71d9a03f40a28d4718ae1e84315848d090e2f642cf83d700ca1b3c87e8bdb16b22efc5218bbd13b52efe4e88bbf1355315e7bf908f18ae) (ReplayFast.packedGroup 6 0xe841ce8f35050214042848d99052232ac1a88364822f021c01c805b0f46299407e80d90b3e045c6cc8527052207bc765873a822f021c01c805b0f4603f4583859f14ca036428085031836057c47d86ff022e3cd47124117891610c41e1875707de0a4c01e405b80b603f412c803907ba0e842858117010e016c07e825900720f7406c829b0dfe3f3c2848cab14b2309c7ff429b810e4164043805b01fa09641ca8079072a38ac566425980b6366429580fd0072036414d86c504b10a6e01c83dd01fa2c1c02d850b022d016e0438501115e03f47d880870a0200e406c83dd0b3e12ac25984cb014a445402d42818f463f3c5ec848503de1d3414886ca82bf00e43d180fd0912221c2958d990a4e0a440f7873a822f085c813811681b3191c06c40878ae215bc01c83dd01fa021c1c483a1072a057c47f892f1156350c017861b023a01d20afc0fd00da021e2b8856f007203f42cf8ef5010e451c3eb88ff005e450c43d881d106a047406c83ef0916019430f815e84b306a42f6415f8ade15c403a80fd160e358401c83dd125e15046a18ec105922c6c285815e823b1bfc323860e810f167c01c80fd010e04663628f70810f167c2b880fd160e060c2a0803907ba021c2858d99050a318c3d183351779021e2cf857101fa2c1c0c180390966021c3d1828b066a0d9c1538364810f12cc05280fd160e3bd401c83dd20c6016e1fb85051e1e345c4288fc10d1616f440b8f0b0ce225b412c893e807300e402d85670a3e03f46f68ecd1766283c7f9838900f201ec47f802f012e403a02dc08702320a6c01c80fd072a0e7402d811d05020e841c48fa2853701b407e41198ae215bc07e8087073a0e541d083890072046402d905301fa01b4043405b8a52016c7d5428181fa0e741d08039053630943848a0f16d20602124c63512c9060602b8a411c1618520a2d13b133904663848ac2822f303c4c8408781fa2c1c01c808703020a6c2948d990a16051408e91110492046409682810d9e0a7c4f983a7022d0a7e46f8078822f0a7c1ac85ff0bee00943b085bb14da27544548921022e27121acc9d113ba1a4c315429f93ae2b044ef42819b3243e403c424980fe44cc03d4181810e43ac01c4117928e25d41f18de2810f00e407e856f0ae2045c0c08d990a4e13fc24a8249160e0a048a388ff005e025c043428180721c4447542499b3214ac7c88cb51a721c448324181822e00e407e81811f62167c25990630822102449b844700ca3d1c043c5710ade03f4043807b11fe24bc8a1820f13f908de1918a32830300e407e8709158610441aa415f895612cc27280a51ac231845fe8cc5093a0ddc47983b502be281a08bc0390a523a3483184090b3e04e47d5403981fa00e428f856709c22a04280823717b2020424185af0b621e9408b8d47030108de07e8ff3007308dc01c80fd072a3f4403c8ab8846f00e423c824901fa08dc0a282812222366211bc2370c860d54504424984920a7c293850b08f2167c01c83590d9e3c441dd8ab886b31e443cc87b7066a0cdc39d83db00f90a7e01c82818a060a04443424988f2167c07e80390492142c293829f0d9e0d641ddc3f707ad0d661aa9006853f0d642cf87910f321edc19b83bb200d092623c8fbf0b3e03f458380390a02140c47d84b307ee306c3ca87990f6e1b3c14f82a30492401c1af89ef077209a41468cdd0c2e342c39589e307da275223cc0390a5214041fb8e8d014a03f477a88fb0dce2c1c3cc8fa90d9e0a8c78787790d0211e2282d13d133511e652891231a2d0f5e7df87611a150a06788814f0f31092603084050e710466004900a807303f401c83a10232142c6cc8529035244442f586510c861a043b083d713c9046607e8039074215046b584b313ee13942cf828120c60fdc11b91150c2e1944661811913b6252c4bc824912c50cfe4a78c6112f9046666183d7023227744bd833f12c9046608c8685186e32744c5907f12ee1d6451982df0ce10f5e4ef897d12ce0cfe2e18874850303f41d08fa884b30b7c51942378c8618da0c3c6d10b862caa08cc94912763f2449c40398ae215bc07e83c509d600e4367878918d604648a387d71a86002c43d862d119645647e58473012a293420e411981fa01b401c871513e62f6c11f80fd0f1231ac7df86cf0a823bd4583907b030e142c31587611f6a046476189e9139a275c4a790d70b120ed4686418781fa00e43c48c6b0e2a15c42cf8b07030609643c786cf0966418c1fb8937088e454c04382d506cd00e62b8856f0072142c2948187228e402a0c3c0390a523efc285818707123e7a0c3c0390a5208fc7df8d99042613fc285854101fa3bd4583818713e61d84315907b13ca3e144f488b9139a253c7bd86d1144e162423a8b750e5605940e78a28830f0d5456141198ec2417a01cc5710ade150407e83c50072451c3eb8c971a86002c43d881d003e31b4341862d0b7a174c1c484bf08ea0e4441b88410966418c1fb86710cd6327410286d5167e0edc260403981fa01b401c86c301fa3ec42b884ab0966167c8318183126e0464223808700f6101403282a3054a0a7c140902306be08da08cc0fd07ae31a415182a504aa096c016912f047a1014434403981fa00e4036c39500f500e607e806d1f6215c419f81871fda12cc01c906280db185c89789f28073)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc241891b00ea002480b84990c9a335443643f3a02e132c004802f00520fcc2478c6c8e8f00240178029202e31b4247864707e51d06004862d1d4e04ba39dc7a918b91ce624d8dba8dcf02fc51b85ff0bfa1b746934439886610e42da46cb8ac644ac3818be28d131a246ed465786021ad474b41299c8204a421c83831cea019231bc39b096639042f5462f923200e449a462b8a9a150c4bf803912e118962ab8b6c8c4715d401c85708c3f26644b989450582261a2f6ccbd13d9173e4b68ee512f916566ab8ca5203915e6660897c8aeb328c4f645719372270434589bc8adf25c418d89968acf32941594563a25629c220fc7610eca107c0838e3a8a9f25cc2a3897089ab1a5457b433d89aa0cf22a5c51121bd000e3ec8e4b1076000c1c845099c823c02135c345068e09ac7f745058122443a27fccd11a591216272848505b600ec54544898aea00e42bc448594b205cc0634483807202121cfd013073e2f0222ec9bf173e272a221cf3510660192205c45d08d216da19ec62317ad096624c88b282bb1e243c58158810f021c01c89ed13d22794369846713ae0efc7df88f909d6220c46584431ef619b45aa8781083a092c62440878816021c01c89eb067a14a4280815d00323e2c6504087881614a428083f700720964043897f12f244944ba42598a52140419e815d00320fdc01c84cb21320e242168fa10d023ef412c84cf1391096689389f0810f102c19e85290a02057400c808704b2307a223c54d19410966043840b067a14a4280815d0a5214041fb86d31106006462a408788160cf4294850102ba006401c88fd126a279c4ec89cf0c5a1a0c5a68fbd0712426474680a5010e0d348a783c509ca25442a782c901763314068858311961cc436b81d51e81021e01c89d913ce18b4205833d0a5214040ae80190912021a0aec0390f6a120c6e5909909c605744a689eb134222fc4bd415d87ee00e412c815d12fe25e4883912712e905766e590990996138c78783f7007205744f3902b088d120e2708ff31492365a223cdcb2132138c7e3415d888e0574369878111060c6c4cd415d807215f427588bd11fa24d44d289d91f7a0b0c3418389069a3fcc84c8e8d136a138c052838f12a233140ae81631e32350436b872a888f2d5401c89a51f7a0b0c1c48ff321323a344da84e3014a254405d85cf17f9102e223840b090612144f44495826604c415a44478a8200e42238483081612167d4839b0b2d120e2a080391fd2121424185410072320c81f89f30a8200e44f0897f09133b844e789d9126a23f445e8f871bca0ed41d98fbd1bf2308486b8a37106e2cfc26144858032102a241c48300723f6c4f544838a8217bc65085410072279c4ec8087807214a43df8389010e3a3222bc0ad12a1021e7c387bf097e273c23a83890d0625fc47e88bd17360f141c880ad106e264c4a880bb010d102e2a080390816354c4f6440b88ae102a23cc03107a5115e01c8f650f6a166c7f6444b9a963ff2205c5410072102c4f589a115da25ea205c40b0a8200e42238c6b0a8200e42ca83891f7a407c2258b550f09112e7de901f15da3522205c0390f6a102c63589e88817150401c840b088f27b45aa89e4881700e466d41938d5231c43a7412f8012002a082c12f020a064a1f6c68f0d221f621f1c00910f50f7e13687e087bb0d345f7872887b709dc0d9819306910f5e394840b1be90f26320860a878744244e343bb85b207d21bbc40f148a222c64580910c190d663d1905a86a30024802429f8fb22c943e0829f017e38e2185c6ff0f461e42153c2750d121caa14fc7e1144a02fc751429b8c7218ec4ac428582d22502124c28504922752142c63b1c350a0612c89d50c6626c2133c98712e60c3c4cc42598c5a33e20c2c54f0615057e01187f8824f1ccc4d681178c66274207ec47b075a1eec093858c81b3458c4c340879082130c2638b3f076e081436a844b0cdd01b6134826680b7290c4d6863913b900e607e803900b6159c3d0852c80b700e402d86f901fa0364036852b1b3229fc04387a304b1021e0368d990072016c37c90f900f203f401c805b0df203640368d990a5629fc08b850b010e0f741e44117890a103c22b406d810e01b407e803901b2016c79386f9141e140c7cc8deb00ea3ec460d81170f463cd454187971d823384186901a822f016c03680390df23e640438a0f01fa3ec46b08bb3005e31b41ee892f106a007c40e87d701b201cc167815f02d2325c1e48f0b1bbe360428b8f33145636f2043c0fd0072016c79381170a56021a08bc06d00b62ecc03d406d81fa00e406c805b0df215042b7857100da1e8c08b9147103a20d463681850a56366453f825985221d3a0c2c03901fa036408b86f91d8237ac03a8fb11ac20b246308bfd093612741da88f31466281c1918c96822f00e43d180fd1e4e1be41458335022e1d542958eb309660f7c257406d8ae215bc2a080fd0072036402d86f907ba01b48a38deb143a1f5c497807322863244636815f1ac202b4272818501c1057e8a18deb00ea0b3c5ba81690b1a11b41f78e4f07120e846a18dc70d021d7c6638269069501b602d803902be03f402d803901b201b407e84b32282418c897844682bf366427f8746822f29fc03282850e9d021e53f907c80b700e41ee80fd01b2021c02d87a3022e) (ReplayFast.packedGroup 6 0x19563d28ec48b2f372c2808d9b0912323c21d8f628b0302bc03245238e521cac2388c2f1ede221450144b999aa266a1fec0ad09c61d1a1f9c9a50072265a1f8c0910cfd0e5e16c803b0ca2069c70985e9072e28221f3c66309e90f8e01c83e30cf219dc649806317a50f8e01c86ad0d5e2f4c649867e86a336643b7432b8efe09443c141f185b62a720d8c4cf0b1104be626897e820b1c8c1a540758eea14e4654407396fa1e4c234879480b302bc09c400b8b02354469b4009801200bc0828ce1005201d40978f4f0362002c32a80591a862b0c7a986cf0c863eec00f889f065601cc5ad8bdd0d0207c2195c0090dce007e02c8d43005201d4004812f1e9e00bc7a986431f762b0c36781b10016195401c891b11fe025c1f1810519c20fcc41a881d003e1a141a88efd0ec6045421184711b563d14515826d140612642ac84c30182228a02cc12f1e9e00240d8800b0caa00e448d802f005201d447f809707c604146708835103a007c2de86830baa066c0cc8059125e2c6c40b81150e2e1f6468e875a80b304146708009005e00a403a88ff025e3d3c04b83e30362002c341859700e630243678058836304bc7a7802900ea1bfc02c413d8d1e1d82097c00910ae4254004802900ea1e643c0408580661202014c10519c206c47a78ec1058e00a40048835103a007c3ad901b0656225c72d8d630fc900a63ac810519c218a40d88f4f001220d440e8d63093a126c01485610972379a014c5ef0362002424c884b010a126c24e8f4f020a33846b18759005e20d4014881d16da1e0c097813d1f760f9c3eb83f1001a215a1f8c0090bde06c424c884b010a3d3c40e8835020a338431487591ac6127424d8783027a3eec3bf86ef003e1f9446987c107e213946b082d111ee228a1f8c02f00520fc4616838910da06646ba43e789c2394209ec62907622ffc2fe813d11a507c676887d683630024451800910ae0fcc01c891b020a338441a881d003e0b1c0db82b306420c8c52f8e5f10e900de0db82c70c5217e415b82b3027a17142ff81b1171602ec05f8903144a00dc6da411d89c235aa082c009020a00ac44f4105801204146a180030eba047432781f0823b3b040828d43034e0f9c004811d005223fc0fc82d9146635821f3c00300e600244494105800601cc004889300120f9c497800300e604147858856820b000c039811d07ce24bc0828f4f176e00240e6802f106a207447f869d1cb21a2c3498a2b07c6209c04b874100ea16ec1fe82f110ad0ff61a2827b17ca091c2fc4299846a0a621f3c0090055047600183e6820b000c039800907fa00243c081051d56002a082c00300e6148c49787810f0a01d43778aad023a002441a801f1d820b0c42b82f1068e0b9451981048a470024451811d0fae000c039877b05860c6c3c4807514c60f8c3c5812f0d4a1e043678523153e246a291c7a70a4602143bb874f05d639fa3c5c8b700e51e26001805916a201ca3c2c009005e23fc3248b090c1d04763bd80030a9a41a2001c00910ae000c3eb811d1e9e2c04760452d82721de20fdcd4f118e162208ec8ff0072246c00187d7001200bc0fd8075012e0474005852d0dcf165c44f452d8a1e0d4208ec293023a1e8c32486ff1ff107ee0fd8fbb000614b42428d608a5b3b0401c891b04b21f5a0fdc0391236000c74a87d6800707ec7a7852d00051956004802f11fe185c310861100e90f8652f862109322c741d88bc30ab21b9a001c009001600e448d849911fe3b040e683f3106a00a440e801f0b2e0b54497878904d21e140fc86170f1601d452f80030ca23eec58e83b11786156437385c50eb5000e03a8617125e00240058835103a21b41f0865520a62e0c48b87630e620f1421081150446000a3c5c009005e23fc04b864507c61fc44364785801200bc47f8197034e1e1443647898012165c49782d5005e00a447f8b7103e621b40cb8785922e2d3403a809707c514b60fd8f4f0072246c24c8a1d11fe3b043d2800900520a4c29686530c923eec03a83b105aa07cc3c28bf51ac11e1616a817f21f60aac06f452d85261e120fdc00903f61e3c44f447d8526194c60941fb8f120f143bd857d001200bc47f875d0f6e07ec3c5864b0c1e212c367877f0a8215842af847d0e321eb4296447d801221b40178835003e23fc3a087d300160f845c187290e56108c23e8dff142907ee0148dc50526194c0fd47b78f1219443db80751bda246c2ab877f16da1b3c5c0812e8f6f1e24004802f11fe29723c4c57d001200bc47f8fbb0f121e2c3c7892f0f6e15842af87f9104b191430847f9801200a447f87f910270b547b347f98686073400488a307c21d8c004886d00162e0c08a8633106a007c6298a030fc2206c412851b009e11dc6d747d38c923a923dbc0090efe1e663678ac28f1f00242cb478b8aae12641f98009005e20d440e801f11fe2a8c54f877f1cfa04f436782510c1e280c76086451bf621b23c4cfbb07e601d43c48c3d12351e267dd80750ef60fcc004802911fe02143c4812f052607ea3c4cd630762189c41a881d003e1b645b68c1500aa158437388a28f0b002401488ff03f70b540fd40e1815605ec070423b9e0a14cc11d8ea887e700241f9800b0996405c63684d71ac200247d880ad0a1614cc258892f07422e0c43647478a6612ba1f9c4cb0e8e)) (q (ReplayFast.packedGroup 6 0x192428c57d0a8621447c541f9845e07e222ec4e508b908c612b823088bb15f41a189b112f621b44f4845d0072217a22ec4cf0afa032449688b5137e11742a18d090a1e305c0608bfb0eca06c41138cd890db15f4436879f10bd21b6434898f160227aa434c0ad1dfe0b5c7808d311511218e163803721422fcc06087591cb6357c62287e490c3043408a81b090bf3e2c84489ea90bb006478648578a1e150c24c84cf17f61d940c28d0903620bcc66c4851807226fa425cdcb15423b1c33b48358eea14f4654435f85fe0d7a40ec1571481090641b883f0fce1f845128051048215242508d9c902702b473947f9938e356c4e747d782ce1632315c62b12e51f561b4836102923ab23dbd11312a10fee387871100110fe61fd83f88f573a745e4815700e612223ccc6a50cf11e3e24c89708f1712644e1478992b22c744b04785a0a212644dc4263866e0d9212ac26304aa1d3a3b8c795066e00223b7c17f0f5a0da23a3c28b066a0d9a32bc6571a5e28ea3a0c9630d16257a38cc5c70eb51c364d889af2182317a381c53314591bee188831305da3d0a366c2d91a751b0e07782e48d8302a46be4285850a2652358c2950ea1186630c830706122a4435846198f3a1862358c5371d5119d60c5819e8c331dcc3ba86c10a6d181e3608bea8ad715ac303460988d2122214bc36306d2095c14b46078ada002204cc0d301aa026405346058df61bf400446038c321b6c87487288b4f16ec2e081c08b3f19e433f84310825159e0d68b608a7f1304262854318f113fe5ee89a4801709dc31e8bcf0d02002a20ac553082912a644787630eca3db434f8ed6864f1bbc193878088a31eb445d43f18b8a3442014c337066a00a21c3c3b9072a0faa1bbcccb1e7d0d6e2658f591f390aee2f385e503520e8c032428d92a21b4c4a542878a6e16bc6278771086e1b1a11cc009038e43320d5c239035507e638483f1012d07ae59c89ea80a7014c4dc41df88622f4c0fc41c5802a22a20c1c60b03ca18520b8c1eb06d101f602b820e80f72544164897e80b325ec164894c80a718b44df402d937226f45a689be805720040b7401985aa00645048171005600b41cd843b1cba110c05682a503bd00b6015801902e2282416a8bc10d860a4c0168431087a0d5425980ad054a445a016c02b003205c45e086c30526397450482d51e6a110c03280ad034600fc1dc83550c1644d439a8376805700640b88a0905aa28bc0168bc1180200ac3638443047202b4029402b886210f41aa802a80a71b1c14681fd03ea00fc0e283b906aa182c88e87190072105a016c2d5073610ec60086c7088608e405681de80330b54324864500320e2421d802d00a630042218a4909523bfc55287ab09fd014e02c8052805b192c322843b074a19243618e611542014c30280ad007e083a00cc64b0032018c218843d096602b4152803f005600b41c3807980f201f403d8008805b191432486c305aa181c30181f3050e39a2015caa50f562e6a00cc6450c96192416a8f35005a1b0c60086c70056110c14680ad007e083c3038605070e0aec0c184170032453a0c1c08114720d7c1b087ab03050aee01c879f082e32b43c8402d9e6a192c16a868100a602bc056813900ca00fc146820f035a0714303802d11be0e1c206800906b60aec19b8c25092e32e41af437786d2052422842bb973605dc1af830d06ee25444bf80bb05750dde54f8c7912e22c644c2435b8a1614fc0bb849706be0c343b08df282e3014c15280af027202b416a8a0903be05c4032828d03fa00fc1dc835503f319d430541df88760e54032803f06b505c67678063086239a41c383550c1200fc0fc405386ee3b3c0298d8305aa34c480986cd0dee39a2029c37705aa34c4355813900a62a24156802b1d5e12cc1ca8381227e184438581df124e05c4095814f06bd0dde16a8d310ace0ddc2cf867b0272014c54482ad025607ac1af814f0681167e322864905aa34c42cf45678c8a192416a8d310e1a07142b3859fa05e1b3421d84b28acf34c43588a890c2a382c25943778c92192c322837700121c2c2b3802b081a32c22b3c2d51a6239a21bbc2d51a6205dc0b881730272110c817843b09d212d20c0c6f70ace273c1bb85a70d021a8c35286a714fe27b44c98f0b182e1d8c4d289c305d60a4c54182d506c2167c0b88a3903011b9e3b089ec8b4f0ddc4bf86490dee3b8c3a789a504d20b0c2d3870313d9169e37b864906ee1d3c147874d0cee10ac1dec3bd00c90dde32483771c5e06b44bf87a9134a0b0c5f0899287b30b044c943bd80be0c24544877886ef27b42b387b307b21aa453f86810c92273c37b85a70c161b9c60b89c306ee273c60b89c300120ef41c28d990e811b9e3248e2f035a1d1c4bf43d98c920a4c373856712fe1bdc3a883d9035a182c22c84910e8f12143ea895087b30a4c37b86490ea21b9c3e9845909220f6440946e78dee1a9c3a8842b0ced159e373897f0f5a269416186491c5e06b42b389928e8303ec2834703934a1c0c4bf46e78dee192430686e705260a3c37b87410d4a024433c474184d225fc4d282c313da1c0e66689928dcf192437b874f186a1d5424385a700121c0c35486f70cfe1b9c69247038dee19243a785a70d520832373cbd117a51ab638187010011198e38087a3179211848668f131489) (q (ReplayFast.packedGroup 6 0x7605e812d003a1d742bc85ef18fa1c7c3408081145a1eb4771874d141e054c34588f1125203d42ba834f06f62c3a07ac56d1485020605e801d18fa1a043ae84cf010215d401c87a3148615c43a685410a1e33f2040c75d01ea15c42be80e9017a020400e875d0af231f43408a0f05920a4c5048751090a2cb424884351b3503d6267875d0af2151c2878bfb1a9e100a05ec01d18fa1a043ae80f50aea02f454240f58f4627bc52040bd8eba15e43408c7d003a292451680bd124e15c205ec68118fa00745248039017a2a12074c75d0af22a141928a2d0bde0d3c2c840bd8eba15d45168b010af100763ae8c7d0d0203a405e8039003a15d407a8541065a1ab400f813f146d0cb619689290eba15e463e8649141e02f401c8575069e17bc38f812d0a3a0dee1928a84865b03d43ae857918fa192450780bd007215d41a78a550d160cb4096837b0abe11aa1bdc75d007215d4542832505ea3852196c0f50a821d7463e80e9017a00e42ba8681003a1ab41bd801e81eb1d742bc80bd007211442ba40bd817a31f43ae8647143a03a41a185790ae20cb422f85750dfe1e8c4fb8a85145a27d467180f488bf0cb43ae857908a32e9c542432d81d20cb4004812d0eba15c405e8c7d0c921d045078647143a15e452a85411e9215d42a3855b145a1eb40bb834f08d614543b282eb021a04441b283630e960b5c2db8a09099621e2196c75d0ae202f463e832d145a11442a085471e9215d2228c32d145a1d7463e8647143a13642b8850f1b1a0d0c2bc8a8501eb168c07a88570d1622c2201ca551886292a196cc7d0e0211043ae8571017a03a42bc8a550f5a27dc2ba840306561e0c196846b0a2a1d940838db288071d742ab857086f73e0c09fc4870806117c50a40bd861a31f432487410eba283c07485790bde1c7c542845111e224a405e82b3036604fc5878574827f274c34f830d14aa1d7401c83370ae2007c220910d05ea1b0a05ec9d30d3e22c4542830d0eba15e452a812d068200e42b880f100de0b9417482b3056a1d7c17a8191017a04fc27c84f706f60012228c75d0af22a141868a550b4215d401c83370ae2007c220845101e20ad417282e9027e1d7c33384f888a31a2c49088a911d21a4468982b3036606bc2288ce905ea0b922d0c30d0ef60d040968e15155a0d3c17a845081d31d7463e8649141e15e42f78a550e3e08fc074830d066a15d45568a85112e11ac02182f51c2a14722c8caad0f06295463e871f0aa611ac0218ddf14ba1472074c75d0b2203a42ba459198fa0a2c3238a1d0eba1a0401c87a31e9240c42b8854108da16442d0848d0e91164651684d90b212a164c68a5d8d16262228ec8f1161d03a63ae8c7d0c92283c145823f0c8e28743a0857914aa1a0428e8bf901d2123452e846b0abe2e9c3bf86e91319297663e851d0f5a134c081806505fa27f41b282d702b6282405d8d7a94ab1a7434789d2949b095c0044a4b865611aa406c6ad00ae183a08bc733022d1f7e3d1906e8ceb1d3c62c871c87db274434589da81eb274c34889211152143c2668b9f093206c40988dd90eca13dc3fd87df1ad203d406182f110ad054e3408c7d149212343d68ee30e9e09a4148806513a62484454810307da203463e848f143a010424681770f5a19d450482d71e6a02a40a983628ceb1d0431f875d141e274c34880330bc619d40ed4a498f5a1ab473d8a4094870cdc7a44a418d5a007c145874e8a3b134c51b8a2d17f6341c28e8d4f148128b651689c48a3b28dc26984290a161dfc1e2851914822ad437483ad13a618cc28e4a4186561e0c3ae846b065a15e2235c45113a61a7c88644518d221a2c88544038f5a121c23585651c42100c2284a378a9a28da50ac7ad20aa3884228c065201a1142507ca15141e1d0251bcf83145b1a2c4e44a278d161a7c49487e313b5288e2b08f2a943b26bc34589aa942b259c507c2c70af128364e69001173d28264a5868b128d27f63d68f3506c60d840be829100c927de2b5879693df1e8c37f874d08b60c2a49cc6ff0c821e8c497cb9504aa071a493c547174d164e2c984ab07aa3f52131c17704c5246e818856a8f87161c2c484250f851dae36d8721206e1daa465cf6d119512a671884a891ff31040b748fb8c8a120a47cc6ed14e523de32482931dc61d443d68b2c91d7157478b48e382fe1eb40f848df975a182a284c8350a12313a435ce9b0a9a376445f87e08be717cc15b45398932420229bc65317bd08b601c89850932263430c87f1131101d637c8aef0a7214dc11680748d7b14a47d0886a88d3357c1ee40038526123c329847d0eae1a9435a86bd1476292c228817d08d229dc1b28265000523563198c7e9197343c3f1c88f1eda1f8a45fc31f17ed0c76370831d0f0122ee60e898e916f18cc6c348b38aa631042c4481990320702457ccb505751f363e685cb0cd922ae0bb85b49147006472443db89c6359c03c42cb939a11ec4f442bf857e0f6a0dccec3037109ae165826a87c3134c1f046038b76180a44fc62d119507e638481f8912718a45d0488b89b22b5a443c7090ced22164a789671b4626ca1afc2d506bd12d60558535074212d2441c9c10a86273243dd07f2136130c58e80bb128121de2a389ba84630da4118836290db00e4357887f08220e6c1a8485f887a0d8c1b08123046a) (ReplayFast.packedGroup 6 0x43408880d48e0314a43bc46dd937e151c4e546c3929a2684160897a8ceb3abc0418eba8ccf448403c451d815a147232cc80502d918f633c867d08c6104a31bc9eb0fda273a311c0b9016a2812300c63d09fd17ee5448e41046a1f522fcc25912dd16de4cb850f134516c677089e08b4325cc4e78d59141516462e68cbb0c3606044f04579953e27aa2bac2d718dd14be47587e1113638a228ec3eb0961114622882ac89531ca4398821d048e28a21f9c5430a9a0fca235c5550ab21f9222fc40109e9114631b807887570dec1d58a91089b02bc201c4b307d70e6c03c43ab87563f747fb43ab9fba12ca1bdc53d15122a440d4820780f207c61cd85ea82ab1b74845415382ee002209fc9af1296395c4bc40e98932156405c84c2803b1d7400e8206817b0b64409401d8136429c0748a1d03e200745ed8c7d0eba02f430b84830ca62ed42b8874111d63a441bd40bd81d2287463e813f145a123c04d90a703e200745ed86810eba02f43a08a0f1caa054c5da837b063e31043c083490d9e3a0a0a9c01d017a39543ae8a0f01d2287463e813f145a123c04d90a703e22f6c34082f90eca142c28a810f09c215c41a582690ea21b3c3bf85f70a820e9c2808fcf07d502f60a980bc827f07c404d90a71576295415c8f2d212211aa05ec1f10136429c55d801d17b62bfc52a80bd0c36274c4908f950d22298c5d58bbb063e04fc592846b18161f9c226852f0c0104fe0748a1d18fa026c8538a5515fe07c405e861b13a61a44474892115762eac8528a2d091e15043ae82f90eca142c28a84e10b6215c4540813f0ce502f60e681f1003a2f6c5da815503e2026c8538abb15fe295463e871f21da2edc72c8a2b08d6209c62080bc82ab026c7e641538136429c3ae82c30af104fe0748a1d18fa00ec05682d903463cf2074c0e9003a420208bc5fd049e17da074c3c5003a1d7408b809b214e07c45ed8aff18fa1c7c26983b10932126c24e857100723d547618a130bfa15d4127887311f222fc34f886b11a61f8c3f2848105f21f443b28035059e232a04dc01d17b61d7409f809b02a611540f8875d01d228b400e8a550aea21cc7b6855308d6377c5424153803a2f6c0f881550e66284c50e409b82a607c40aa87330eba287400e8bdb0aea23e40f881550e661d740748a2d143a13645fd8575013600745ed8ec315fe289c0f88155143a0cb67d28782840f15d400e8bdb027d026e4e98691124207c400e8bdb15fe295447c8f950bf6208c5d58a63178a09341d58c0b0136377c103415582a61d742ba83c501d228b40f8801d17b62bfc52a8c7d0e3e133c51b815517f62ed41958b2919c611ac7ca8c410d3e2e3c2c6415581d21d740a98575146e07c430d882e82a700745ed875d027f00e4676857081d331f4340813f02a6123c48d868118fa1eb40a9848f0eba0fb4074803d027e15042ba877f0d9e3edc710828b199613842dc8fc302fa007c0328465190d054e09f80e9141231f450e84df02a60554149813f0a8228740748a0909be1d740a985750f060c343bf86cf02aa31f4340832d1f6d054e2a081f10eba00e45e58570827f31f43d681f1003a2f6c340815308062874399813f010200a45898796827f07c420187330eba03a45048a1d18fa09a41498741141e00cc09f81da8807054c63e87ad0d02123c20182910449100e53287ad010200240bb8b8704c50fb63d6829307d9054e63e87ad068607c400e8bdb0d021d742ba81530e8239547618bb502aa28742478451052238843ab86cf09061dfc3c085f916d615c420181b506f6010c28a8ddd1061114663e815302aa28743d6822488071a040a0855d0f0215c436784830e990dee00e8bdb03e23b0c57f8a5508d6289c7b489d2844b332c7694155803a39543ae8a0f17b615d40f88bb50e8203a45048c7d0f5a295434083c509be00cc32c815504d20a4414585e303b606d41128b130e990896112846d091a121c69b806500121744081812d2215055600e8bdb0eba07c463e87ad0d021d3c3678b6b0af1054e63e87ad0d020a4c0a9817702fa05541f6837b14390fb62478b3286f70c3463e82930eba15d40748681078a00fc3c086cf1f6e1234243807d80fa01920aacc7d02aa0cb6246868c83e300741f6415598fa0a4c3ae85750f5a00743408fb70eae1b3c2418c4d0ae1054e63e87ad15be0c3463e875d0aea1eb400e8aff0d021e0c3c086cf1f2a3b8c345848311e224a44ed85710aba12a41758a8281d331f43d6817f01d2311c0a98b590522142c0aa81f1164643ea0f8c01d18fa1a0432c87650e9e19d4175826506c9055663e87ad01d22d642718b3b090e142c0a9829114ca007c591826281d305fc63e87ad003a1a040aa856b05160cd40f880e882ab1a0463e801d0f5a05fc2a084e30eba15d4196877f0d9e05542dc8e211995055627187ad091a123c243865900821d3c148828b00ca007c0aa80e0865b1d742ba8c7d0f5a05fc2a08aa703e1054e6658b58827f06dc2bc40e9a0621c1c24786590e9d020624387de803b1d742bc801d214e2a14187801d01021d742bc90a701d22a141618aff14aa43b472c8a2b1006409c3af87c9068e02ec66740f58ad61e42074c2c3176d02f613d834881031d742bc801d214e15f4161902701d2143c311401d8eba31f400e86ff0aea15e43678a0b1509)))) (q (q (ReplayFast.packedGroup 6 0x1a8c69a81971aaa18fc7b8891488570234047863b0856065c60885e683370ef4498808d011e18d40cd808d12220b34044863507a616422bac6cf1c0510ae31d8d54877b10ac49083d3212e181c35585e520d610b41de442b8a8a10ac496863107a60234044808f0e62380c0ed86810d9e15d40d686770ef2183c217852917a510ae1e981cd0c6a10ac3d48911059a0f4c04680890b23076c0d68e2e88571bdc35286790cee1d3c3a6819304a610ac14a8a110e750f4e2a2890907a6185c0e6808d0112076c0d685910b4a16c432e8079121a0ee404b84b7126916c630b8089011e1bdc32386151b2224522d2c4cb00f2134c48a8597872a12c22c9c7311259164605280890116164406a857e8b23135c2bfc0ad120115d604582eb0602041448843d38c86245432086170a8a134c496808d0112023c6aa83d3032e0e2460885ea8a8b0b1c48442799bfe09e21efc5910c5a27aa1eec72b07ba0f7a27fc1770b4a18147db44a985ae1dba22bc4570a2a144c3ee44578eca1d8417c869d0fb90f360328ccb15610ebe5d98078872717cc5fa438d8d8a1ae4859437389c2394a1b8c51f16b1007e3d28933003d0d463d28709049d007e3d2824f092e1c3c00f42978b32164a137c62716f502063d0879700520204243829106ae332c2da424f8f261e4419a856a83db44b440e419b9c3224b20b8c6491dc505ae045808f187d059601c88e082770dc41b9413592fe0b1c4b440db88e615142c340b3800a021c340824106021de438089c30a16273c668878b173e06c4058815b21b213942ba408793d617340028241139e28640cb80b30206036c18080f912a205942c48cd10a52021a07cc2d716ad036e08185cd0a1614444e180878eba0c042968086816727ac3168a190ba609041a189cf126a22f447e80db009e109c1c684211a6611d42c78731069a04d412388c70fca01c4414827903320b440e787c112fe02cc15b40db93d618b450c85d3000a09044e780db06d601e206dc97f0c5a24d445e88fd01b60af416a82d712d225440cd890b0fb202cc41d82b70722073c3dd40db832e0c044bf862d068624d445e88fd055a029405680db12a21f6441d839108f612a448580b31b45036e1808197042608740cd8a890e5625a43bc801905aa16c415680af0a5900164f689eb000a1a4c31680db01f20ebc2e940f9939e036c4f689eb000a1a4c60b89c30b9a16ec2de8b8313c2279c28585971735036e4f689eb000a1a4c4e78241182e18b449a88bd11fa0f147c380db0eb217042dd85bf17061d8c28585190a2e3ec44a8816b0bb630341c48837107e12cc3fd8e7700a2029405a82f30146130c09d80f882d7088c7258b251216210405a90d10989036e1e286930c5a0d0c49a88bd11fa2d2c2e98389160e25445c187630a16146428b822309662c943ec80db014a20ec168819907222cfc25f8ea1069a15fc3f0826d0e61036e28b87d9095220ec2bf884e800b27ac4ec80db02d61a0456383cd1b8627842f689c313da273c45e8cd10f163e1c5fd84f70d361a1434c8ced0b8a171c6b4800482d7036c4f589d904821ebc1f589cf136a11ec26c863913b227b434d86990d0224d445e816b0a1617b428c87d90bca12cc41d88fb072625a4019845682d7273c4da847b09b218e44f68343126a22f45bc858f02b604d43b282eb021a1f643e5883b100e05ac4ec88bd072617942f5803312d207b40b840db8dce27641f585ed01b626d41e685e510da093c03189d907d617b4218835081bb366c244850081b727641f5850b0bda12ac26584b313da273c28b85190f5e09041a189eb126a22f431c847b0f7618dc123826f00c61d8c175821f14521f640e6883b072600cc4a880dd01b60a5a137c9eb0c7227b44ec850b09561eec23d84b30a2e1464137886d0b6601e2137c269099627ac31c89d913da24d445e824f11f61d8c4b482eb043e1f6441d83930066254406e80db06d1093e2f291110d9109061208601049e09044f58f87136a09bc4d243cd8c86120a137c9ed0d26276434d86990d02273c49a88bd11fa0e846e18a99158e17ac4f089690c2e120c0cb82cd04ee270c2f6876505f2075c3b581b51c8e11cc6d485490f85093e12089ed13d6273c13789d90e961a047f0824f21e617b4399424f8d02273c26c863908f626940cb81a7035225a4166827709fe002c0eb86cf049e25440d683cd13da1a6c3428699139e136449a88bd11fa270c2f68b790ed615242a28eda879b02b41e286771b32103c2598fd5071217741e6860f076227823a5c2410c0327b44d28f0b132509be4e784d9048227ac31c89ed078a269423d86930c6e33cc3dd826f04ea0ebc34986390f7e0f342e98a1b0bb6114c2e086f5033a20444384241939e09044da89eb0f6a1804635850913ce1e2c3f84601934a2764579874b0eee3b841bd84b3015e18045488b9312d11dde4ec847b09b23ce400589510bb30dec2ec474b86f60e8c42942418f6a09044ec83b787420dec25980af15222a6c3bb424199b626943da85091f0e17347de89e713d618b44e183c5139e1d0412085ef19a22ea423a84bf054f0edc68183908483279c2de89eb0d0624d445e88fd13c216c464f8a97048634cc52382a70e560dbc04a87b904811d262e0875a8e8311cc36a889e8e6733445bc40058b0e11cc00284f48223) (q (ReplayFast.packedGroup 6 0x11c033806900d6010c044910b011618b449687a7013a2414319891500060c12045c08b125a05ac022804700ce01a403580430112442c04d81ad121202344618f730d9e0b6c488890d01ce0acc49a830d20b90236045892d02d6026c0d68909011a0b34488408d813606b4484816b121a039c1598935061a1e8c546408b808a011c033806900d6010c044910b011a023c2d887310d9e1a0c34989291262022c49a83af12220c0c2bf408b813606b4484816b0116061e18682b281171e4c3ce857e8113026c035806900ce011c021804503de24b4044808b118618840c389291c061b3c57a8678830f07bc496806700d201140358043008e022c4618621030e026a045c09d120a3c34044c681013a241416d891105aa022404585c51229022e04e8905034e15d4228408983de24b404e8905011a023c39880890c7210aa044c1ef125a05ac04e8905011a0224045808f0e6218e43108915124a0354052839e859b2f8448642558c4228d20f7c90902d60234166891103de1ad4849893083df0b34488857f013a2414327809b02d6023404581ef126a19a412a41ef859a07ba12ac7a104aa0e344fb42cd8afe0274482864f01361eb42a28935059a3b8c12a838d8dfe072a166c09d120a15fc3d68545126a098c48a838d09a60b322a2c57f013a241432787ad05262b142a289310b1e1a04362817d0ec60bac830459196fe1d8a2c7c7ad013a24144848ee30d9e282c48645458d6a28443814531890e316c2d740a78a62389a04dc09b122a134c04e8905011201ac0348067008e010c0478045014e442c3198db707a20e9c3088649125a16c43678614814f026c48a84d30a8a247404e89050112023c05389010b1e0f443138639124a24b47ae8b8d0d9e24d43c083af061a16422c7c09d120a0e9c1d88825124903d61bd8402813715fc07a892d0b1e1b3c2d8892101362494046808f0e5a164a2d8c62d1c05164e04e8f0d1209163e04e890501362494325860c83df0ebc48840f5813a241404d892501ea24d41d781ef122103d6247864b0f421bfc5ef80f484c7194c2478bdf0ad611f41f682930e0a00240bb82631c8216d204dc09b06090ebe484816b063643b21b2c90902d60234849430592220b6e48485b3061e243204dc09b121907be0f7890109ae0b320f7c29305b5026e484809d120a022c04781ef12620c14496865301361eb43d1891d126a133c2c683250a8e163c2a08a631232142c1d78928813702744828293121201ac0348067008e010c02282d514fa07d488581970c36293c340809b1dc61b3c37c8a0b12690c1604e8905011a023c31087310d021a4c54c892083df164c0f78a11060a0d922c9c7a90f3e24b42d8893486cb02744828a3d06ca24b43298293147644021b2c08d011e18843988e030d021b3c3688677125107be04e8905011a023c2ec89350f3e1dcc34085930f3e194c1498ab303de00a41b245d992120c9453d8a2f1259171632881a718c9000e1f680030d76284216dc2db125516c6046808f0b6116ce0b590ec8b631b64310872e8b2724b431087308b23238c48840a7921205ac05342cd921205ac044808b059a24022bfc91d0a8b133c67185430a9a18ba0b5c545123a133c2a2891d0116023c2c6816b0a8618ba0b5c16b0a8b0af404e89050a8a242416482c3120224440bf857f05261eb447184a9061a3cd42468591126a164c55785b48b2710f45d787808b2312343d68747066e15ac00485b5087a1f7a2bfc09d120a1214496857f126a245431c808d011e164449088cf12621cc4342892906a236da2c8c08d011e16cc39889310d060c0c494457f813a24142428915125a18e4035806900ce011c02180450afe1b4c36c8929124a0c0c00c89311e1a16cc885457f813a241424289150c72380a2a2c54512220b0c4844545813a241426b84d308572404242891483b7142c267858e813b15140338069008a01ac0218047013a230c314808d0112076c0db8908813b24244868545011a022c04e842b1221066e1cd85d8813b027416b859112122434022806b008e01a40218067033644340e6857f12620c042c9830d064a24d477f879f10be1dca2bfc591013a066c2a2804500d6011c034804300ce44342bf8d55125a065c2e28d35221616c440b45c58d021d8c2d8c2eb16ad164e046808f060216c43b986810cae164a2d8c79f0f5224d462f892c88570c3c1a4409d808a01ac02380690086019c0cd910d013a24b4215857f126110ae04e890100f207342e284df0b6210aa2e2c9090a8a029a2d8c90109960d6c2d8865d0b4b0e5425540a78112022c166409d9202164403c836b03361514022806b008e01a40218067221a0734460808d011222046aa81db031617143208647221624542de84df0eb6169404e87c5014d171648480890116199c48a84df059916460e686170b2116c626e8533123905ae0b5891c8aff0234047863b0afd1696044808b05a203522bfc6850e6115d626f857e87a7142c1dec01d0ec1066e1de8931039a0f4c0cd85a50112023c2d885c50aea0e9c1e8842a8aeb34943058575125917162658667122a010426f890105ae05fc5c245b3811a023c70c45b1923a133c48e907b1b1a1504285850f075e24622d2c3d3039a164631f842b8cce2452166c0bb01a5066e1e98911059a066c490842b125a) (ReplayFast.packedGroup 6 0x2bc066808f0d9a0b5c0bc80ab00f2053425980df070607a41af8a39029e037408040cd815e0cba059c3010c7a19ec1818a2f0e021de4544837b016608ac10581cb01f200fc107828321621b0406642839912273c4da89eb12a2276404389690dfa11ec2e88e2281670c043bc837b0a762a24380867b060628bc03c86790cfa1b3c819838308c6002414182a50962132c668877f0166038a36ec9a910b6271a360cd230d821b7237ec9b513c225444b4897f036e2c7a31eca2f0c2e18f414046c18db221da35ec30100321de231ec67b06061aac84b85e507460e6c50886bd0c7a364c1158a8885b3072c57a86fd0cf102f66e389c6804f31dc265802713e900ee01d82d90d8202f2411c36510511fde3fb83ae903b18043ad46df8dbe0f3a409c74b05b52046617873a8b572f240f68e9c8b53020c03f8488837f0ebc53781be846316a42d58230900b0344015c0d3073e042c01544d190720f3a266c4d110f613344a044d189a221ea3b6c0ad15121db43f147eb81d20e7a358c0830e0a1ac23f2c5eb1a7a17a23f1c2d91065037629480dc8d7714ec35d839d21cd1f8605682d9034e11420a3c0af028e01923eecba913991f6e83585ea8fb319346b647d18c72222c3e887ba815702ac09547d584b225d2167c0e9059e05a439983490df60d2a3e8c1610e651f2e10182050c451f1e26b89488f8b135c4a347c384461f0608a858e8f5f0ee465745dd8d221a3c16d40f782ce058407b82da89ef0b1c01b85dd188a0eba20fc9bb163a269a1eec4f709ea2e9c20f4021873e0b6a001c02100060f7222bc00308ad1ea60018e328f33000c66c446b8042000c235478b80063de2311c0210006188a297c021000614ba0aac021000605521fcc00300420fe23bbc021000620c23b7c00300421f8a37dc0210df5135600184d4882b008400184148a47000c0108522806f0084001803687c3000c01083e08ed7000c0108eda84d70084001826a883f000c20f40858042000c042475d8006392a14fc02100060a7a15fc00300420afa07ec003004203f219ec00306791d360018f7682bf000c0af474b80422cfa3a3c021000643820dcc00303711cee0018a288e6700840018d408e5b000c0108c948e1f000c0108f208e07008442444818006008424046e78006008458746c9800600847b746698042000c6744665804239da32bc0210006226a328c003166d18de0018021164118c60018d2a8c5f000c71d4607800600845a04601804234722f6c0031db1086e010821a8bbb008472d45d98006378a2d9c003120516c60018c0a8b2f00846ae45938042000c6c4459180060084677458f800635ca2bfc021000619922bac021118d153e0108da88a8b00846c244838042000c6bb442b80421f1a0a1c0210285102e01087c087e7008451243cf8042000c50143af8042000c3f2439f800600843f0438d8042000c3f543778042000c3ed40718042000c038437180061f2a1b2c0030fb90146001805086c7000c3ec4305800628aa16dc00316490b3600188d2844b000c50341fb87e626620f7d1551a2a257a0bac0030042134c1d8886282d71be43cc41659d2a26ca059c9eb139e276404385bb0d0202cc7d58ef91369038e84289e0810f27844ec85bb010d03363bf80cd0a9e282c4c340cd8efe2f142a78a0b1309031e3d18746811f0c042968d931a5d0236010832b17f607ea033c2e305d2041c09b402382fe0b5c033824f01c6102c1518022804b01e4272802481171a0460b4067892e031a013c079004b02b42cb40238f4a125c1b48a4d06c5008604788d90042008c46882c70592233424288c88043019c4768021011e236400c88cd00460b1c4684023804a008c15b88d0804323740108023004e0234045863911ca134c1e784c507121264470851f019a138c46484b3014a034416488d0819b022c472851f0116239431c8021004e12ac85f83891192137c1e7408d91ea023c46c88dd02ca023447287ad11d218cc0108023004e134c1e883cf098a131c236838909321504470851f09660dc42da80a51192056c066408d89b202320b2c06711da039632080d787d6179204ec6390fd9026e1928a9e811f2344161802500460ada045c639011502360118027098e2e7c2a6816511f9022e1e284d919cd02260d382d50526193c0fe81f500d238142e29039007e035c56c40698c9e069c17f874480cf022c47e80670112238424c8023004e1884313861b11ea2374474808d00d21ae42648ba90a820894472408d804e1e845d488e480d3019c30d88e90c52233431388dd011223840348d6d0742069424c80271bee2ea426588e518e60dda045c08911c2126401180270aae1322033c06709a623742658069004a009c55f8c2d11d1019e03380898046009c01c88fd0112239426788428113022c04488dc8117009401180270c4e17f43ac8bc2811300940138ded17d223a2034c617004a009c044806909ae232426988dd09960e844fd4089957e23a2035c0ad14b200ec16c8175018e0392034c5ef0906019e47084991bed011e3238a7104ae2a32022c67f03be19e2021c6931389000e2bf8045008e019c034806b00860224885808b0c5a24b430d89250c66245404e8905000624c4046891105261eb4131847d07da24d436786ad0d0205dc2c8408d80060d944984003808a))) (q (ReplayFast.packedGroup 6 0x3c240b48b750a1614442868bf10b1a1ccc167834906960bac3bc868103721b5c125911b0f9a19ba0dcc071066505ae3ad89790b7a0edc4ba40dd81ba25cc01c89710c561e3c040415f8072002c4bc84cb01861e3c08b815f0eb600e43c786cf0f4216f42e1897512ee190430583a7066213020afc1171e0e045c005897912de030c13789770dfe1e84127897d0f421bfc546837d0f22055c19c87630b3244e208bc0390186138c49d896f001625e44b884cb12f6045c84e80e902bd058e6af86d7079d057e4be8c37007225c458885150a26057c1be87a50b9d057e342863911221b3c38987150e523d140048471092e1ccc4b6411792de00e4061878f09c6002c4bc8ed11e0a14cc34082eb0f3a2a943ce8639127600e44b884cb112225b47848ae301d225dc5bb81170e521a1c23684710e66040c0b18e67068e16d418681319d7215aa08bc79d11221b3c6af87910f261504186896b098636e43e582e2818713a400589790996032431580390f1e25cc4b78971173e2ea484d83a7075a030c4bd86ff079225d45dc80dd9e0e25f2061cd09112218e423d8d9f111604c4061809f0fe213f44ba83f719e201e2061c0c302be1fd436b82210609022e3cf88688103143c60b83e719d9002e265800b12a6020427184e512e618ac028c96f007225c4684805112fa19ec4b6878f11222ea484d83a70e1241dc30586170c9225ec5e38d9f01fa142c34087791aca19e2028c0390f1e25bc32f89711122143c684858708de02e42878c170eca089c43087a900a2213467685bf08bd0206040808b09d102e62878b788117020405c89770016254c265862b00721e3c4b9893b12e222445cf8ba901d2297c2a580b50766045c33d896d1e1205a40d88d950a16022c4ba816b0ef22cc417580dd12f505ae2dd861b11221a043528a4f12f62cf40dc408b81162a6208bc973175218ac1e2897d02d6305c4ba8681153102e604089730016254c01c89710e1202e432588de817313a4040c00b12a613844b780810c72189c4bd81d912ed0206005808112a602e44bb8709022e166c61281e10c8a0f8c30541e1822e1e744be800b12a607644bd896d12ea3d7c4b541179d3a2f242b581171f71076632487a10b55045e4b6868112d6032c785897c81971e742998e3c817302e42b3897c817313844b783b11276132c005808100721e3c4b88bc301721c6452f804512ea002c4a981a71dce01e43b1839b1871020633d801f12f901162dd8abf022e06fa005c4cb039a01144ba800b0df21a8c33c8f71039625bc31f8b9512ee0ec4065893b09d200cc3d083d103c211b42a080811ec1032e022897500161be40e686a30cf2072c5ca89771ee225bc01c897109c61c8a005c04512ea073401c8971099622444bd863b019625bc0ec86810d5632d44be81030ec2305c289897309c624ec661878f006603a4136835112da002c5ad8dd30d8109b6074896f006618ec0e6889112ee0ec452f8bc3162a0f4405a83890fca065c58f85e3059a1c9402a41d9807225c4022897512f6032c4b7863b039a132c0ec84e3127609b44bb865b076229a42f2426d92de25ec0e6803906a21c24443896d0cf22ba40e581970c2a17ac1d18bd283b300e44b8804512ea25ec06584cb12e6073431580390f1e25c45d4909b074e1c243178614819718ec0e684cb112213941d084e11276330c4b9862b01d22e7c5d4854b016a022c6e185eb12ee065c52f83b3059a075c0ec826d04e6032c2a7858c81171a043558c1712f901162658891011625ec29f867b12da011427284e1127625cc3158d0102d23bac2c686fb12d50116045897b039a14fc2e6803912e225bc32e804512ee1c843408ed10e473a544b947218cf625b413b86350f7625cc2b3c79d0a11011601c870918d2072c022453f811625ec31a85cd039a00e44b884cb112225f45c186930a1e25cc27184e11276330c4b7878f0066287c29f897706a21c244b6856718d114fe52f8bc304861c64311437d849e173a045c03912e2132c3c7808b078a1394270893b12e618ac5cf853f016a3c1c0b5c973112225f428784f506fa33b2045c0390f1e1be40e6897109961c8449d84e312e618ac5d4909b074e025c0e5816b0cf2022c4be472192de1c7c31a803912e2132c06484e90afa1e8407481e10a8215545e489770b760ec408b808483c31e8401c878f213613041a88e9d17920e9c0ab807303c118be0e586788a8b2fec2c387610eca1514212862e8e0b190437f892e862f256c01c8968837b06f418b82b286330c6424a834682671c8c0aa834502660d2a380cdfd1b4501f6243848d0f5a1a3479a8a83029205f403e46fd85f242f2256c30509591b0639084490ec60e7c17b82da8c7b0b4469f45e99286174643e89848857069c1f585e88363150c0d843f58f420a2c39b89f6866f0cd419b83f5001205f41ab84870fbe1b1453f8bdb007233b44dd43f5866a0cdc00484870e0a00e44dd856b0f4216d466585351c421b1453f8538834b01c4414403d8c9a0e84270848f07060fd40d2803c870713846658d6a815302a43a2413d8a2e04f2141c947219225d2107d11d1c7d07a633c8b170ea5072e12d81c6829b21444e541398d0a3274277876081bb1ccc1a540cd88562062059c3f10e9902ae4d082c312f5023e64683030cf60c0405987690272) (q (ReplayFast.packedGroup 6 0xaf416a895b130a08dc0cc849b093a0a2c15a418f92e200d44db818f1382261458089c306f63bfa0c7c5cd006a009c4db88a1048e04f40c781cd130a377c131873906ca203c0d0819f0b9608140ca81bb10ba26ea0cfcddf04c60b6c3a582ce831f091c4ad818f134e009463c82b703c206dc4dd418f92b6063c0cf8287006a009c4db8247027a228439c8985059f06146ef8263053d0a1e01a89b7027a22843a589851bbe098c16d419f835e172c0ca82051309063e01a8027032e067c0c782871309067e18d85cd11420b3c0cf874b10110c6e3488b04859f065c01a89b7048e04f4450873914ce26ec16786810d0a34d44df42cf830a1d843b1851904460a7a143c035136e2c044e1873912b6091c45088750eb626ec24e828705d603e44a18c79146600cc15b8847035e0a2e0a186c8850f1d8c61b8681127226fa131c6911ba102a630b89a7007e18fc319895b13720b541498b7280d3185c01289a70c7e18cc4ad89b900d238140d380a8847726ec11d8621137d08ee4dd861b0c520f9c4dc42378fe226f210dc035155226da0f3c693046e1d8a0e8c4a70edd07261928247006a26dc4508ba70aa615441a784150dcd032e00e8f0a806b079c4e18035043607244df8263130a07444e08e1d1da208ec782879d01961b1c1848287086e138c73385b484c707244df81e7138618644e081d1130907264c2826315f6270410d89970afa22841788a9503920c3c4b842638436117c4cb41e783ce25c20dfc6d91cda0ec450985ff0b8e06fa130c3b1073e3914240425789be21e211fc0330131079e0f3821b132e22841be89c107fa17a20f3c9bf047e2bec4e041c98392079a11fc21b132e0c6c161857d1142261411f82f11b16079e5db81e70b1d08fe10d899706661d920b6c7630f821d82036c38700f101ae27085a500f100d601a806d138500d610d899712e20b0c0b6856b006a0d6457d89c1130a0c3c03541d184360b3c4cb416d8436265c4b882c3137e22840b689c10c6226120b6c06d138600d41ac879d0f2501b610d89970a822b944c2406b85e22f8466682e3035a01b201ac21b132e00d44df8971130a0edc4e082c107fa250a023c4e700d500d6145830d04c61e344b88035134e123c29b804712b6406c4dd403586b20a2c131878d04c226e44c289710436265c1618257047e0c342a088a1078a18cc2698be105821f246dc80c1017e00d40b6895b0c9226ec20f861d07621d340dd874b0892363a0b6c21b132e0b0c4c287c9017e03041608be10afa22840d783f310022bec4e082f1176e05b41a340359b721d3c3aa868108da0ce41f9840b0f9e0ebc1d684c107a21d6401a81d10ba9098610d899712e226141308257172a26ec46b895b0c9e1d3c34086b51e1627021acc6cf0436265c2be88a11846270c2b587070e2a1c444df89bb137a18841ac89c10d0a2b8c1eb4359937e086c4cb86191372261431085c3114225c42fb889f088a0ecc396428b8ad6098e5c889c284ab14fc4b8421b84aa26fc3d6821b048e11c44e1897104c6256c21089bb0c5206dc0c383590ad61c1c1458497095214fe63c82b686b31e5c1ac86cf152e26f2210c47107fe270a19ac7ad090e12340048f3514ca0cd41458ff084c711c44e1842104aa26fc3d684711386098c4d3821b0afa17bc3138089137216ec29f89b9168622844de83bd102e1f0c6c3453f84aa26fc3d68471138613f637c824e88e311c44b844c38526312a24bc2eb1e6a1d8c24686811f6d11c612a89bf0ba2250c053c2d7014d0dbe34e830484ab26144b8821b04aa270c1238cf50bd202c416b8af0859b1c7c1b7805284ab261416689bd04aa170c210416f892a05ba12ac97104360b344de834311420954210c9bb07ff1e941278655092e1c4c004436f8c7618e44ad85c5134d0956342862104aa1b443b0890708461d8c6eb872b2106045439d42cd86de0b344dc436f843615f41ff89bd06a226ec48b85bb0c5a1a4c4508b8306de1d8a1ffc62d114230dc2de8d8716360dbe08a830384461c5c2c7421b93820c0410d8f051385086e4e08303137a233c4dc84710d0616f4369889f0f7e44943368c5f16aa2ad4210836f07fe092c405821a88e3270457d89be87cf02244ad424787ce091c22f899712e20b244a182fd815a3cf417e87e288df2a4c03c40a782fe138c0538b851e6a4184012804088bf0b0c4b84247848e0f9e4ad82c712e1091e0e689b711420f9c4d3897105860b244cb89430fc226e44c28633048e26fc149845f003a1a044c289b71602270c3d186f90cee2cb43a9445f815a1d843b1850b05d603e40cb88590965091e6ef863308f61a4c5c18dd71c2e1eec28b82470e750f9e01d8943059225c21f1c5bb176a1dba01dc48509ca00ec7d843b791420df6328898486731ee41594237846e0cce1788984846f16ec4db88a1132e2d2c12186030666250c4b882c9130a176411b839e8667065c17580f88663171c20542cf807222843288970859b00e430c801f138109b64dc803913b107860f083a1178107863218666811b22cc04641d991461f8478741b98dee1ebc03c415f85260d845418ee302921ab206ec4cb0016057c27284e10c5625cc4bc80dd02d725ec01c878f12e225e40b58c3112f905ae4bd893b007225c45cf80b501d22ea41e289790ef622440b5879f12da) (ReplayFast.packedGroup 6 0x6f630d875b037a18040dd8c2117d2114c379423d938e277c28790f6841f083c305423b83be221c37c8679007208ec048825b00c62f4c2518d248477077c4438afd046f381c04b41df81660d0c03a80390d5208dc3d5874303be38bc0488a44846f1a0409080750166066c01c8029031e070e24c8148831f3c2c60b898682f71d6c1f88a3109420fcc73c40b381660486352879b0df21dcc627818f000d02ce0cd8075007200a4059811f0242052e4e38ef31389048605980390052126408f819b007200a40a485430241052611d89de82431be401c80290a1e3c7a08fc7a300ea1be418586631e6e1222059c19b00ea02cc4ce8039133226044d1802914ea268c179803900ea26642db819b133622640148c170d021a7444383f7023e1d64676411f8e9213ec3ad85bf0cd102ce01c899b1de600a203ac6f900ea02cc3d0879280eb1e8403a40b3816608dc3d086f916fa047c4ce8039005202cc37c87a1046e2df408f8499131625dc0cd89d113be22b418682f1058604842b58009025a05240a58763176e1a7c34e875b02af16fc2e0829e82971f1c0e18f92824302cc37c87a1046e2df408f898b13be0bc405989df15963ee208fc0391792055c2b5805704ba025c89883850b3d02ce37c819b0f4208dc18680750166123c08f86170c361d544eb898912ea266c13482c31999047e0cd80390052047c7798988823f066c3d08237061a01d405980390052126411e850b02f6138401c848f0f4216e42d78e43029604842a0856b023e14dc7a882dd0d02091c3e28784848f3bdc156417b891e1e8427385b90b5e05ec2b58a7f1ea108f625c8a95047733544eb40b3807200a411d823d19da16ec45489ab09a6297c059423d9de625d211dc039047625d43c78cd4847700e401482c31de6266a11bc7a109f9066e37c823b0f42093c11d87a10df21a8c33b823700723d842438ebb166a08ec3d086f90d4608dc7b084870cee00e424684130f2e27dc2cc820b033505960b289cc84771be43518677046e00e411d864d0bce19d46d2423b8df21a8c33b8237165a08ec3a882531d5e179a11dc6f90d4619dc596823704761e8c744423b8c9e1be4351867704762cb41fb82371ec21e6c11e8027007200a474280390052126482b850f138e2c744d4423d807200a4441823d0a1e0f0a11ec543199108ee1e48641041d08de35185f484371bcc10ac38d10e1079e4d28d4d0f01079618081dd86f61dd20edc0390051075e8a6899a82bb05741fd41c98cca13520d0cbc7135d067e12c893e833b161c2c4847b0509066e33b8a01080e31cc0324195895631d421e818f885e19da0c5c28f0479061e35186791ee219dc5968f60806b3cc45304029805200d42b7821a80a70c5475e8ae4806b26144b880531382091c01a89b70052265c45082f10ec603dc2148a9480a7014c4dc8187130903de18787c905c60b941a38345042a027c07b418780f2066c014899712e20b0c63c87c8827718ec0ee40a18412019a029c029132e014c4e08333027602b402989c10142256c2e689c311421d943b1850b0d0215c47d884b3134e372c44389bb02ea25c209dc035136e00a44cb80531382091c050895b1142250c26e81691e4a04ec3b288db0a32145c1b187ef0132074c12a413b8052265c0298333138102860e680531382091c01a89b70052265c4508971076e26141878ddf199a362c54a8c2f04f6145c4114053938600a44cb80530b7616f44dd89bd12e214241618079130a0c3c15982b5035a025c63c8385070202b44ff888680a700a44cb845f12e2270c78389bf0052265c2e68053006a26dc4508187130a1a043ad830f17c21f24050818b0bae04ec0c7834706920bac39381db0ef1063e34a869702ce03dc26a82e903220fca0c5c7c901422f840c5807906d60fcc26a84cf031e059c871418f8142126c3a580c10976050c26a83cf08e61f5a0c3c9c31e0e26fc01489970eb617340298035136e228450c85d30276261418787c917aa0ce405083f3101220dc0ce84cf097633cc23a839082471d6c2f984c48153153c3cc858c80d31e7c7648abd0ee100b61268776805301a44e080a9137e261401689bd030e26ec0c789b9032a1a044b88d21138601e401689bd030e08ec4dd80691382091c4b8839b1e8e1f6c2f5840d080e065c14e82a50542069c01480650966256c09181b71bde075a0cac7610a1601e41cd84b3054a02bc65a85ea831f00d40f340a9831e270c4b88035015226da0c7c187137601a44e0824712e200b44de88a10df21e8c3c9830d0052294c220874c830f063c01689bd00f21c2403489c1048e25c401a819503f2025c3058407035a3cd40c382b7184a31e42d480f903ca071a0cac709070a19fc1178cb1192616a45e6418f805a17bc03489c112e2270c0e4898480d300d44db897100d2270c054cb01130901a6016867b137900b601682cd137e28bc016823b059a26fc03480a903c200b411d82cd137e01a463c8035004e27041238617136e26e431a881712b60bac16a801902be1e8c4e18aa9165230ac0d68254805b00d4013865f068626dc450818f137200b44e08247077a205c6c3831b027a1464175819701f207dc63c89710e720adc0c5819e805b0c040c789b9006a197c4db88a112e228bc4df802d18a21d044e18eff0f3e1dcc43485fb18f2))))) (q (q (q (ReplayFast.packedGroup 6 0xecc544853d0a121ed40ce8189018a0cec07f8158833b18145648d19081a082c00440fd80be0dec07e8f07033a02b454483690cba14cc19f850b039e07e45d68cdc83f33f5c5e38e64839f272474389c482f72f840bd87c8833b03f4080c05f1e0e14cc644833f0a160f640ce861e81fb017c1bd833f0b2a2a7c1c740bd867e01862ca8a9f06aa273c12c897e80bf017c7828b9b00c2364c3bc86810d4a0a04028805f1e0a07140ed865f0712040405e812f1b8e26b44ce89dd0a8603f2097c9ab1d2a2742080cd930ef23b1c1c08dcb03f1017e0308d930ef2142435287b507fa14b4057868100be040c02884af096616b42cd8dcb025601dc0758389050216541ec810100fe083489f86cf1ffa04bc39587290bb60ce4159821d0ba6073c00987590836108c27d445789e21d6a030c0610ef23c1c1d58f0503b6115c0568b9b13ea1a041c4843b1d8e3e0436383810a8612641b4865d19ba3df47328fd719e61e2222bc681065e0294147886705023e0463f854309b511264c38d59177511165728d490efd0e3e24c89e70fe22762030c061088a014457d83fd071e25fc4a880bb0f92264a1c7c59507b2317c1c743d98d86263a1c7cfc712f107762ab90b881eb25fc1ec895080c301843bc868101ea27644da89e710ce235207ac0610ef21dd43da8a3b015e0cbc39a8743173603d46e581dd071e42ea0eec595150e1fe438d40bd817a2712030c1dd00c21ed2222c3ab133626544d2899f0eea1de42de86330d02174c1c48b9b0f4e268485c91251d320fde2a083f68747001c35f83a3153612ca216c8870e12083a07ac0ad09663b1c1c0860a80c31ad41bd8fab01ea1de4030806305562c321aac945150e2542158c6051b41091e199807880a33c3c4fc83fd048e0d54158835700a226945d881da86d30c1c3f140df88f62f1c2c6850b02b612cc06f838908f10ac61b48f0f13f20ff41aa804701920eac028899b134a22644cc896d132a26040ed8f07018202fc67684990156165c6ce8cd31115014678789f907fa091c1aa804707560b0c4bf897312de22440ed8f0700a234240558233220e0ac21b4cf0f07fa0d5e3bd85950f060d560fd82c30c5505060a08f28859f12bc259859b085a01da166c39506a90a861508076852305f41ab8eb483eb0b341678f3505221aa427f836883e707cc0fa8653007d110e83583fb0559081e0d38206888300a464d8076885f344c28984a109e60d8c205820505d1108647b8676883f0a7433b4417852e32ca20ac6e10dbd034638580d0871f150403b434d8ba6176c2e08223002509e610f873b04f22d0c1c788270b821fa42ed430b88f6027439886e11706146428b873b043e1d8a125c71522a1088621b849283bf0a841858076834b154c2a8877d0e5e08846ff81a504f102362a3850f011903461508676812b197c0e68249078a02544ec8005139e3ef43418b4d0e820e240128951198625fc068847503be2ff2068c9cf0a8602ec19f84b3014a3314068858303aa1cc204ac3c50da61e045aa81411f0616f434185d3224a291c1a6809504961342209c2a702391046195852e859f0b341678064881f05dc35643d585ca0b8c07880ef0cc2080c16d87870ab60e7a1e4c4991cad0e46786864103021bfc2f28f5b038e0f241c8912b0ea20f5458144098a8e15121fbc3f700ed101632b878087f701dc827802887231c4c1c883c887cf1e844fb429b8536259431f89b08723119422c8f4907210f5e3ce8130833b150c0ce43919e1a190487e86b0826304c43ca42b189b211ec3eb87d10daa02720b1c50d02c503f626c8639111605845bc850b08f61f5c0ed8d090ef62ea41d680fd0e8e1dac1288f0282f70ac43ad84a107e2186c15981bb07e620dc0bd8a4f0bae1a5426a839102ce144426c8b9c82f70acc0dd8bd502f50e0e3ad849903b5097e18980f105c908462e18be51ed5066e2e186e514e5046612f8210807b00f40cd8118807b00f41c186b90fb1058e28887328007058c00143d1818213da040c49901010cb62b0832c84ff0a9c03b41578eb2055a13cc27904fd0a3e787828e85173c3c145415f8c92057a0ecc64503b109ee299827a80471e940114047808e00ea1e6c4eb0af503fe27580fe820313ac08043b789d6105a1d9c4eb0ae500a6283802886fb140c014436d8a4e00a21acc52b005103ee07d8028867f14a40144333880a00a218dc56900510c2e2b28028859f149401442cd8a4200a2153c51f00510a862078028853b10440144297881200a2147c9f114a10a2e63b8fc082bf0b540af428781061b2a08dcf0f02350a167ab8fea84f71da42fd426988b60a5a12ec7c720fd096e65d857684af13841e642558c7e18f211dc2d104ad077e1b682a6838718fc71141bd95ce188a009c0130eb9066e27284b4832b0b5422140e189c603820c0c6ff17290486005818080ef140401440758c4e0ec46f28df10dda1bbc3fb403993162fa44c4400b8476077c09080750166066c37c803900521c7c03c90090cee0fdc005849900ee143c63d8cd5138d01de01c81c30051002e01c80290016220c742400b807200a40ca800b00ee271a0cac0390052337c742400b807200a43bd865f0c3616ec3b282f905ee2b6c3b084570d3a21bc1b1819500160b0c0de424f807200a424c8883067d091e63b803b13e9) (ReplayFast.packedGroup 6 0x1ba43bf4095987a26a2034c0b512e9001e0038a2f00d1021e4e28975124e2622034c007010e3bfc2998068811704bc4e24069812a001c0438a570d023bfc285879f0686079433d808b1512084c0348bdb014625944ee887512f5028e013824903b6071414280fd0932150c26680ed1b3a05ac05d890e80d3001c52b8eff151208d4180879f1d9201a453b8238812b001c04382d5000e295c77f808b04f5023e2fc8940810f0eac051821d12d2082c4f580070602023c19f87791f0e1a0404385ef0356254412a809513ce03bc43f425592d227ac4e789b508f609520d5c1ab01f1095643381c2843b028c105808f000e0c0419f86bd0ef23e1c3408086811f028c4bf820b139e08740518025011e0e3a10ec25912a107e623481f90e5506964a590f51291028e1d580a2831309644bc4143935a25bc6908982814709540518025011f001c18080f9011e050c32e8fe703563374703867c8287001c646808f0eda1af2075c5751115028e10580a3089608b4051820b1942093402e8547028625e44b58c5f0312202c2c940a3841608b410580a321c902d67c18ba68147082c0a18973034a25ac02e800d1c020f3c1cf893b09ba22440038249060220d43158275067e1de429686810d6602bc64084b306ba0e2409585d3043a03ac3ac8d6f016a028a13ac54b09322e7c26a8749016a06f425f821c82870694661820b18a609d4554805d18860c941e7889512aa24f426e90ad17fa2d7c479849b093a050a13ac9452192261a0a1c1af0285099e4bd894d04b2272a12bc9730b4625120d2c20b004e069412ac20b039f3284126862b160242b20d2c255067e073c0d24255834a095410a41cf800e0c0429680af039d0956003820b189a2a7c367877d2162192c00c86bd0cee14f429d8937032a01e425283868483126412e421d8b2e174a0d2c007034a023c105830105aa1af4285833f1512313454f830d0efa3eb473590ee834b090414081cd0416001c1a18ca1089609345548547034a33fc19f821c849b16844c34241841608b64bd89cb15520c944c7422b849a095210ecb5507ee449210dcba7096e15047038076842b155c65041e583ca001a105c0070a66229a101c549092a1622100c3f106621d6a0fccc450ed503ce4e48a67138d033607888e705ca03cc06641dd942e11fa0ebc5952005067e22a821a83131efc20e912482f705ec1208449209231440a68445131d05ee1208d4920d905a64758167869e1b9a0b1c5b50ce60df20b0c9770136262a0aec2c312fd05664b7863312e9055e1a48f2f068d05462ab8410825b102c32c411b842a1bc207fc9b113c62dec4ee40fd931626344aa8fa712d503c61888e0e81df0a7416640db938a18cc4d4406180c2266206cc499168903166e680768053300c07a40098b2a2a7a003c009000e14ec01480ad09660e6403c4061939e0c544c3405f93d60c544c740519dbe26d4018c3ad0aaa30ea014c009000e14ec1d1841905d6014401481db1e0e00c463b80d9018a099c826805f02d23f941a580610c562dd424c80e917e2058a06cc96d033e2662062cc77018a187c7f28345068e09d40b4816102ce075c0ab893a818b28fc4e54061861e02f202fccb7131d00c60148f0703b60024003853b0746106418482eb00a21e7476885090d0210dc062822d1c86045c14081c507b200c4186830f07ae3df2018c2e305ca3f1c1028201040603c4077866907f20b6c2e4839f0daa19aa014c009000e00c4284805f0f6a00a435d8061052d00a6018850900be1ed438f865f0012165417580510052036406d89ce81b332242ca8a8718062ab406c8fe5133225cc4c3855d17ca33d460386e7013e0fc4112402980be00c428487b50012001c2ca853b05d60a5c03b80290a82054407582b103fe0b843c180da80bf0024018805f0b2a2a7c07ac0f51349017e003853b052e0fec02f40318012165417580310c3e2aa406dc9a51afe2542018cafb00610316184830704ad00c600480070a760e8c01882a300bf14ec25982cf08763c02018c1dd071d002602f802501fa07e428487690a6614f40c48a89067e142c02f8051006201e41b5839501fe056463b80c509623c1c0ae80dd1a3219dc0ff822b041610341c282ad00120b740968b270c3e0f640a28fe5033e036c05e8be1061e1f24112809f05d102f612c893c806303f40fc85090ed214cc29e818906f614ec19f805f00a202942528079017a3c1c602821d01fe31dc0628fe5051e187c1ec8145051605742dd8677070a3214018811b02f6067a10ec70907720e1c68c86150c96072a0fcc0fd0a5a02bc0e7805e81fb03f410e853b0756076c02f853903b601e40fc82cc843b1de407e83ab03b614e407e81db00be01e4166843103f30edc230846320b1040629c81da81fb017c01280bd8202017c07e80bc8203017c08081cf89660e5403c419d805234a41be4101820231dc0e7850b067e187c2ca8543153e06720e7c0af0c3e16540e78a3b0ef1073e55482408203017c07ec53300d5017e028805f0a1614cc19f8a8906f603f435981cf1e0e040405683690cba087421681f8843b03641e181ad0e121832080c101039f017c544821306f60cfc299850b00a216544fa8a9f139e22f44da89a513b225fc4c98543093242346848d9d02af055c676419da20616220acc533067e)) (q (ReplayFast.packedGroup 6 0x67a003c00713a227644c4897500d20c9453d89d52192029c4a34007800e278445e899312fe16ec30d88750eb625a466b849d0932126c13d81bb0e96102c404881f16ba293c6c389170d02007434e89eb05b20b6c17587650212427a003c04502c20d0c02280a10c362b6c13a800712d6029c2ab85a3127902860138c4d153e1df484290ef118a09b2022c0a1054e42fc02290cb1315011605082a7217e16ec30d8adb19ae2ed4081806b02aa1dbc17a8765022604240878c07127625bc1d8823b0bfa0114083c19105cd040e85f800712d624f480a84d7020613841b984af02b602946624103930608a483c8e370efa1d32050c3430206041c05080e39f1a038a050ca8f094e186c46286e3014207b44e4434f8aae22a44e2802704db143c2a241f58f5a007416a829300fa07d4455825b8d020074302875282db186c2dd8cd702d9040e72a8adb02060d3c4f0897f139e09b44b4825b0b763bbc6ef85df16d628c418284530d910d3e72a8adb069e27444af8cf712e90d3e2538365138e25dc0718eef1bbe00341a7855100410d9625381ed12ba33dc4b941039caa2b6c003898b12d6264c4aa898713123b740db85df18860ae47b9876f0d9e040c53f81dd883e01e2086c2f1138e014c54a40a18cbe2b6c08689d1138a25d419382b9001a039c67a8325079e06ec6c587fd0fe60282086c65f094e043417a81dd138e038c4bb8eef001a15441a788c283bb129c0f683e3112e25ca086c4a70eca1d8c2148693021a377c0f6836501c625dc4378551069e1bc4505410d92e6163c0848c06820f001c4c0898b112a25ac4c9898713121c7c2dd861b1dde335c5da8c430ede040c28c8765077a2c6c175810d020e29fc16c854703ba0f7216cc2d5052601e416c829d20d603e40f943298a1e102212ac7650a1e14544e388a5139e09544e24157800e262c44a899313121c7c0ab41338a26145416d8669214504160828133021e0c12115c9c90d0a272a111c80102dd04461948e8a81db135c111803301da04443b2810f022608ea076ce6d0066070c0768305082a0f3c3c08dff045503b62b080ec84e7253410f897a84471a6c13987630446178a0e1c69908ee1d8421381c28037311400d405d80ba0f3c6f0830487a306dc01b875b0db60f4415b437987e20f820dfc621065a0c9c0df406f893201bc2ac80c117621324269837888bf0a7467841558ac2346a05bc1bb18420adc05b815488b7262445d898680eb009c8568983065a01d20f6cddf001a0f8a098c13103da1e4222cc9db116225e44d7817512c510760ed849900161072224c9c70103150c040443b89a6260a06cc99d01b226520dac085006606d46e985fe886f33dc17d44319316189c4c1441d94ce0c0a20dc98b01b2260a19dc33b153d1046214858e881b18a4313895882830504200c5dd1dd20b6a007c50f0a8e0234007854487fb0d6403243fba15a22544c589550efe1e0c1958acf04fa1a8c7b88983065a05d43bb43f98376082209ec263027a0c121fbc35906da01921e3cae71111001e00383c6849f001c1274165800e059211ec00704790f96003902887af001c3ee4149800e05221e5c007141900160038004877f001c42543b7800e1eda1d9c00711090b2e00382ca8757001c2e743a3800e40021c3c007077d04960038124870b001c233437b800e454a1b7c00720e90dae0038854842f001c10b4245800e09121b4c0071f1d0d760038fd286ab001c7df434b800e3ffa1a2c00720cd0cfe00383e48677001c81a4339800e39a2198c0071d6d0c7e0038aa0863b001c4774309800e22e2183c0070f610c0e00389e48603001c3d942fb800e25f2170c00713450b76003894e859f001c4f442cd800e277a158c00713990a8e00389ec852f001c4d94295800e275a147c00712cd0a2e0038990850b1a7c1b741c1800e07044eb425387da3bec12941dd8a32151c24f84f917f6162c20084d903b909ee4798be882af186c5cc888f0b76335c13d8c41063e2edc411815684f7186c2dd8bb517320f8c03882f9105216143b2427584aa09a617a8e8e84ab129c30d85bb176a223c3b785911d15094e270847d1f861812039c6ff0c920ffc546879100e615ac2b68bdf04d220320b8c6ff0f4605c2128c25110221caa128c36510de311439d8c290de908e634c8ee8843f155c2d141e989a626520c9c681003a1bdc33c86770326191c5968ab703d1064e33c81930e9e094c14a411b8932155c6268aa314460cac08d421d8c921a0400e86f716c9070660b89c48283134c24c821d02822a7a097cb830d261d8c08a8c530c5a3b7c289821f060a0704475812e843f2e0c2898c530d2618b4111821f1b0e286439587590b7e225c09783af1016165c53784010b4e0acc15b877d19c9070618281f7102a0c94073834f06720702027c1150d26082c2de85c1112e04bc3fe87f3105a206c28d804f04120bec192806719e9059e192889702cd079626f803303c904ee5c186930ec6045476f8637183a144c09d81f705b60c74475839e827718b411182730bb61cc409d83cb122508d62788670843b05ac109c6571899082e08a83030ba90796182836310061fbc47f809882d7134c24c8a9f189a288c5688251023504be1e78415156a385a076cd790f0502d64ae89731392273c44989c6810f021c4ec40a38aa2) (q (ReplayFast.packedGroup 6 0x2a54178821104c6144c28a825f004104264bc899f0582252a06ec007001602040638109000e076c013823d01ba3f940868161031e2a54178850f0a2a00e44e485dd042205a652f839e82c333ec4cf410d99f6263206ec9450a1e085a063c08101b2001c00580c9018e03742be810d08b2056c00381db115a262c4ce89770bc2098c54a82f1176e0d1c28983190959056e0038cfb03b5043e28590be821b069c32787451c922d4c36640dd818e020406c80070016076c11e87e101e63a5473240c781b200f406c83970102001c00581db047a0f0c53a849914ce2f9a040c0d901120d0c00381db0102262c4b080c7129203742be8977007a26b426f803316ce090405d80e90642155440240dd8102037400340c78f460b5c06e817f066e031c1b389fd0ad60f9c1fa84390e7a179206ec00b13b611240ed408181b20224003800b03b603740408109807a0362080c979058a258a040c101000e002c0ed808101e712640794081800e076c084808103110426040894a817b25ac05e89868203036404480070016076c01280dd99f6116206cc00700160402022c96d008a24fa065c4e3172e3bb2050c01d0ec2143c4cc80cb130d014e17a876680970374716903c809325bc0228940806f0814338402d9312335c0fb4007805a00dc16682a3048a00dc151802d000e0d2c570835d0e3500de016804902ae012401b804b115a262c31b89dc80970434024c037005a001c02489e112fe165480d896915c233ec4f34049806e00b42ca8049131626744bb82f1115a012c4ed87650ec6098c28983d480971c7c32f8168809300b42ca8037000e0124050804b0b9a1a8c5708f7100a6224444e8aeb11190286024896b014209f457c40a192d600b42ca800715c2406c4aa404b862a02847858a951c62298c08883271cb210a48864049800e012401b802d133e1b8c5e280d9007a2662024c0070d46197c38f80370b9a3dc471880d911d62aec1c68865021e0424785804900961a82087c6a31ee2106a06cc037005a036201bc02d006e043c0abc8bd132626944f5865112fd043e01b802d024a00dc086c02d0b2a079c00385cd14f6263c45a8052810b19cc2da403986263bc201bc02d006e0a9c85f80f5005a00dc15390bf000e104c38f803915c216540a2871b14c609f44bc90c9129500e67ce802d1fca15f400385cd01ee00e44c5899d2156258487b8f0b014209c420840399f3a3f942be8039064e04244ab893f132a358c0aa83b10109042618a805280733e742be898112aa24f44c188bf157600cc1d88d63090100de0168007006e27844c989a5139e25fc2ca8a21203625443f08968806f00b401b898b021a267201bc007005a0c0475886cf0dc6061c824402d805a0b3401b82cf05460cfc53d4037800e00b414582cd01120a3c21b82a2805b001c0168039006e04244f089eb117a03544b4897f09320f42084c9e113d63f844f380938ec232742e18456806f00b4003808912d200e445e89e112fe00dc01e8175136900de24c88bd139e009c01b875b0be23a4a01cc02d000e00e4002841302123eba01cc02d1326001c044810f13c225a44bf81b7117a273c80d832106460adc01380bf0e1e21d2016c02d0072024c04dc09b0169024e003802d0072024c209810900b6409407f8a0b028625dc1378978827b0a742214093807200b45a783250c5642c201cc02d007204f40038093015e14d4201409387d61b142f581a91996024a09ec343004e2a7c192813792e622441944039800e00e4087c113021e1b141f582a70bd612cc0a38079091a0ccc71a4113854e1132087c6c50575042615381df00f20f0422f41078f02282c2c8826312f100e60038089005a2a3c36780e30dc600e422c86a303b900e60718027000e022401680251fca369c01c4103848e10fa07bc40d135a18fc4b040b5912218dc4bd4039864e02d46ef800d05720f3c3fe87f3027a430c01c40d585aa069c22880af196a081a01cd04b12a604dc19280e705d2362c1fc402d800e262c6b180d5005a189420d803d131d00b62be803913160d0c20982a7130610ec85f83b1065a24f407b898f0db229ec5c5802d0bfd03de4c5871f011206d44aa40d593160d0c8568b6d131e02241fd4039931618a431089550112263a003c00700720a2c15182e115ca2eec19d854106d20d74067c27f00c30a7403c40398072001c4c989a5152a018428590bf01e901864ec89e10c3616ec66b8f0b152a1c5c28582f1117a273c013825501ee377c6a2828505b61fd40308d811d7e25446b88fb1076226d2030c7fb0b760c4424183cf076a29ac55f84c70e9604dc0834039800e00e44e8899b131222a4816805394f62a540508f0b14c6396421487a88073001c01c88ad1316267485582f1152a028402984a71e162a7c34e858e8073001c30d85bb176a3db466b8adb111e00e413a81ed02da1a2c0aa83cf07c61fcc17a87650a16044c084810f00c242fc050893f09ae033c66a84bd213e0b9c0c88abe81430c545db4061933201845db4039800e186c2dd8bb51eda335c56d888f1302055c45f83af07c620ec17c87650a16146408986fd021e261c85f893d09ae035411d81d503a6175c8698038800f001c166828b05460a542dd904705f5011626b80bb0eb6127424d8a33056e38e419181bb044a16cc2fb8bfd0dca) (ReplayFast.packedGroup 6 0x33e01c8019000d02460b3897a810301e414e813d05fe110201cc34303b600a400f828103ba1b3c7fe81eb17061a4c70b8f15038a1d8c21181150b1e42bc2be8a8f000900a6040809103b600e415380cf217e15040144091800e007c37b80e114fe1aa4057835909663b1c89f838101221f4a070c6f703b9020600f800700d71bdc01e81dd0d4e29fc3548f35015e0d64697832f09661eb40be913f041a324c144403d8dee0064210401f800e078407081db003e01ac41e803d010104063408a6d0ebe1a4c33c8cb703fe0b8a070c01f00d6038401283451f8a1c6c7ec83d881c301ac2ca801f01c2040402382491ce215e434981c50ec62a7c1d589930ca2269208bc11b13d501ae03580b783c2001a035c007003e01ac01281db07fe010e013845b04ce3f946eb823900861d8460b851512e6095c4a28305016d010e02186930faa251a086c1c11d0e2722082c709164e0ee403c404f931e25ac4c48c53009d01ae0828025003e001c0f0806b042a03f2035c00703c2009400f8343021a0a9c035410d800a02f4116862d21c903c631b80f08213001419489870c6e272a082c0e1004a040600f800703c202d607e827301e202d431b83c719e903f645e899313b227ac4a8897f09322e0c11c84d70176168c26285151c720ad46eb85b081e324f410f896a81df2534864897a81c3001c063c0ef00f102f60028027045a3f9403487610ec6045405e8987127a42b44b589891dde31843ac802c817b009c7f280211bae38040aa90c900ba25ca034ca6d0d2601a2031c063082d020e53686930c6e2762036c08300fe0f3200fc01f091e001c32384e100d902de2aa808b8d9228ca02dc47d081e418200fc01f0016001c0f0801d004a076c0e08c170ec2272412b84ed0fe101560c78c17133100e60eb8301000e015401c89a480ab001c60181fb0073064c785401f800e191c0f08025004e3f9400f8021007202ec8648a331c72273c4ec83231bbe01541de801d13ce145c3b185bd04c60b7c182866d0ce2113c1e740559bbe0adc0d686f702420f7c307904b1dde0e9c0d784c50e961d6466b82da8073001c0f08025004e3f94323801f00421c7c1e2897f12e625d431584a7151e3bbc6ef832b0e061ba40dc8ca6804325444a28b011275007e4c9893d215a25ac3bf8b5f17fa1b3c1d3861311e5001e00f8021000e0b7426b81db09320b3417d80bb02450086010801f059a00e4003403b8932052201cc2cf0612076c012829706f20bea00fc021000e076c00f808b00b600e41ec82391f3a05147f2803b1bae02dc05e8a951e160bc4318810501e224ec5098c1500aa297c2e381bc817b0de44b640b792822654160896e8077260449e8983067a25aa01cc021003e022c01d8039000e076c3f0865b0082399405b8499024a056c5e189230162038445740b7803e022c732898b112a25ac0ba8954811700ec010801f00720e8408e850b19963d1c863403b8042007c01c800703b627cc56d883d0a16144c28a8e71217e0f6434987630756022c6eb803b1ebe0c141b1899d016e16ec40e408b800e076c779898a807724fc7af8946803f00ec01c8021000e076c05e8023011608e40638dd71f3a3f9400f894912ee090407480bb0aaa38e4461839f0a2a17b200fc02303b6007c24c8a67027d03760ed801f0125031e00380390046076c4c5896b127a260c67690150eb20e4a045c02303b6022c06a8499215102f600380390076007c01085c5004a076c045823901fa375c05e849909ae03a40638fe512ee276c61b8ba50e720bd414f40c78126040409c85a2812725e41a98092817b069449d408b93ba25ec4a682c512c900ee0038021007227cc1a1857d03b62b6c04580bd047200ec6eb8023018e27444a48977135a1a4c5c184df0ec6145418283631006148c3f7816f188a0264019834d0e763a02063c0070072022c0118021017a27cc1a1803b1bae076c11c8adb018e3e7406e8975079226aa06ec6931706180c12185150fd60b6a063cef3128d008e2718022817b076c4ea8ef313b9027e01e8b828117001c01c801f077a00f6285806a807700844f9800703b608e456d898b131229b42dd8b830ec614540164039807a027c010808b0076001c0ed89c7139626644c388a5128a08e454a82f10a2a31dc6eb80f1007205a416d408b811600ec00381db013e271c4a2897301e60354162895c813f001c0ed850f0076008460b8a75044e009c05e8fe504ce1a6424c854317522b5467684f504ba0dd42e386688117001c0ed80210076052c0ed845b13e62b6c2878ddf182e29d4113802709322e7c2a18ad5013e09742c3842504020d8a01dc03b059a001c0ed802502c900ee01080c70076196c045800703b6147408b80d9138e272c45283791351036660b80d78d02035a063cb0b0117001c01081db004a0122040c83d08b6143c4e589991ebe271201dc7e1004200ec003804903b5010e02189ca808b01144d5404981163bcc4ee8c1d138d01164d88c1d135100860108007083a0b3201ec2cd000e00f414b82b11d2a076a01ec025049d00860408021018e00f421881450c4e25044ca87bd12dd00f606c803d0042020406c80070016076c11e862701e6143c60b86811ee243c421840218102001c005871f03b61dec06380dd1f3a3f940a2810d0212170c02480450336)))) (q (q (ReplayFast.packedGroup 6 0x99a039c8870e1219e40e5823680d30184014834300d20324027c005004e013c04688a480d300a41a18009000e0d6c7f2810880c300a400f800900c21d8428583eb17350186340804b03b6073c002404b80c60fac7a3814707fa12ca017c0370c821e8c0178180806f1904215402f838e01fc14383350ac500a600380090d6e190487e8065015e217407286810ec2142c259839b005e3372009c6b70c8243f4032800f815e0d6420140098012007400781db009601847e28761022a2f9c2898069039a00a478582f313360fa42de8013006e1d22014c009003a012c030801f05023c8c03481cd001e076c3b085131f8a2f9c08a8981131200a46ea85bd0026063411a875a80c30184034c01f03de012c00781db001200743b085150a2607143b18be700e63c2c179899b12ae0d8c6c3819900d101ce004804b003a007c0f7876317ce071400781db0ec2144c28a89811312255401482f703320d8c034c6010fe10186003800f0096076c00480a10f4201ca025c01f0096003c0ed8009000e0ffc00e87610a16143c5cd83891f0100de278803680a71454029404b803e001c007804303de0d0c0ed8009003a1d8428585150a1e144c0e2802d0ec60bcc17582db06c60dc43f7880700d20434053804b02de01846898083010a0c3415a842f174a02fc1f940858f461bfc7a489f70b3a0a22041c1ef095e12ac052838918fe26ac4af823b128d01864d7894b047e258a021c01902e1003e004801d003e003c1408fc50ec204540e28043068a2f9c791870d0da62d541bd8f150fda1ca4277878a80870d0c00f800f0502002400e81c50ec2142c021804f217e003c05a404f804e0422021c00f0012007c1408fc5068600b4179801d038a1d8400380430afa1f042138fbd003a1d84285821b2079010e007801f001200743b0850b000a2e6c1c484471f0100ae140801d13a6278c4d7830b1391003e0078009003a007c021802b001e1c7c004801d003e001c2f787610a2a07143b18be7009e3c2c179899502822692027c9931302054417b84008057003c004801d003e1d8c5f383bd005607147cb80398a1616f463f820b071215f45cd402b80720bc4015404380723c2c015c9950c66266a007c01f001e07bc01583430e3e002400e80070bde1d8428a8513038a00b43b182f305b60e3c08882130085003e003801f003200ac1a18009003a0184034838f0ec6003c17580db0f5a057a015c71f0056007c0f78009003a07141a187630ec200b408a82f30a1601dc02789d913ce0c5c64c8d870fe2109c0cc8812809f002400e8761000e17bc021804f050501de0568d2f0966372c2204069804e029c7ce402b8012007400f8007077a1d8c28582eb005602b405380f9096601e46e5819d0702110403b818301f61822030c0070686002400e87610a1600b401580ad096601e41c48381207a12dc64c404f85e604542de820b0e2e003405182db0cae041a021c16712f100b600e81c5077a1d8c08a898d131216f438b802c8057007c01f8009000e0b5432482931ece07f40d68197005627644da88b713cd00ae004801f005600e407381588073260c3198988805700a407389791b0e25d2014c98d1b0e2622004c039000e1c24004801f00521974306820f085a08bc28283388053007c0048281000e00ac01c8043010e1c243bd8029107a144c28a865f0bde07340278e7102023c2c6eb825112d9013e00f80090502001c01580390086021c014883d0a2614542f7898114da10ec4c48dd509320b6c234884112d6181c0378cec80871c2441e89d502023c8a01cc009005600e403089928073007c0048029000e0a0432f85ef0072021c31b8043010a2552021c0070012007c2f7865f005200e40e68068807305ac4d840098056002c014865f003e002445e8993134a27644da8a9505e23c2c24c84d30d3e1d2409985bf07160ea46dc84ef06fd0026015800b001200a2015c02b003e010c32e800700721c241a8842d041e0efc18e843d173500e600f802b050200a432f8039010e020c3b0850b009e001485f80fc809f007c140808701061d842858343009e42fc078408794f20712042c89502762622021c0070056007c0148019010a1c241a888870cf2010c70390770306359407c4085839a00ac014865f007201a400289d901fa043c5c140698136001c2f78895131204bc4b5404f803e0a04013834f00d200540844039800e17bc4f58091131d00ae00f8007007a047c38f83430052197c01c857d014e3e7402789b512d225fc4a8849918c202ec07480330aaa368c71c802a809f001c2f7811a807300a432f801f000e17bc0138039010e003c60b850f0a862fec77788bd12fe1a7c2d1858904061e6201cc9a902d6273a014c01f005200e441e850b009e076c18381570e36300c3678541077e0314150837d1736138c1108084809f00a400f8039107a142c027800680c326944f58f5f13b1013e06881db060e018c249804f217e03d4601854102c5013e0028eb117361b3c18f83a48073033c0ed8029003e0a0401c86810ec60bac3b081c5068606ac05e857d009e0bcc3e0806113d626d44b481c312a101860ed8029003e0a0401c86810ec20d0c067876305d606ac00380bd0afa071402782f30f82106408a878b0cbe17bc04887290d9e018418e404f83b6007c140804f1325) (q (ReplayFast.packedGroup 6 0x9940f98291032e2f6c2ea8f9a806b0a4c3d6868107da00fc03e81f50636096a019c0a7000d006e3b182eb0eaa3c6c1b04007868600040038cc3026a009400d871f000e00cc0008cc3057a02b422881a907ee100a019c001026a330c01280f701c61bac0198adb058e0d944ba40078e3e07340448007004a049c01989b515b627844c989cf12fe27641d88ddf0b7617f43ad8cd7168606ec4094033804e009409380c90052271c4e2897321de26a436e8b9917f2115413040078002001c018c93d059225aa014c0e30572009c1a18001019200940938adb0052377c193800d073e15d4415803505a615fc1928d8a80530004856807513061e0c1578bfe8037009c00b8095138d005e046832905a22232007c95d058e25ca003c07b000e00264b982c91289001e6ef800d00120b244bb8891000e25d2004c00d1bbe25244448947000f0ae40e8400180020a2c18480070012076c0078029052e134c02582cf05f600c400d82e106620f9416087c9035a0b740608033051e09dc47381b3002e0bb41cf82bf05b614345e340338c8a3c340d3824b05320eea00dc34305f60a5c26982cf0c72076c24c885d051e0134181801b0afa020c16e8a33017603a401983211d460ecc069839f0216088a00dc2cf09320c2415882cb04b2150c6cf818500361a2468480a8809b0bec14b84d3059e18e40ed84990ef617bc32f807306a21a0415882cb1752061404e801b075a1daa025c00100520024003800f030206b40178330805302dc007c00903b600041458309000e17bc14a82fb001e0b3c1c28029052e12642698ced0e920e1c2df804b05c20cc41f287c9035a033405f809705de199420583a709aa39bc2358c3a80970e140ed829719da0e1c2698499059e0d0c1a882b107ae0b2c12c85431b3e06141d6801b01d500a60008295001e0b3c1c2828b000e002417d81db0ef60c242f784990eb60e1c2de8029020a0a3c02582e107ca1f246828277018202fc17781c903f1012e17d81db004a0d4416e8259056100a60048001052a003c167828b000e0bec0ed84990eb60e1c2df874906120e8c26784d707fe0414170828f07ca1f246828277018202fc177812d0691003e000800900160e1c1c1400980020a2c1518009059e0cfc54f82fb054639b4700815518be039c67a837700e21ffc41080670322082410c804d21890026000828b001e0b8415180290676000414582a7217e0022014c2a306d22b92007c00105460a2c19f800f003f0a8c008c3690f05003e053800985ba432417d400385b616442024001800201bc034800f03b600a4004801f000e3c8c3b087630a16145428983ab0022012c5f3829b00c20f6c0288fe50806000c0528f0b1306255480a8da28023000400781db0052001c004801f009601cc65a86af015e017a001c7610a2614544c08957127e375c24c80e9060a000c16d400180d2001c00781db0052002400f86811e1a01cc1a980851fc6408418782f1152a2edc6c582e305ca1f2415984f300022f943ad82db0fce0042034c0070012003c03486ff0c8201bc3d0813080df003c0ed802900a901a63408f0d07221e84382406183d23c2c21d404b87d62f02007c04b001e00a42ca8a9f02ad012e00780290012001c32090fd0d6e0194057804b00bf015466584028097001c004864101ad003e025800f00c200a41a28f230ec62f9c369871a8097003c0308069000e0024030800f0052007c3408f0d218e142c025875f1fc63f84222870d217e42dc7f281550abe017c34280ed12c5017e04289e313422594348805f04d501a6014817a8097132c776835a801f0024025800f1969012e025800880c3001c00980088053018400383ff00510146004800706b63f942f7893d129624ec179849906c62e946768739108a01bc14f402980d21a0400480610106001c1ad801f005221747f2807f0ec21d8c28a8513010e0244078805105e6022a034c00700c20ffc00f80290012001c42e806101060d6c034876300fe1d842898515011e3f94043809105e60854028808b860a2544045897e812309cc4f5408f80d200240308083000e0d6c00f802910ba3f9403f857d068617bc32f83510ec21d8c28a8513010e045c17980f106c60dc44b489b512a225fc3f78807006605bc04c406980c2001c1ff800900c2020c003835b003e00a442e8fe500fe15f41a18069010a3f847f186371362278c4b2894d0d2209a40f2406987d617942f58f47199612cc2558079028e0aa4155840700d1020e271851c80ff00a40ed801f0012001c42e829b00fe1a043b08763022a01840898cb5054e42fc1ad8fe50afa021c17987c10f16020a043c009000e0d6c00f8fe51326263c4c1895501da24f203fc061054e0024003802910ba044c15d807f0805020e04180870e520a348648969038626d2043c1db01de27aa041c953127625ec0e1896e80ff0a9c03c83eb03e2359c0a382a905560ccc034c2311c69018600f8009000e21741a1806100d21a0403f406980c2007c004800710ba0d0c034807f8ec2305c3b1850b0a2a144c4ae8987114a26a41798371100e100c05280ad128a1c0411d40698052001c00f800910ba01a4039806104560fac03f84b1010613a2042c6990d1e278a041c50f08ba30c40d0407f800e002400f802910ba018403480730456143c056808f178e) (ReplayFast.packedGroup 5 0x10400980050dd6003c00680111bbe38046eb805d15a62272009c17f16c500464288e1080070044001857d039a0d0c0038001057a00640ec82fd00f6007c7fa801300b21a4c316801717061d8c28582f505e60054700863700721e2c3988279010226ba00bc00100060bf400f800700b200440ec809f1fe9004e01880008023000c0e6800700020bf403d8051002e319c2e280d5204a423c07f8a0b037e050a001c001002607640098007000a07341a18001004e00ac0088003003200b4004802100521dfc36781dc805b0d0c0e6802b0022001c001801300020af4064804f015a00b2001c007049a000c225402d8032018c0ca8359010100ae00080250012007c0138013000e00141a18029018e3284010c007000a000431590ad05920082014c08d059204da001c007000a3bbc1408355005a32840e28ddf094e00342a880030055004e00380050002004c004854d2161005e1b782c9076d004e0e687e1000e00141b580290021001e0008013000e165400d801713f23c3c32484e3015a01e425883811612182a00bc0010096004e00080371986029c01b80011986009409a804d000e003c01380170c82036400940178686000400b806b077a142c03b4037800e00043248293007a1eb4053801f006e00fc03e80190ead00de01b821d1832016a01ec00700020af4149864900ae004402f8009007e13a40d181fd006e00f400e8c1700c20db4237406180ca0a941ac84ae80bf001c01b805700220a4c3248019007a017c3a886cf00c21ab2008c2a3067e0042030c06100f20e641e98b9a80c305cc0568f35032a296c186814f02560d643c0838e80bf02b402f8195092205e451c835e80bf10d42198b9a80af001c00082bd004a007c00480370c9200640dc801d00ae3cd403c815f07721ebc1ca873f0c220fbc08c81e303161604156405789160e7460b836d0205013614782c705f5001e00080070b2a0134019801b1e1e27e43f080ad008e138c03c90bf1e7a049c25887e3071204a43c08233123e21ca026c00100970d5c00d403586ae0002019c2e105860bea00dc15d1349001e00080070036007e16e82c905f5006e00382a3067e029c00f40078002001c00d80a71985006e00380010112006c019807b00a23fd401a861b08362b6c13a403585261eb4247847d0ca61384129804d208214c42d7806d0e3900ce00d8089000e238c1868a9f13c23bcc4ec401b81120a4c00387ad00020af4019807b006a012c2478653003501464a482c912ed013679a868d20c228e413281528097001c0448033006a000403d82930f5a0af4093803f00fa1d8c1759061098605dc51c834100ae))) (q (ReplayFast.packedGroup 4 0x76a002c001000e330c0038001009a0024003800303b60004585851d0106003c00280c3058e12642a180b912ca002c017896314ce2582004c007000201340018023000e000c01280010686076c007850f182e0ef434080b30cba10b402440078006076c000800703b21f8406a808900a2007c02c85c50012037416488891282252c39c83e08013000400f805900a2000c0ed800901260b245f64007800600040038043002201647fa83ff001900460018007008607341a181db00020af40648485015a0bf4140802700220b3c14b82b10796150c05880de80230a0400181db08b601140088013138a150c05c40138d262e0c3b180530a16144c5cd838906990046013800303b622d44bd89cb029a143c6ef8c1714ea12640d881851a0e089c3cc40078002001c0288ff50b760e0c001400d8002007c00181db183a0022003c0070006076c24282fd0092059416640078006000415e800b0f462f6c0038051003e3fd430d801d05261d8c2ea82eb032e130c81c81f2800f000c0ed803b0006002c00e82fd03b6305c07940038002000c4fc800100063c3c00080030066006c00380ab0fc202b401a804709c642fc79e828100f212c43f18e7102520e245c485bd046500164ac82c712dd000e00180011986000c000804d00020af40018007004a) (q (ReplayFast.packedGroup 1 0x40028033000602ac7388693000e02b427180091e7a12bc258807902521f8a001c00300160026000800500660074065800780020014019800300aa) (ReplayFast.packedGroup 0 0x40028f0f000200144fc87e10002000c00289f88007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388762 : (runProg 6 (evenMask 217) (s2388762,get4 s2388762 0) p2388762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h43 h58 h59 h60 h61 h64 h89 h90 h106 h107 h122 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388762 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1013,(R Z1875 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z312 71),Z3899,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,Z2035,Z2753⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z3979,(R (R (R Z632 u69 69) u73 73) u93 93),(R (R (R Z632 u69 69) u73 73) u93 93)⟩,(R u90 Z1520 90),(R (R Z2323 u105 105) u125 125),Z2838⟩,⟨⟨Z786,(R Z4077 u93 93),Z786,Z786⟩,(R u65 Z1670 65),Z2439,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1918 6),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z383 1),Z3921,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u90 (R u89 Z1300 89) 90),(R u57 Z2083 57),Z2776⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1545,Z2357,Z2862⟩,⟨⟨(R Z871 u26 26),Z4098,(R Z871 u26 26),(R Z871 u26 26)⟩,(R u106 Z1733 106),Z2470,Z3298⟩⟩,⟨⟨⟨Z190,Z3642,Z190,Z190⟩,(R u7 Z1113 7),Z1958,Z2674⟩,⟨⟨(R u43 Z493 43),Z3939,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1381,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2797⟩,⟨⟨(R u7 Z706 7),Z4020,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1586 u91 91) u93 93),Z2382,Z2895⟩,⟨⟨Z921,Z4138,Z921,Z921⟩,(R Z1797 u107 107),(R u57 Z2497 57),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2704⟩,⟨⟨Z575,Z3961,Z575,Z575⟩,(R (R Z1449 u25 25) u157 157),(R u106 Z2260 106),Z2815⟩,⟨⟨Z749,Z4042,Z749,Z749⟩,Z1635,(R u43 Z2401 43),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z979,Z4157,Z979,Z979⟩,Z1837,Z2583,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1027 u5 5),Z1886,Z2639⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,Z2048,Z2757⟩,⟨⟨(R u6 Z642 6),(R Z3985 u91 91),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1526 90),(R (R Z2328 u105 105) u125 125),Z2843⟩,⟨⟨Z791,(R Z4083 u93 93),Z791,Z791⟩,Z1693,(R (R Z2458 u64 64) u176 176),Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R u60 Z2656 60)⟩,⟨⟨(R u90 Z459 90),Z3925,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1309 90),(R u106 Z2161 106),Z2783⟩,⟨⟨(R u70 Z679 70),Z4005,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1550,(R u106 Z2361 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u90 Z889 90),Z4105,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u43 Z1748 43),Z2478,Z3305⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3661,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1122 7),(R u7 Z1968 7),Z2680⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,(R u60 Z1385 60),(R (R (R u43 Z2196 43) u59 59) u171 171),Z2803⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1612 u64 64) u160 160),Z2386,Z2903⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4142,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1803,(R u57 Z2505 57),Z3326⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3820,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,(R u71 Z2004 71),Z2712⟩,⟨⟨Z579,Z3965,Z579,Z579⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),(R (R Z2274 u107 107) u124 124),Z2820⟩,⟨⟨Z758,Z4047,Z758,Z758⟩,Z1639,Z2412,Z3198⟩,⟨⟨Z989,Z4163,Z989,Z989⟩,Z1845,(R (R Z2591 u113 113) u122 122),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3496,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1056 u69 69) u81 81) u93 93),Z1895,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3909 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,Z2059,Z2762⟩,⟨⟨(R u6 Z650 6),Z3989,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1536,Z2333,Z2847⟩,⟨⟨(R u1 Z804 1),(R Z4088 u93 93),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1715 u42 42),Z2462,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2660⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,Z1339,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2787⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1558,(R u106 Z2366 106),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z902,Z4109,Z902,Z902⟩,(R u43 Z1754 43),Z2483,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3690,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2689⟩,⟨⟨(R Z551 u140 140),(R Z3949 u91 91),(R Z551 u140 140),(R Z551 u140 140)⟩,(R u60 Z1395 60),(R u43 Z2230 43),Z2807⟩,⟨⟨(R u71 Z727 71),Z4031,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1617,Z2390,Z2908⟩,⟨⟨Z954,Z4147,Z954,Z954⟩,(R Z1824 u164 164),Z2560,Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1174,Z2017,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z596,Z3969,Z596,Z596⟩,Z1485,Z2281,Z2829⟩,⟨⟨Z768,(R Z4068 u91 91),Z768,Z768⟩,(R u1 Z1649 1),Z2424,(R (R Z3205 u122 122) u125 125)⟩,⟨Z996,Z1849,Z2606,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1065 6),Z1905,Z2648⟩,⟨⟨(R u1 Z370 1),Z3913,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1213,(R u57 (R u43 Z2076 43) 57),Z2767⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1540,Z2345,Z2856⟩,⟨⟨Z849,Z4094,Z849,Z849⟩,(R u106 Z1724 106),Z2466,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,(R u70 Z1102 70),(R u70 Z1949 70),(R u60 Z2664 60)⟩,⟨⟨(R u43 Z481 43),Z3935,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1347 u59 59) u155 155),(R u43 Z2181 43),Z2792⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1581 u91 91) u93 93),Z2371,Z2890⟩,⟨⟨Z911,Z4133,Z911,Z911⟩,Z1775,Z2487,Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3746,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R Z2697 u124 124)⟩,⟨⟨Z565,Z3953,Z565,Z565⟩,(R u90 Z1415 90),(R u60 Z2240 60),Z2811⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,Z1622,(R u43 Z2395 43),(R u57 Z2926 57)⟩,⟨⟨(R Z975 u148 148),Z4152,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1832,(R (R Z2566 u58 58) u178 178),Z3375⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3895,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1184,Z2025,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3975,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1497,(R (R Z2300 u61 61) u173 173),Z2834⟩,⟨⟨Z777,(R Z4072 u91 91),Z777,Z777⟩,(R u1 Z1656 1),(R Z2433 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨Z1001,Z1860,(R (R Z2616 u59 59) u179 179),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,Z1880,Z2626⟩,⟨⟨(R u71 Z313 71),Z3900,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,Z2042,Z2754⟩,⟨⟨Z633,Z3980,Z633,Z633⟩,Z1522,(R (R Z2325 u105 105) u125 125),Z2839⟩,⟨⟨Z787,(R Z4078 u93 93),Z787,Z787⟩,(R u65 Z1673 65),Z2444,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3525,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z2653⟩,⟨⟨(R (R Z391 u25 25) u137 137),Z3922,(R (R Z391 u25 25) u137 137),(R (R Z391 u25 25) u137 137)⟩,(R u90 (R u89 Z1301 89) 90),(R u106 Z2154 106),Z2780⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1546,Z2358,Z2863⟩,⟨⟨(R u90 Z882 90),Z4100,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u106 Z1736 106),Z2473,Z3299⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3644,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u7 Z1962 7),Z2676⟩,⟨⟨Z495,Z3940,Z495,Z495⟩,(R u60 Z1382 60),(R (R (R u43 Z2193 43) u59 59) u171 171),Z2800⟩,⟨⟨(R Z709 u143 143),Z4023,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1587,(R u43 Z2383 43),Z2896⟩,⟨⟨Z924,Z4139,Z924,Z924⟩,(R Z1798 u107 107),(R u57 Z2499 57),Z3322⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3757,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2706⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R u106 Z2262 106),Z2817⟩,⟨⟨Z751,Z4043,Z751,Z751⟩,Z1636,Z2406,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z980,Z4158,Z980,Z980⟩,Z1839,Z2586,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3489,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1034,Z1889,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1198,Z2049,Z2758⟩,⟨⟨(R u6 Z644 6),(R Z3986 u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1531 u93 93),Z2329,Z2844⟩,⟨⟨(R u1 Z795 1),(R Z4084 u93 93),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1696,(R (R Z2459 u64 64) u176 176),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3581,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2657⟩,⟨⟨(R u106 Z460 106),Z3926,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u90 Z1312 90),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2784⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,Z1552,(R u106 Z2362 106),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z894 u81 81),Z4106,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1749,Z2479,Z3306⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3663,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1124 7),(R u7 Z1971 7),Z2683⟩,⟨⟨Z532,Z3944,Z532,Z532⟩,Z1392,Z2223,Z2804⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1613 u64 64) u160 160),(R u43 Z2387 43),Z2904⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4143,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1812,(R u57 Z2506 57),Z3327⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3821,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1168,Z2005,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,Z1481,Z2276,Z2821⟩,⟨⟨Z760,(R (R Z4063 u91 91) u93 93),Z760,Z760⟩,Z1640,Z2416,Z3199⟩,⟨⟨Z990,Z4164,Z990,Z990⟩,Z1846,(R (R Z2592 u113 113) u122 122),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R Z1900 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3910 u91 91),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,Z2060,Z2764⟩,⟨⟨(R u6 Z651 6),Z3990,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1537,Z2337,Z2849⟩,⟨⟨(R u1 Z811 1),(R Z4089 u93 93),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1718 u42 42),Z2463,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3611,Z161,Z161⟩,(R u70 Z1097 70),(R u70 Z1944 70),(R u60 Z2661 60)⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2788⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1560,(R u106 Z2367 106),Z2886⟩,⟨⟨Z903,Z4111,Z903,Z903⟩,(R u43 Z1760 43),Z2484,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3696,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2692⟩,⟨⟨(R Z552 u140 140),(R Z3950 u91 91),(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1396 u26 26),(R u60 (R u43 Z2231 43) 60),Z2808⟩,⟨⟨(R u71 Z729 71),(R Z4033 u91 91),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1618,Z2392,Z2909⟩,⟨⟨Z957,Z4148,Z957,Z957⟩,(R Z1825 u164 164),(R (R Z2562 u58 58) u178 178),Z3359⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3854,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1176,Z2019,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z599,Z3970,Z599,Z599⟩,Z1490,Z2283,Z2830⟩,⟨⟨Z771,(R Z4069 u91 91),Z771,Z771⟩,(R u1 Z1650 1),(R Z2429 u107 107),(R (R Z3206 u122 122) u125 125)⟩,⟨Z998,Z1850,Z2610,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),(R u6 Z1909 6),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z373 1),Z3914,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u90 (R u89 Z1296 89) 90),(R u57 (R u43 Z2078 43) 57),Z2768⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1541,(R Z2351 u42 42),Z2857⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,(R u106 Z1727 106),Z2467,Z3292⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R u60 Z2665 60)⟩,⟨⟨(R u43 Z484 43),Z3936,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u43 Z2183 43),Z2793⟩,⟨⟨(R u7 Z701 7),(R Z4017 u91 91),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1582 u91 91) u93 93),(R u106 Z2372 106),Z2891⟩,⟨⟨Z913,Z4134,Z913,Z913⟩,Z1784,(R u57 Z2490 57),Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3749,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R Z2698 u124 124)⟩,⟨⟨Z566,Z3954,Z566,Z566⟩,Z1418,Z2241,Z2812⟩,⟨⟨Z739,Z4039,Z739,Z739⟩,Z1629,Z2396,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R Z976 u148 148),Z4153,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1833,(R (R Z2567 u58 58) u178 178),Z3376⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3896,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1186,Z2028,(R Z2750 u125 125)⟩,⟨⟨Z610,Z3976,Z610,Z610⟩,(R Z1502 u26 26),(R (R Z2301 u61 61) u173 173),Z2835⟩,⟨⟨Z778,(R Z4073 u91 91),Z778,Z778⟩,(R u1 Z1658 1),(R Z2434 u107 107),Z3211⟩,⟨Z1002,Z1866,(R Z2617 u179 179),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,Z1883,Z2627⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1193,Z2043,Z2755⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1523,(R Z2326 u125 125),Z2840⟩,⟨⟨Z789,(R Z4081 u93 93),Z789,Z789⟩,(R u65 Z1679 65),Z2450,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),(R u6 Z1921 6),Z2654⟩,⟨⟨Z421,Z3923,Z421,Z421⟩,(R u90 (R u89 Z1303 89) 90),(R u106 Z2156 106),Z2781⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,Z2359,Z2869⟩,⟨⟨Z884,Z4101,Z884,Z884⟩,Z1742,Z2476,Z3300⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3645,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2677⟩,⟨⟨(R (R (R Z524 u73 73) u91 91) u107 107),Z3941,(R (R (R Z524 u73 73) u91 91) u107 107),(R (R (R Z524 u73 73) u91 91) u107 107)⟩,Z1383,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2801⟩,⟨⟨(R u71 Z714 71),Z4024,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1609 u64 64) u160 160),Z2384,Z2899⟩,⟨⟨Z931,Z4140,Z931,Z931⟩,Z1799,(R u57 Z2502 57),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3817,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2707⟩,⟨⟨Z577,Z3963,Z577,Z577⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R u106 Z2264 106),Z2818⟩,⟨⟨Z752,Z4044,Z752,Z752⟩,Z1637,Z2410,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z981,Z4160,Z981,Z981⟩,Z1841,(R (R Z2588 u113 113) u122 122),Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,(R (R (R Z1051 u69 69) u81 81) u93 93),Z1890,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,Z2051,Z2760⟩,⟨⟨(R u6 Z647 6),(R Z3987 u93 93),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1534,Z2331,Z2845⟩,⟨⟨(R u1 Z798 1),(R Z4085 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1699,(R (R Z2460 u64 64) u176 176),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3599,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R u60 Z2658 60)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3927,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R (R u90 Z1321 90) u122 122),(R u106 (R Z2165 u105 105) 106),Z2785⟩,⟨⟨Z686,Z4007,Z686,Z686⟩,Z1553,Z2363,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z898,Z4107,Z898,Z898⟩,(R u43 Z1751 43),Z2480,Z3310⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3670,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u7 Z1973 7),Z2685⟩,⟨⟨(R Z549 u140 140),Z3945,(R Z549 u140 140),(R Z549 u140 140)⟩,(R u60 Z1393 60),(R u43 Z2228 43),Z2805⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1614,(R u43 Z2388 43),Z2906⟩,⟨⟨Z951,Z4145,Z951,Z951⟩,(R Z1820 u164 164),Z2541,Z3328⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3823,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1170,Z2011,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z581,Z3967,Z581,Z581⟩,Z1483,Z2277,Z2823⟩,⟨⟨Z761,(R Z4064 u91 91),Z761,Z761⟩,(R u1 Z1644 1),Z2418,Z3200⟩,⟨⟨Z992,Z4167,Z992,Z992⟩,Z1847,(R Z2593 u122 122),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3911 u93 93),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,Z2061,Z2765⟩,⟨⟨(R u6 Z653 6),Z3991,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1538,Z2339,Z2850⟩,⟨⟨(R (R Z814 u25 25) u145 145),Z4090,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,(R u106 Z1721 106),Z2464,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,(R u70 Z1099 70),(R u70 Z1946 70),(R u60 Z2662 60)⟩,⟨⟨(R u43 Z478 43),Z3931,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R u106 Z2169 106) u122 122),Z2790⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1569,(R u106 Z2368 106),Z2887⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,(R u43 Z1763 43),Z2485,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3742,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u7 Z1978 7),(R Z2694 u124 124)⟩,⟨⟨(R Z553 u140 140),(R Z3951 u93 93),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u90 Z1412 90),(R u43 Z2232 43),Z2809⟩,⟨⟨(R u71 Z730 71),(R Z4034 u93 93),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1620,(R u43 Z2393 43),Z2910⟩,⟨⟨Z963,Z4149,Z963,Z963⟩,Z1826,(R (R Z2563 u58 58) u178 178),Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1178,Z2022,Z2729⟩,⟨⟨(R Z601 u5 5),Z3971,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,(R (R Z2297 u61 61) u173 173),Z2832⟩,⟨⟨Z772,(R Z4070 u91 91),Z772,Z772⟩,(R u1 Z1653 1),(R Z2430 u107 107),(R (R Z3207 u122 122) u125 125)⟩,⟨Z999,Z1851,Z2613,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2650⟩,⟨⟨(R u1 Z377 1),Z3915,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u90 (R u89 Z1297 89) 90),(R u57 (R u43 Z2080 43) 57),Z2770⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1543,(R Z2354 u42 42),Z2858⟩,⟨⟨(R Z866 u26 26),Z4096,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u106 Z1730 106),Z2468,Z3293⟩⟩,⟨⟨⟨Z188,Z3639,Z188,Z188⟩,Z1105,(R u70 Z1951 70),Z2666⟩,⟨⟨Z486,Z3937,Z486,Z486⟩,Z1375,(R u43 Z2185 43),Z2794⟩,⟨⟨(R u7 Z703 7),(R Z4018 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1583 u91 91) u93 93),(R u106 Z2374 106),Z2892⟩,⟨⟨Z916,Z4135,Z916,Z916⟩,(R Z1794 u107 107),(R u57 Z2493 57),Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3750,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),(R u71 Z1994 71),(R Z2699 u124 124)⟩,⟨⟨Z569,Z3955,Z569,Z569⟩,(R (R Z1426 u91 91) u124 124),(R u60 Z2242 60),Z2813⟩,⟨⟨Z745,Z4040,Z745,Z745⟩,Z1632,Z2398,Z3158⟩,⟨⟨(R Z977 u148 148),Z4154,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1835,Z2579,Z3378⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3897,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1187,Z2033,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z3977,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,(R u90 Z1518 90),(R (R Z2302 u61 61) u173 173),Z2836⟩,⟨⟨Z781,(R Z4075 u91 91),Z781,Z781⟩,(R u1 Z1659 1),Z2435,Z3231⟩,⟨Z1003,Z1869,(R (R Z2618 u59 59) u179 179),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1025 u5 5),Z1884,Z2630⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,Z1194,Z2045,Z2756⟩,⟨⟨(R u6 Z641 6),Z3982,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1525 90),(R (R Z2327 u105 105) u125 125),Z2841⟩,⟨⟨Z790,(R Z4082 u93 93),Z790,Z790⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2456 u64 64) u176 176),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),(R u6 Z1923 6),(R u60 Z2655 60)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3924,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u90 Z1307 90),(R u106 Z2158 106),Z2782⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1549,(R u106 Z2360 106),Z2875⟩,⟨⟨(R u90 Z886 90),Z4104,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1746,Z2477,Z3304⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3651,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R u7 Z1967 7),Z2679⟩,⟨⟨(R (R (R Z526 u73 73) u91 91) u107 107),Z3942,(R (R (R Z526 u73 73) u91 91) u107 107),(R (R (R Z526 u73 73) u91 91) u107 107)⟩,(R u60 Z1384 60),(R (R (R u43 Z2195 43) u59 59) u171 171),Z2802⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1610 u64 64) u160 160),Z2385,Z2902⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4141,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1800,(R u57 Z2503 57),Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3818,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,(R u71 Z2003 71),Z2710⟩,⟨⟨Z578,Z3964,Z578,Z578⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),Z2267,Z2819⟩,⟨⟨Z755,Z4046,Z755,Z755⟩,Z1638,Z2411,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z986,Z4161,Z986,Z986⟩,Z1842,(R (R Z2589 u113 113) u122 122),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1055 u69 69) u81 81) u93 93),Z1892,(R Z2643 u113 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,Z2054,Z2761⟩,⟨⟨(R u6 Z648 6),(R Z3988 u93 93),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1535,Z2332,Z2846⟩,⟨⟨(R u1 Z802 1),(R Z4086 u93 93),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1705,(R (R Z2461 u64 64) u176 176),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R u70 Z1940 70),Z2659⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3928,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1328,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2786⟩,⟨⟨(R u7 Z688 7),Z4008,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1555,Z2365,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z900,Z4108,Z900,Z900⟩,Z1752,Z2482,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z2686⟩,⟨⟨(R Z550 u140 140),Z3946,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u60 Z1394 60),(R u60 (R u43 Z2229 43) 60),Z2806⟩,⟨⟨(R u71 Z726 71),Z4030,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1616,(R u43 Z2389 43),Z2907⟩,⟨⟨Z952,Z4146,Z952,Z952⟩,(R Z1823 u164 164),Z2557,Z3351⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3824,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,Z2016,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z590,Z3968,Z590,Z590⟩,Z1484,Z2278,Z2824⟩,⟨⟨Z763,(R Z4065 u91 91),Z763,Z763⟩,(R u1 Z1647 1),Z2422,Z3204⟩,⟨Z993,Z1848,Z2594,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),(R Z1902 u69 69),Z2647⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3912 u93 93),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,Z2063,Z2766⟩,⟨⟨(R u70 Z661 70),Z3992,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1539,Z2343,Z2855⟩,⟨⟨Z845,Z4093,Z845,Z845⟩,Z1722,Z2465,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z163,Z3632,Z163,Z163⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2663⟩,⟨⟨Z480,Z3932,Z480,Z480⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u43 Z2177 43),Z2791⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1570,Z2369,Z2889⟩,⟨⟨Z907,Z4132,Z907,Z907⟩,Z1769,Z2486,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3743,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R Z2695 u124 124)⟩,⟨⟨Z564,(R Z3952 u93 93),Z564,Z564⟩,(R u90 Z1413 90),(R u60 (R u43 Z2233 43) 60),Z2810⟩,⟨⟨(R u71 Z732 71),Z4035,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1621,(R u43 Z2394 43),Z2911⟩,⟨⟨(R Z973 u148 148),Z4151,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1828,(R (R Z2565 u58 58) u178 178),Z3373⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1181,Z2023,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3972,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1496,(R (R Z2299 u61 61) u173 173),Z2833⟩,⟨⟨Z775,(R Z4071 u91 91),Z775,Z775⟩,(R u1 Z1655 1),(R Z2431 u107 107),(R Z3208 u125 125)⟩,⟨Z1000,Z1852,(R (R Z2615 u59 59) u179 179),Z3425⟩⟩⟩,⟨⟨⟨⟨Z88,Z3521,Z88,Z88⟩,(R u6 Z1071 6),(R u6 Z1915 6),Z2651⟩,⟨⟨(R u1 Z379 1),Z3916,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 (R u89 Z1298 89) 90),(R u57 Z2081 57),Z2771⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1544,(R u106 Z2356 106),Z2859⟩,⟨⟨(R Z870 u26 26),Z4097,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1731,Z2469,Z3294⟩⟩,⟨⟨⟨Z189,Z3641,Z189,Z189⟩,Z1110,Z1952,(R u60 Z2667 60)⟩,⟨⟨(R u43 Z490 43),Z3938,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1380,(R u43 Z2188 43),Z2796⟩,⟨⟨(R u7 Z704 7),Z4019,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1584 u93 93),Z2379,Z2893⟩,⟨⟨Z919,Z4136,Z919,Z919⟩,(R Z1796 u107 107),(R u57 Z2496 57),Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3752,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2700⟩,⟨⟨Z574,Z3956,Z574,Z574⟩,Z1430,(R u60 Z2243 60),Z2814⟩,⟨⟨Z746,Z4041,Z746,Z746⟩,Z1634,(R u43 Z2399 43),Z3178⟩,⟨⟨Z978,Z4156,Z978,Z978⟩,Z1836,Z2580,Z3380⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3898,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1189,Z2034,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z3978,(R (R (R Z631 u69 69) u73 73) u93 93),(R (R (R Z631 u69 69) u73 73) u93 93)⟩,(R u90 Z1519 90),Z2304,Z2837⟩,⟨⟨Z784,(R Z4076 u91 91),Z784,Z784⟩,(R Z1661 u161 161),Z2437,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1004,(R Z1874 u5 5),(R (R Z2619 u59 59) u179 179),Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388762 ok2388762)

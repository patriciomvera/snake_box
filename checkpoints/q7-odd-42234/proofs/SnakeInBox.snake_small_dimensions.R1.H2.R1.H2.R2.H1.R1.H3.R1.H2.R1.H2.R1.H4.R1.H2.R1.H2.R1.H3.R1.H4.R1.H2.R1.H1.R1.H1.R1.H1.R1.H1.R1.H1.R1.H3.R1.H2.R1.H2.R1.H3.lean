import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136905708208312) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 51133398278171)) (node (node (lf 1302663) (lf 1157563659344150720) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 14630920282) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 53332690034719)) (node (node (lf 10268893331) (lf 3309867) (lf 10268893331) (lf 10268893331)) (node (lf 3288719405) (lf 123159530176596) (lf 3288719405) (lf 3288719405)) (lf 5167996997) (lf 15369789603)) (node (node (lf 6241394717) (lf 3375457) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 51132995625029) (lf 8389501005))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 15436128358) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 9224371956933029609626)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 102266125508770) (lf 105563317338136) (lf 102266125508770) (lf 102266125508770)) (lf 11953940561512599404548) (lf 14967070927)) (node (node (lf 101715094462613) (lf 3424567) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 139653010145376) (lf 434227) (lf 434227)) (lf 15906513101) (lf 125909249589412)) (node (node (lf 1302559) (lf 3539307) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 990909030104334484) (lf 8523735119))) (node (node (node (lf 1630343) (lf 210015244501054) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 12483354682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287689374) (lf 68725987057741)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 1695943) (lf 12986944728738600517664)) (node (node (lf 7969822190145161576584) (lf 3473729) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 14966972619) (lf 9076870067985174806694)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 1108007568620961942) (lf 7449747505))) (node (node (node (lf 1286277) (lf 9408965512754617893054) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 16912539772) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557105825) (lf 123709890928845)) (node (node (lf 117110136283283) (lf 3375389) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 118761216049288) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 3375445) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 5704933443) (lf 6644391979)) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (lf 95509714830349899919622172) (lf 16711884953) (lf 1859763)))) (node (node (node (node (lf 548899) (lf 16980599003) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 12765570287955625001034)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 828759099802173576) (lf 15302008932) (lf 828759099802173576) (lf 828759099802173576)) (lf 15235326147) (lf 69825364451359)) (node (node (lf 1253401) (lf 3522863) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (lf 6241787981) (lf 1876069)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120764072) (lf 12544200349672429731908) (lf 139104127590573))) (node (node (node (lf 565253) (lf 141304224653533) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 53332555817045)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 125354526933016) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 101715094462601) (lf 3391803) (lf 101715094462601) (lf 101715094462601)) (node (lf 483379) (lf 139653278580836) (lf 483379) (lf 483379)) (lf 1695823) (lf 6913024039)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 14967054535) (lf 8523735119))) (node (node (node (lf 11342651529) (lf 141304358985951) (lf 11342651529) (lf 11342651529)) (node (lf 2751782947) (lf 14228185172) (lf 2751782947) (lf 2751782947)) (lf 35738356260897) (lf 105180088500219139439820828)) (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 123710025212121)) (node (node (lf 50029859676187) (lf 3178821) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 16040845519) (lf 991335)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 53332287332377) (lf 811091))) (node (node (node (lf 1679517) (lf 141304358969569) (lf 1679517) (lf 1679517)) (node (lf 3288670247) (lf 10201735192) (lf 3288670247) (lf 3288670247)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 117110136348821) (lf 3277089) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 6107553867) (lf 1859683)) (node (node (lf 120409073868947) (lf 3539285) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464486) (lf 12470404363979179180050) (lf 1630362445313294378)) (node (node (lf 106113677893785) (lf 3539327) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 16711885013) (lf 16712130791)))) (node (node (node (node (lf 1597573) (lf 16846119099) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 3959791659) (lf 16644186232) (lf 3959791659) (lf 3959791659)) (lf 14161633475) (lf 123710025195727)) (node (node (lf 48930482233365) (lf 3375413) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (lf 7315628109) (lf 55531981545509)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 12544200349672429617172) (lf 138554371571884))) (node (node (node (lf 1613957) (lf 1153060609606910140) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 1187975) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 51133398294605)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 1843297)) (node (node (lf 119307817394325) (lf 3178813) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 135805726941383)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 14967005335) (lf 140203773452463))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 6912532515) (lf 15033491552) (lf 6912532515) (lf 6912532515)) (lf 1441187619047604256) (lf 123709890977997)) (node (node (lf 46732801187861) (lf 3408153) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 13356277897) (lf 141302345490649)) (node (node (lf 50031738707987) (lf 3162439) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 6510223439) (lf 827433)) (node (node (lf 53330676293663) (lf 3391869) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 1777877) (lf 2056439))) (node (node (node (lf 385041) (lf 141304224751809) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 12080783412) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 6778806307)) (node (node (lf 981886983818403986) (lf 3490139) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149972701069334) (lf 14295916691) (lf 1024109)) (node (node (lf 7084274890716363292816) (lf 1106053) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 15101272217) (lf 2023655)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 15033475168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592287) (lf 122610245066907)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 17114603743)) (node (node (lf 10330573015638421454856) (lf 3506485) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 864788446912544912) (lf 125359358771296) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832738507) (lf 125909316706469)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 121510330671253) (lf 1040495))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 11275395112) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 116559507521576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 53332555800609)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 14027448519) (lf 1108016365720846502)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 1108007568621060294) (lf 139654017433774))) (node (node (node (lf 9887797121271134814212) (lf 9445881521099734106302) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 15436144742) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 139103053766869)) (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 972891882010476680) (lf 141302345474257)) (node (node (lf 87421711769747) (lf 3244363) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 15101206733) (lf 7315677259)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 16711950553) (lf 2056419))) (node (node (node (lf 9961593105864873607174) (lf 1157564759124410560) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 12886089792) (lf 101716168335497) (lf 101716168335497)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 2080579607) (lf 3211559) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 811075)) (node (node (lf 4093878299) (lf 3162463) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 14698569923) (lf 8389501005)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 52233044189267) (lf 141303956054201))))) (node (node (node (node (node (lf 548871) (lf 1153058410315055288) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 52232909905995)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 828759099802173604) (lf 15033171985) (lf 828759099802173604) (lf 828759099802173604)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 10671562903) (lf 3457325) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 125358553464916) (lf 35737416622121) (lf 35737416622121)) (lf 6241755211) (lf 15504007363)) (node (node (lf 4093878293) (lf 3408225) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 46734814781461) (lf 8389500973))) (node (node (node (lf 73733) (lf 141304224768237) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 9224362949183415074970)) (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 17114587355)) (node (node (lf 88520954929289) (lf 3506487) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 8523735087))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 12885426183) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019871287591070) (lf 68725987057693)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 12986944728738600452128)) (node (node (lf 7969822190145161560200) (lf 3522881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136125476) (lf 16040714443) (lf 843877)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 1108007568218308758) (lf 893009))) (node (node (node (lf 1417349) (lf 141304359002361) (lf 1417349) (lf 1417349)) (node (lf 1035923583015338118) (lf 17046683655) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197728433) (lf 139103322218709)) (node (node (lf 99516339658901) (lf 3522845) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (lf 4228276247) (lf 5704933395) (lf 1630363545496207434)) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (lf 95509714816837451367415836) (lf 15101272277) (lf 1728691)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980598971) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 12885426181) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 12765570287955625000986)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 828759099802157192) (lf 15435874321) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624729795) (lf 12913153249393756454942)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362477613) (lf 139652204838996) (lf 4362477613) (lf 4362477613)) (lf 7315529805) (lf 6778806309)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764056) (lf 12544200349672429731860) (lf 138554371768524))) (node (node (node (lf 1122437) (lf 141304224653501) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 53332555817037)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 126454038577176) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 17114587343)) (node (node (lf 119307280507017) (lf 3440955) (lf 119307280507017) (lf 119307280507017)) (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 6376005711) (lf 7449927719)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 16577667271) (lf 8523735087))) (node (node (node (lf 6198790635083801870468) (lf 141304358953199) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 14630469639) (lf 3154452519) (lf 3154452519)) (lf 35738356162593) (lf 105181121531399715726917660)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 105565196386356) (lf 15906218149) (lf 15906218149)) (lf 15503843527) (lf 141302345490653)) (node (node (lf 50029725442067) (lf 3195205) (lf 50029725442067) (lf 50029725442067)) (lf 1387141674136010772) (lf 8781650092566125297862) (lf 843817)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 66526426865689) (lf 811059))) (node (node (node (lf 1679533) (lf 141304358969537) (lf 1679533) (lf 1679533)) (node (lf 3288670245) (lf 11274616849) (lf 3288670245) (lf 3288670245)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 6641530511650192507012) (lf 3293473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 6107521091) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3359067) (lf 837756402579759250) (lf 837756402579759250)) (lf 170428463464470) (lf 1745107) (lf 1630363544824922154)) (node (node (lf 123705863938201) (lf 57349) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 14564368537) (lf 2040055)))) (node (node (node (node (lf 1204359) (lf 1144052860663316666) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 122610379350171)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 3959808043) (lf 16912449553) (lf 3959808043) (lf 3959808043)) (lf 8338874188302428700867) (lf 140202833862875)) (node (node (lf 10330320810210796666888) (lf 3391797) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783081) (lf 136354072559706) (lf 106114751783081) (lf 106114751783081)) (lf 100344827939109294114947140) (lf 7315693605)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 121510330785941) (lf 1135037413527748780))) (node (node (node (lf 73735) (lf 1153060609606779068) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 10200743943) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 68725718605909)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 98967321215016) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 53332690051161)) (node (node (lf 101715094446217) (lf 3195197) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 14161600663) (lf 139654017630414))) (node (node (node (lf 237573) (lf 140204578824415) (lf 237573) (lf 237573)) (node (lf 6912598055) (lf 15301640199) (lf 6912598055) (lf 6912598055)) (lf 1441187618913386528) (lf 139103322218715)) (node (node (lf 83417800140907063963435012) (lf 3424537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 14564253833) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 6510223437) (lf 8120999977)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 16711885013) (lf 2023651))) (node (node (node (lf 647185) (lf 141304224555201) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 12482723857) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 843875)) (node (node (lf 1286173) (lf 3178845) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 1794259) (lf 893005)) (node (node (lf 8264866511433774596240) (lf 139269) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021037) (lf 136904298930329) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 208915598639164) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 15301640197) (lf 1351717) (lf 1351717)) (lf 8523358271) (lf 9224371956933029675210)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 92369177608216) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 15101321375)) (node (node (lf 10330573015638421438472) (lf 3522869) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864788446912512144) (lf 126458870415456) (lf 864788446912512144) (lf 864788446912512144)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3441003) (lf 14832345237) (lf 14832345237)) (lf 33539064422427) (lf 990910679573217476) (lf 909391))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 12080021511) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 53332555767885)) (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 1468216364241534982) (lf 53332555735073)) (node (node (lf 7969714099905612644488) (lf 3375425) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 14966989007) (lf 1071983720075411622)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 999917878626533526) (lf 909421))) (node (node (node (lf 1286289) (lf 9445881521099733975230) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (lf 114362498449544) (lf 141302345441441)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 1008921229322190992) (lf 7315677227)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311901) (lf 15101272217) (lf 2056403))) (node (node (node (lf 1302673) (lf 9482770506747171569856) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 14227767313) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 1826911)) (node (node (lf 2080563219) (lf 3309863) (lf 2080563219) (lf 2080563219)) (node (lf 8781505959783715651750) (lf 138551351017536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119860459299010) (lf 811043)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 14698569875) (lf 8389500973)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 52233044189259) (lf 140754200477912))))) (node (node (node (node (node (lf 286739) (lf 140754200232120) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 7084401006900703232156) (lf 52232909905947)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 15033573472) (lf 792726454291169416) (lf 792726454291169416)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 10671546515) (lf 3522861) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 126458065109076) (lf 3288719401) (lf 3288719401)) (lf 7315497035) (lf 15504007331)) (node (node (lf 6241361941) (lf 3440993) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 51133264076821) (lf 68726792429613))) (node (node (node (lf 172037) (lf 141304224768221) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 9224371956382669815962)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 14295802051) (lf 14967070879)) (node (node (lf 101715631349911) (lf 3522871) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 129757741613220)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 14967054547) (lf 8523735143))) (node (node (node (lf 9739988966106397196292) (lf 1720444884026638398) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113757855876) (lf 12886007872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196232862) (lf 68725718556749)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 1892551) (lf 12986944728738332016672)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (lf 1387141674136125460) (lf 14966972615) (lf 8121016421)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 1777753) (lf 663601))) (node (node (node (lf 1679493) (lf 141304359002337) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 43435877294147) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (lf 4228177943) (lf 6107586627) (lf 1630363545496207402)) (node (node (lf 123705863954585) (lf 3473791) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 136904298930389) (lf 1126035161941164210)))) (node (node (node (node (lf 1204357) (lf 17114816731) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 12885991488) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 3260675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 14161600707) (lf 12913288357932668928030)) (node (node (lf 48929945346069) (lf 3211569) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362477609) (lf 123159932829786) (lf 4362477609) (lf 4362477609)) (lf 6241755205) (lf 59930162520133)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 1116994424494424216) (lf 12544182333624451366932) (lf 138554371768492))) (node (node (node (lf 1220741) (lf 141304224522429) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 68725987057755)) (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 17114587295)) (node (node (lf 119309428007063) (lf 3506491) (lf 119309428007063) (lf 119309428007063)) (node (lf 417811) (lf 138553901154406) (lf 417811) (lf 417811)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 4228112411) (lf 3539313) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 16577667223) (lf 69826438291535))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 6912548903) (lf 14630838362) (lf 6912548903) (lf 6912548903)) (lf 1441187619047702576) (lf 105181121517887267174711324)) (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 123710025212065)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995749) (lf 1712209) (lf 8121016361)) (node (node (lf 35736342749209) (lf 3219847) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 66526963769369) (lf 679987))) (node (node (node (lf 918828892453732484) (lf 141304358772929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 11275477032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 7822122132367603810436) (lf 3457315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 827491)) (node (node (lf 981871590655615122) (lf 3391835) (lf 981871590655615122) (lf 981871590655615122)) (lf 170427658059798) (lf 14698586323) (lf 1941613)) (node (node (lf 123708011454621) (lf 1105925) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 136903762026649) (lf 17114783975)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 14630821978) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 121510733439131)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 3959775267) (lf 16912621692) (lf 3959775267) (lf 3959775267)) (lf 1613893) (lf 123710025195679)) (node (node (lf 10330573015638421454868) (lf 3424565) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106114751766697) (lf 138553095848026) (lf 106114751766697) (lf 106114751766697)) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 188423) (lf 1139548160517701820) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 10201653272) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 51133398294557)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 119309428007061) (lf 3277117) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (lf 7449862223) (lf 135805189808295)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 14966907031) (lf 139654017630382))) (node (node (node (lf 630789) (lf 140204310388927) (lf 630789) (lf 630789)) (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 14027366537) (lf 141302345490593)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 14027448525) (lf 991273)) (node (node (lf 53328528777241) (lf 3441021) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 14564368537) (lf 2023635))) (node (node (node (lf 385031) (lf 141303956119745) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 12483436602) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 106115288703129) (lf 1728707) (lf 892973)) (node (node (lf 8265006124671624773776) (lf 1187845) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021021) (lf 16711884953) (lf 25233924184)))) (node (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 15301910628) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 8191345281055680184474)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 88520954929301) (lf 3359031) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446778294416) (lf 136354475212896) (lf 864788446778294416) (lf 864788446778294416)) (lf 14027432133) (lf 129757741859012)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 990910679573217428) (lf 909359))) (node (node (node (lf 1237127) (lf 210015244632158) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 12080701492) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 68725987057749)) (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 1630403) (lf 53332287299617)) (node (node (lf 7969822190145161576596) (lf 3408193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 16040730831) (lf 1108012517094375590)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 1108007568621060246) (lf 7449976881))) (node (node (node (lf 1417361) (lf 9445881521099197104318) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 16644104312) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (lf 118760544960648) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 3391821) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 1728595) (lf 7449894987)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810925) (lf 2040025) (lf 2056371))) (node (node (node (lf 1433745) (lf 1157564759124213952) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 14228267092) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 10256524826167014998022) (lf 3457321) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 15504023779)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 1744981) (lf 8389501029)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 52233044189211) (lf 140754200477880))))) (node (node (node (node (node (lf 548883) (lf 17114833147) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401632412) (lf 52232909840411)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 828755251310133384) (lf 15301640209) (lf 828755251310133384) (lf 828755251310133384)) (lf 14161584323) (lf 69825364451407)) (node (node (lf 711652314142883974) (lf 3440943) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362477615) (lf 136353669906516) (lf 4362477615) (lf 4362477615)) (lf 5436448837) (lf 1035953273856082082)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (lf 864792845361676440) (lf 48933972254741) (lf 139104127590605))) (node (node (node (lf 303109) (lf 139105067180253) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 1810525)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 123155503644696) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3359035) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 138553766936676) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 1892455)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 14564352199) (lf 7449927759))) (node (node (node (lf 9740061023700435124228) (lf 141304358985967) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3162391) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 139649252048936) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 12986944727638820388896)) (node (node (lf 32437673631771) (lf 3457347) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 16040714439) (lf 6913040425)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 66526963769429) (lf 1657385143260282928))) (node (node (node (lf 1417373) (lf 141304359002305) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 10200743953) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 6107537483) (lf 9445746396616225063072)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 6107586579) (lf 1630363545496010794)) (node (node (lf 123708011454623) (lf 3506559) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 123709622493337) (lf 17114800375)))) (node (node (node (node (lf 1335429) (lf 17114816699) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 14227767301) (lf 15235063971) (lf 15235063971)) (lf 4362592315) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 3154485291) (lf 16643981329) (lf 3154485291) (lf 3154485291)) (lf 15235342531) (lf 15101321435)) (node (node (lf 48930482233367) (lf 3244337) (lf 48930482233367) (lf 48930482233367)) (node (lf 91880723694654925561987088) (lf 125358956118106) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 1116998273120665752) (lf 12544200348022960848916) (lf 130307430383788))) (node (node (node (lf 1351813) (lf 1153060609606910172) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 1187847) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 53332555816989)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 9371954918371161129118)) (node (node (lf 88520954912905) (lf 3522875) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 127008828350631)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 14967005383) (lf 140203773452495))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 15033171975) (lf 56628003266595) (lf 56628003266595)) (lf 1441187619047702560) (lf 123709890978005)) (node (node (lf 46732801155093) (lf 3375385) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 123710025179345)) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 53331750412365) (lf 991333)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 15101272277) (lf 203416228479026))) (node (node (node (lf 253969) (lf 141304224751841) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 12080021521) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 7822230218758660702340) (lf 3178789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 6778806339)) (node (node (lf 981886983952629915) (lf 3440987) (lf 981886983952629915) (lf 981886983952629915)) (lf 170428463366166) (lf 14295916739) (lf 893029)) (node (node (lf 123708011454617) (lf 1089543) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 16711950553) (lf 2089207)))) (node (node (node (node (lf 1597575) (lf 208915598770268) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 15033171973) (lf 15235113123) (lf 15235113123)) (lf 4362592303) (lf 121510733373595)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 17046683665) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 15101321423)) (node (node (lf 10330573011789929414664) (lf 3473717) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 797232803100295312) (lf 139652607492186) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 130307497681061)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 121510599237781) (lf 909415))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 11274616839) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 53332690018337)) (node (node (lf 101715631349897) (lf 3309885) (lf 101715631349897) (lf 101715631349897)) (lf 12148170899) (lf 14027448523) (lf 1108016365720846534)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 16577519767) (lf 131407076245678))) (node (node (node (lf 630813) (lf 9445881521099734106334) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 121510733455565)) (node (node (lf 86321931657363) (lf 3522841) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 118761216065732) (lf 141302345474265)) (node (node (lf 10404369013426501148690) (lf 3195211) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571364) (lf 15101206735) (lf 7449976875)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 1843417) (lf 2023603))) (node (node (node (lf 385055) (lf 1157564759124410592) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 12885426193) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 1677910035) (lf 3162407) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 6913024035)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 1728659) (lf 8389501029)) (node (node (lf 8265006124671624741008) (lf 1089553) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138605) (lf 1794139) (lf 141303956299961)))) (node (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 15435874309) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956063) (lf 9224371956933029675162)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 95669055742114) (lf 102264782405656) (lf 95669055742114) (lf 95669055742114)) (lf 11953868503918561476612) (lf 140202833862815)) (node (node (lf 84122774184073) (lf 3408183) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 129757741858980)) (node (node (lf 8117414157133615939732) (lf 3506539) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 972894631594852500) (lf 8523735143))) (node (node (node (lf 1368199) (lf 210015244632126) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 12482723847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689390) (lf 53332555767837)) (node (node (lf 7748434236364146507923) (lf 3178773) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 12986944728738600517712)) (node (node (lf 7969822186296669536392) (lf 3440961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 13893198023) (lf 1108016365720617126)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 1108004269683425430) (lf 909393))) (node (node (node (lf 1679505) (lf 9445881518900173848766) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 16912449543) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 118761216065672) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 3227987) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 6107603027) (lf 7449894955)) (node (node (lf 87046201075363972919820304) (lf 3383707) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810909) (lf 1777817) (lf 1859795))) (node (node (node (lf 1695889) (lf 1157564758855778496) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 14630469649) (lf 101716168319113) (lf 101716168319113)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 119860995244116) (lf 26941189365801) (lf 26941189365801)) (lf 5436448843) (lf 15369789635)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 48933972369429) (lf 7315693645)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 51133398278219) (lf 1153058410315055288))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac2ee87eb0052009c0128c2d141e18f42c88967113624644008377140630be1908346985b1fac5d38bb50cf6131450f879f1082278c44b8921132a30c24c6c5dd0fd6043c0128023131a28ac4348863142e289c0ec811b11a6225c49f8c72931b043c07a898d141e1fac6168a1718fe30bc4b04c7f8052009464f4c2d8052009401181d90236233c468889f112a27744b185910c52284c2b98c2d0b7926363f5810f01ea15ac5d385bf0cf615ac0148027004a008c2628a1f1082277444f88cf131a046c0ec8a1710de1b2c513859b0966286c375877d0e292f0e0b483bc821f043c5e18a2298eb0fec4194bc381ea31fa087c10f1416171407a8c770fd6171443a8a17178631c650f874b193130c63f58bb50972326c64247ad8f5a20f23dec67b0d0e331c2de410f98ea1fac08785c501ea009c01287bd083628ac618886918e2287c50b8a270b92283c5d386a3142618b43a589ff17ce280c1eb834b18cb2d4440d47bd8fd6171401380250f7a28ac6188c71143e289c3a589ff17ce280c1eb844f19520d2a3decccb14060c846328a1710de1ef45134c658fd6009c01285c9141e2e9c33d8c6499971fac2e28ccb13fe0c34228893b185f227c4ee8c2e999717145f34cc98d06210a663c57314253316259871c96a32d4448a4cc396a22592655c8b5195533063558cbf8f5e215a65ec6fd1977131439b4bd58e8a2f5265cc83d196f2f5c4c04cb599422342659c67f0d8132c617a808c995f225c4c24cad8f4232ae3d1807896eb2dd44ee4ca9994224f2653c6830d8a14b6296883c994b0ddc3ff4ca391aa226c4e387f49943274c4894c9f8b1a30cc2ae8a13193b1a3c2de4c6d8fd630a2618c5c518621714636498f93a6263a64dcbb5098a287c1268c9993fe325e1c08800992b046c649c9c71923262446a4c8f8fd632362e98be699171fac5d34c89977a20fa618ca0f0b9230c450b4bc38b922f0a617c7eb1772210450f867b185d321e3d2872c990b0da43e5872c990712bc2cd4c81923a277c49d4c758fd631d263fc5cb141e301c6024c7d912e2702602cbb5098a3012639c44f08a20f5c501830d18e523664e588d898f70efc2274c799382270c49f4c778fd61fea63ac5c50ff531ce5f389fe98e321944318a170b9a288a637c1c7088531b62b58c6b898a16fa634c7a9107d319e03c8155116a236e4e688da98cb0d1c630cc611221318e3d2883c98c3227c4ee884098bf09b44ff4c5d87e20eda62dc3550e451ef6013802507ae0d2c4888913122a227c44a889713ba24f44ea883f089a1ef440c4c598b361f6c4174c57896a01b262ac3c71035314e44c88fc895312a42cd4c518f1201b2627c7ef1829313625e85be989718f42c84c4990d6311e3f58c4587021ff2621c53f09ed31064df8c3f93a6274261ec8670fea289c4df8c3b8c5a22544e8881a98731fac2ec8c3790ea1fea61ac5d3100130ce0148025176d30c634c8c2f898a1702616c67b108130ae1bb87fc985317743fd4c278fd630962ee8be698472d8c4884c219012187a60fc5d9183b1fac43487fa983719fc4204c198ad6076450b88410b9e305e33d85bc982b15ac2e786990b79304e35285c297f300a401289bd137e227c44a89dd12c61634507856b0b9e16f433d869917f130463ca8738981715b46054c0f913e30364ee883e9817193c30f4c09913a246a603c7f1180b1d2450f4bff97fe258a601c3471803244c5ffc89517fb26fc3fa4bfb87fa01b25fcc84114552fde44d896697eb21c43ff4bf3868e2fc64b3898912312fbe1c08bea97db274c4b14beb8fd62fa62ee880097cf0dec4004be587ae2e925f1c79f174a20fa5f0c9bd113e27745dc4bdf8fb220c25eec80710612f6e41f8bd9937a2f5e4ef89dc97ab286c4f6802104760d5c3f08337066a1c84253801e97a71a8c2e14bd18c5a206a5e7c9dd113e2f364de87f497970e8c493c89f124d2f26433882e978f0c8c5e2c027004a0d1a5e1ca0f178313145da4bbf8bd21fea5dec9c313c52eee262873c92a726ec4a94bb98f4a20fa5dbc55f0b192ed62b585d10b7d2e265c489129767157c5074bb1900e219c5d7c3fb10612eb63f884c50bba1cf43ef85be97570c8c1e6834297531e043c18058972314645c84ba78ad6174c2de4ba5864227744f1889f112e244449d8921068a113c085836a972f151c5cb4ba38f62151c0464ba18dda1dbc3b24b9f8fd21f925cec6ed0eee1d8a5cdc9cf1733277c4cb4b9785f202325cac705003d2e3e37f8b8e97271e5c58d4b918a3620ba5c7c701003d2e3621d843901192e2e38087e49713274c4df4b87954e033c5684b8584a2094c5abcb5700152e0e1a1821b0e452e063f7843b0d5a21825bfc19d076d2df60b4861e96f717142dc4b798d521a9c0464b77912a244c1a24b75913e25825b9c65d00d92dc619c833b003d2dbe2ef85be96db22d45b5c059111322244544b699106002a5b3c00b00b2220c4e588a696cb26f45b1c9df12392d86212883e96bf1df45aec3d710312d6e26285b896b313d42494b5780f2221c4e688b496ab22d403c4b53902e2d4644b89d4969f15d42bb801e969b096439e4b4b81ce167a5a4c23b0e412d1e3a48ad4968b1d245824b438966166a5a0cb3b167f2c9459ec74316552cee3a78b398e922c8a59bc02d016206340b5807b00d9) (q (ReplayFast.packedGroup 6 0x2f4a6a3c807105d351638387e4928727a4227889d913a250a6a1c5f514d1350640788589a7f0ca41b54d3d881a109423683eb14e934ee1b48d3984ce113269bc40f06d534d65428d338c7a205a698c76d106934be2b0856316cd2d965b2836a9a5b1e3c41a4c0d88363032695c335066e007a48ec91d13be233a694c7771031349e19487ce9a131d3c6844d25883632261b48c891241348e4158d2190160ed268fc00b11f2221e4e688869a3b027c04c8d1b898a136a68cc1d908a52db65b680789a2f0acc15684529a2b0c841b54d138ed61d9428284ec9a23074420c84509a1f0dec1454d0d81960d12685c3c1089d34262ee8a909a0f0c8c1e083429a0b1e946024d038c521622680c67b0c3d229e453805899ff17143fa4cfd803a13da67dc3d719f3206c67bcc410fe933d63fa8b538ee22d4c4e04cf3819e162a5b4c83f081a0ed2442c88516d133c63bb881699df0f5c40d4ced819e0d12675c291052a182c304814d02a213ac2738b6699d3121428b84b699cf15b430f4ce59036273c671c89f13ba2d82670c0b9020d2fee1ff8bfa99bf148428e871c99bb097439e4cdb8ae615ac33b4cd9898a2d02669ccd319af199c3c3882e99a731446694cd583da19a43704cd3905e20c43348bfa99a3215c42d8437172d333e3a584c516551e4e293806d0cd21e4a666c523096d32b665187870f1232b2665ca21143a331e37e8720995b265c03683ff1065328e417883107fa265a64fc80710122ccc5b9c67f1625265e32f8b728c07207c4e7889f132e26bc3b186030f9d32761bf81ef0281326e1fd83589933130c39b4c858fbe167a63fc4a70e41317e44a89830d8130f612b8286983308241ab4c1580920502603c2c900d9301620d883e98070df43ff4bf997da16425eac82b0e3d27ce40b896797ae273a44dca2311361fac02989fb126717843fd49138eda1f1a44dca2311361fac02988bd13f5226e02989fb0bc224cc50180f5004e00941c18385141627fc19083471222244c48a8919113e225444b889b13ba24f44ea896713e6285c4378869144e28ac1eb830d083611324f9c7eb005200944f98ba70b7a283c2ae85730b1e18a450949f38cf627b451588630d46289c50983d717a127b620d884092f317d440249338fd6014c4fd88fd86fa22f62f08800913327344994363878e043e3b8881880a7014c1b18a23021e1ef601380250642300a296c55d0b850156295852c80a703d408783631446280c07c80550f7a009401180530fe21fbc50f8a2b1946046c0e5810f06c6288c50587f5137a271444f889913ba23f45ea8bb880a703d408783631446280c07c80550f7a282c0298a2b117a289c1fd88071066189c4bc8029004a1fd44df889512c630f4642497987f627b245ec979142e1fd44df889512c622f24bcc7f5137e22544b18c4b17f1014e501805500a5192e26284de80a7008c01283631446043c07a80f90f7a282c651811b0396014c4f987f5137a26fc4e2889f112a22644ee896311fa2f5441f88410a6a192c0ef88e5110a25e43458c3317f330145074bd5804e008c2068365084a281c1f2846d08d60bf41b98c5e93db1d345ea89fe8f7b1ef43f887ef143e28ac20d89ea91ab13142e147bd804a008c3fa89bf138e225444d896311aa046c0ec8a170f7a28ac45ec5d718291ef601180250fea271c44d88d50236076450b89bf112a258c4de889f13ba247420d8bf918321f345078c33117901561b18a23021e03d402a8a0b0f7a289c43388731456285c60389ed0fe930f65e08a1e93db009401189bd137e271c44f8895113627744b188d50236192c63847bd94160d8c5118a03021e03d44fa89ed004a008c3fa89bf138e225444d896311aa046c0e587bd14561fbc4368a171896283c2b585d1176a13042de84c510a21a8c3568a1f142602343a68c3d13fe0efc1b9831308cd312e014802518952f8619983e506ad1ef61b18a23021e282c50187bd0fe2287c4f584250e9a281c4ff83e517ab0dcc5ea49eb97c21fd23dec023004a0d8c511810f0fea271c44d88d5023626f444f89dd01f203d402989f313d631fc50b81df11ca22144598c99107e20f421580790bae1ef264cc9f313d632b263fc83906c6205435888768c9700a4012867b0d6a19fc2c88a13141e15cc2e885bc80ab0d8c51180f9021e03d463f8a2700aa014c4f98029004a008c4f587f5137a26fc4e3889f112a226c4ee896311aa046c0ec8a1710ca28ac20d8841107e14d43cf87a3143e01e43f888b31832221450789730b2230cc3254c7f9446009401187f5138e226c46a811b03b2285c2eb8c7e917b27cc4f5841b107e21041b485350d160b844bf889380f2224c45e4c7f8046009451187f5138e226c46a811b03b2285c4df889512c620542238879182b1fbc60a8c7f141d32162c88a0e98e7227c4ee8c718f3220f2618c573193930b64b189d313050d8e2ee8362931b1f342c6436398ee17744c687eb021e03d40148025185a282c43a8871142e289c6188a0f0c7a16444b3889b12322004013802506ee280c1b1834698631fac2b585bf098a31c2616c7eb021e03d40148025004630b4515886910c6285c51381d9023623444698895112e258c4c28c31174e312c5074c318cf61a8c360862d142530b620d898d821e03d44c68a0b10ea21c44358a17144e) (ReplayFast.packedGroup 6 0x367e6e18e270c9e2a146dc8a910d921fac2b985bd00f628c403f805f1b3e29a40838e2b153238ce4068dfc9c5715cc03f805f1c5638c62128e2d9c5a29d2717c44f19020daa716c8111b7938ae3f58799107e27744ef893b10020ddc1bd8a7914da38a60ec830d08a1389e3648db915222a5404f809b00b6017c31386790dca21a443a8a9914f2106c712c799113e20fa711c3211c3a33ba710c48f1a9537d62e88df49c3f10346e24e1d93aa24841b54e1b81c20d6270cc945124936e66f185d11b7238363f88dbe9b7336e47064d099a122a226dcc7490e9e36e270ac40d013a026c212841b14ea29e41f58467025a3812706cdc31c1a20242b98e150fca1b246e185730b86378c03d8a310bbe338244bc6c9112e216a70bc23b050138562628dbe9c2702ec0b54e11819e1642707c7c108a138366f1805b00be175c33c4e0b8fe2006c26481070b8538264fc8a311a561f92703c40d107d381603d8a311c07041c6708e01816e0eda6ffc1071bfb006c05b8d4a9bf71d3c5484d3d813a026c69e4bbd8f3e1f3c41e8bbd136537b633f8c709b87370c6f68df9951237de3a18d7e9bcf096439c4dc39b86379c02d805f1bca19da6fac56b0fe22d6a6f9c41b1a2937c64ef89dd1bdf1e6441f4de79bce37b65488dc31bc7027c04c87491bc537ae40388b69bd3201c42b49a9935626a26f3c7eb1b86016c02f87fb10de19c46f2c4b31b2d378e3258a8c9bc31fbc2dc4ddf94da0de45384ddd8ad616e26e1c5d71b85376e37e8b489bb312542c44dd7882a20fa45bc7ef10ad217e45b807890bb21743e8885e9b87016c02f85d10ce1370665b86c09b7735341b549879312261a44ac89513a2364a6dccdc3151936863fa8a90971f15b4364807f00be36f451889f9172a2a343a18b8f1511225e40786c900be017402d8da11b82218c3f3886b10d22a544308a790cea19e43c888970fc236ec1db48978ee215b43138a3113f21f9418f8b71066629c41eb882113aa225c48a8345018236e45448d091bab12942cf4dc18fde37026e9cb9b0ec9373e1ac835d1b9b08ec1c74dc19b42203c364807d00f6017402d88611b820ed41db8dbb02da006414f4dbb8c2a05a46dd87e49b832a44518805f00ba27e43f08b711b8221943c88dcc9b832a446e088291b9d374614f83b89b9f28c44fc8b710fc237366e38dcb8e9e2a226e4c4bf0925371e253871c9b8b03d41b54dc180be016c33c8a3113f22dc43f0805f00ba1e443a78a891b7312b438e4da1901e1b24518805f00ba016c4fc882d1b421f843f18b7106660eb4205886b10da2a4433a8625090a1e443a7871d15113686416880f0d9201fc02f805d00b63684205886b10da2a4433c86750ada37146e04da1905a0efc6dc8869152236846e2c7ed1b7f1d245464da1901e1b2403f805f00b621846d086771b7e017c02d8cda9b432a5454886271036274444a89bf1b41370e37e8a889b7320b440786c900fe017c02d86790cea15b46dc87e71b8321846dfc7e51b7636f600d81691a9536ee03f807d172a1eda6dcc82d07ca22026dbc7ef0b7936d614f83b49b3f026c04c85e906fa367a6d9c55d0fc936c6313881a9b5f17ac0a14dad879a206a6d0c09f01321fd43a785c51b4136ae44a89d119dd36a603d8a31024202bc0834da7903608946c6c9db18120d0a364cd8d0d9219ec3138a991b2a2a526d2c81718e6273a6d1c333076d368627084b31511367e07381429b3b259c40d4d9b902e36664b3883c9b2f027c04c84e09b2b31c444fc9dd113e273c6c9c771102d3646360881b1b1f30fc4c146c98d9201fc03d86590cc61aba6c6c6990d92016c02f86a30cea362c548809f0132174427084df09662cee2628b3a9b171fbc4318bbe9b130c841a14d8781c20d72657c5cd195d361662f87e48d93017c02d86c90d321a8c3384d778bc2300a6b3c5c70fe91b263648a851ace189c54c8a7d0cf635dc5488d838b8e36063fa8c73137935de6bb8d7f951a35f604f80991af713142ee84de9aef35dc3a48d7997d62a426bbc79f107a277444f89811aee29c46bc8749152135e61be837714d229e46adc5c91ab535de3cf883d13ba227c488809d01320c843a48a910fd617743fd887114f235cc123824d14da0e141428a690436327606783468d931b243658c9d1aeb31dc5484d73883627b46b6c3691a9b278c490c9c3124126564e18994993b189c53e8a990d1e2a042af8d6d14e21b246a68a791ae229a404f809909be13142da8a8d193a1d345364d718b96033c6b4cbff0b1535363478a8114fa157c364867b0c4e35346b44d6d8d1e2a0453e86cb0d92359c3138d6c9adf027404d807d00f611142364d6d9532157c33d809d013635a444f89dd13da210453c840d07f611b26b4c9bd1ad2258404f809b0132137c27085b5092a04ec060858e9ad7172c3fa4d698fea172c5344d6780be016c33c868f0ced35961e083a49ac701744fc820d047d349e69383691362274c48f49af913e26bc3e74c5f8032006c383496398be258a5caca3113f21c0c5ca4caf83b21fd43608caf1381358620688409abf0efc40d4d5d88360dba6adc1d90d81356614f83bc9aaf15ec0b54d558cb2186a6a9c3bf106935461bd87fc9a9f202432988329a9b227c4ee89ec9a9713dc3124d499016202453a8a811837105460d4bd38fde))) (q (q (ReplayFast.packedGroup 6 0x284453e8a4913ba3b6c5f78b070e9e2c0c4e88e77062a0c4c433884b1dc32de465e4ed18b9a33da65ec6fd175232f46634b798dfa08bc1378e7d0e7927465808bef160e1d3c5818edb0dfa292453e8a1106fe2a8c2e687f51382270c4f189d1161621dc5d487870f1220a40368c710cf619fc57f8161098a2d3c30f49d197de2c1c3a78b0306fe2a8c2e687f5137e274c4e88edb0dfa27745248a7d1422219c3d7884d0f622c240468d930c4e18b457f816717522de428d86209cef1bf42338ed110ee2ea43c3878900da07a40c58e7707720ce47284ed18dfa1ebc42587b1011a3b440da873d077209647704ee78092050a73dc46906fe39ec3f0846906fe11b47348e7b07720ce41798ee19d9a2ea638e871f175212c411c806c93bb27747704ee58fa23112770cee1188e2c1c3a78b031dc71bf465dc7f119753b864ee8b45188e2c1a731ccc70e3e32f6258879097531c7438f84a7045e2dc4731801e93bb2fbc45a8a7d142232f45d483e507d60fa423283e7159a27740364ed7938624524eecb0716162c2419083bf10ee1d3c2ac8b0309621dc440c89d5139e270c4ef8915138227741a187f5107a086c2e2867b0e4a149c36f4ba99db62fbc583874f16061bf45d48bef160e3b6c3a78b030dfa28445248a7d0fe21ce412d8ed69dbf1fc43f24edd84721c7a76dcbef1dab2d14583499993a6266245aced50f2a3b6c45a8b069db71e541c08ec516161e7c5828ed98fd21ff2762c7e71a812ea63e88cba916b3abc6a087ed168922a676487a900f222d44e688a917523b1276bc7390e6e3a5c73ec4c3097e39f276ac7951d5e32f64358b07168a1d3c3f68cbd16053b4e3fa8e8d137d3b4626184bf011a2dc40da83b69d9f07041db48b3916601e2766c2c1053d3b2e3f7869910b53b263218ec787be206a762c819102e0f7c1ee864100b13b0e17182e106d13b062168ebf8d0a210275ec0cb07be0d1275dc185068939f60468b711d760eda457c05912fa22ba701c19b0dbd1b6e23386d50db607b40f781e71c0616f473e87e3076d3aee0b1801e9d7318b457f4eb796e2007c1db80bd0fc90d961b281149d6b204457f867f0c5a3652759c2471d6303d41b64db586260c5413a873d0fc21c146da4eaf8f322c2a443c887001539ee73d846c9d5b18b46c94eab8f4a2c2a444c30f00b22224486494d93762532754c2d705aa0da2753c087053d3a961df83b49d4703041a24ea19c9a20ca4a5c9cd12953a7e1f588309d3b02c40c680f09d37012409c4e99857a0a7a74bc21304220ed274ac0490bea0502749c62d102d3a4612d85430f713a3e4e1891506853a364e989d110313a2e234846f07d206ec0f94b4f8fe21f7c5a68b4e9d131f6c2dc4e878fe22fa2742c7f1098a177c024828b0512137c104825b169e16fc2dc81030a760232741ca7d14220efc1f583e907ce0d0c584806d043612c440c876d0e493a0633d8c709cff1f6c3e885bc9cfb30c42de857702d939ee73483b69cf319fc63145bb8faa16ea73bc3b71cd2119a401c7eb100539d610d83429ce31fac4004463877e118c7384e7384762f82738c34304360a0a701c1b708ca380a700c33b1c0139be25e85b89cdb1a8c4304e6b8ae61f92734c1b5031607ca649cc930231399e1df88189ccb1e945824e6382ba0eda3c6c4b10e391e2e3c5806b0f19361605e8d849cc3397441a49519396254272fc329084a0e9272ec06900ce1e3a72dc56d0cb220cc6738e598c360b340c78b9100d9395e37e8ba789861cf2220c1c3038e2e9a21fc441010e10fa72acabd16422b8c729c30d082a1132728c2f3053d393e336866b00d93936333866900d9392e13f84e09c9301a403584049c8f0d6c1ab819901d93916406881115d9390e58b880f15c1390601887209c7f0ca471ec40f06d126c64d887ce9c7708bc38f4cb1807e32c271cc02d0062167a71bc56b1c6b174c2ce4b8d811a2e34719c6ad10b52de65bc84918c3e188424884f69167272c4594e31890a13da716c5e9162538ae01680310b41389e430885708662202702c7771bff33dc40b4db99386367e4e087f49aeb0c8c1a14d2b90c61f9c6f44cfd93aa205a1a9c3530e4130364fc8a311a552e3e2f48de49323205c661858892cb270c4b2492593be1e6460643ad9386264219ecdb91522177419e8db915220eb44318c7691a7270c46943ad95321b246e18db915220cf42b987eb0b7a202403e807b075a29e4221841b171e20b44008a9901ea33f41b58925128a27a46be8bb9151933f6190832914e229d41be8e04971f36e46ba43ad901201ec518807f00be21c43ff83831bfd0cf619e8db91522016c02f85d30bb219e219eca951b722a443f58dc30ae61b2403d805b00fe017c31385bd1c4e367c5388e2d171e02e41d6816b067a33f4312489790d61ffa1d6c6271b8636e454886c90fd615cc2de80f51c5a16e404e809b13f228c45b8848b090618942cf83ad075e36a444b8467153229e4710c41b1c452e3e3138dc31b722a4454a86c90fd615cc2de8e271b3e29c471685b900f6016c03f805f1c5604043f28e21171e05aa716c81114ea38b44068a989c5b0f343cc8ce49c4338843f24e2b94e20c843f585730b7a03d403d8a3100fe017c0838e2b153238c41b5891f13a627446d68e2c9c6301fc02f8e309c571fac2b98e330b79) (ReplayFast.packedGroup 6 0x24e402c400b9272002a03cc97d00f1223e4be888e91d725f447548ad934622b2448c9a3112122364d1888c8ad326ec2b4488b9376222a479c9bb11e5232e4dd88ca918726ec46148a5937622924a2c9cd12ad23c64e688f09183273446048ff939623fa47bc9cb11ed231e4e588c691c7270c471492f93a626c2289c9d30a2524a64e9896c9213274c494490793be25aa172c94505c90ae64a282b8916325144584905928a24ba46bc94511ad240e4c48970890326ac24048b9935622e2103c9ab040d1f3e4dc87ce91db26dc3e748e393661f3a470c9b50f9d15a64af85688a2725742894481928e1202172c90905c922ee48382e48573241415c48b992060ae2103c8ed040d062647081889163238c0c44079917601e2456c8b900f101664588058915722ac02c4891915a0162005c8910015223e447800a911b2234005488b9116002a5c2c0371709361605d8d849bfb15ec6fe4dbd802e382a6dac57b1b7933460208cd09107009c4414d6f87f635ba643c6f3190d33a6405883299c30e144bc4cdd870a3a5262ec33318b933563828cdc999f1d546674ba390e6335225dc041174503f601a80fc83b7024c0ed41df8126077a0eec09303b9035601280d4861f02541874229804e08a212ac03704a900e601c84ba894300a4250449f8052127a66fc705169901160118044808f008c02340d3804a034a220c7eb08811cc64388730999b0ddc5f0499d813a267265ec3731ce52f060188ccc975300f46704b978fe22f025c0c80f1701156e04f855a81d700b407540ef805a03ba076c02d01d903c601680f0862f027418b431b813a0c6a18ec09d063907c604d81f083ef026c0fb404b8076012a0f9c09b03e52e360208b96820f00f4083425f807e097a079c02d01e50c6604e8318848b00bc12241f5813607d2130c03f04c1098e01f8262896f00c425b4243805e090a120c02f048108fe017823e96f3026c7344b71805a3a725a7c5171c6127767228e42938300c467448838dd61bd437b800b0452220c4e588ee933b0aec18c491b83b2113a36dc19d0cf209ee035840a84ef09dc3f88ed50fd609de13d827708662c2c5248a7d085e10c404686db07020dfc22d8b071546246c5808799133a270c4f18e06933b155c4ee491b8b9a1fd44e089c313c61e6470346db933a2c1c36d827708662c2c5248a7d085e10c4046840d169e1d3c58186fd1ce62b34190891a969f09dc2198eae93bb27043fa85c50d2e1b9236dcb050db6267613d8c448e63202c74f427b84ee117439884331616292453e842f08620234206827b0dfa39cc56683210f32246e26188b58e7a091c644427b960609ec73b4731960a09ec36dc749160d118e2b985b884f709dc22e8bea84ef3b6c3f8827b0e620c4c1f38a7d14220fa40368edb13ba118c58186db04ee151c3dc427789621bf439e827704de22d2231c4630e9e3114583491593562672398c463188e2c1c39887338e9e2c0a398cedb04f60f9c53e8a1107d201b44ee86fd09621ccc48a8731198e337c13f84da922b131425886fd0e7a09c413c88b58e4a148426d47339db622d43f88732916b09ec1f38a7d14220fa40368edb0ab2212e26289148e67118c2378edb04f60fa45248a7d142213147428b4f03e63a2c0db85c28db7118c76d89dd149229f440787af0f621fb45c6427b88c63b6c4ee8a4914fa28446238b070e661b6c189831504ea09ec3a78b031096246c45a87d11d4232f248dca1114fa29244ee8edb08c61ccc36d884b188e2c1c3a78b030dfa09ec13a8315062622d43eb87d1175232f41db8787106632b40c88670916b395c3dc484b8626203c3d787ed011a216c6da81c11cfa0ce41db46db94fa3b6c2318c470e662774524846d116a1b6c42587d116e1212e53e8a4913ba3b6c231846d0db6311c58387330e9e2c0c37e88b516e21f6c42546db8f621b6a45acb0108c611b453e8c47160e27745248a110e9e2c0c73d88b5101e2c2475a8b0a8e6729f476d8463188e2c1c5248a1108d211ac18983150e9e2c0c39981ed03ce01b404684b10ab2130c48ac5d709ad1cce53e8a4913ba3b6c231846b08d20c4c36d8c47160e1d3c5818315160222d43f88732916b29f4508880b106220cc6568787032e19c2399cb0b149229f45088b091d6a3b8236dc80f0f5e1fb404681bb10b5118e76d89dd0db60f941f58acd16f2245436d83e914fa28441f3806d116a277476d83bf08be0fac5848b79160e119473b8b0309620f94566832110da15645858eb7128a246c2318e830e66275426b8d9f938617146cf4eb793b627244f4881b0fea20f431385c50cf61b7a48acb0706422c2422f83bf1492284443b884d0ee220644ea89c3122a270423187f50e6617145a78de09cef1d3c5834b798db6117c5f546db97de2c1c76d89dd0e9e2c0c37e86db0fb61f44423880b10ee212e42587b9098615242eb85b890970bdc5dd46db9db62fbc583874f16061bf45248a7d1422212c436887316e21b6c18983151dc21f5c5d48cbd076a08bc7664b719db61fc4583874f16063b6c37e89dd149228445b887b90aae130c72b82790bae137a5b8c2f705e61cf41da84bf16e11b6e76d8a490fe21b6a4e8c42b107d212e5f78b070e9e2c0c76d89dd149229f450889d11cee0c4c42587b90fe21bf45bc8e57198e09642538eb69097)) (q (ReplayFast.packedGroup 6 0x3d427c4c6f50dee2d5a7c2c6fb110e3e127c3c75515793e167ba8b549f071e645b04f698f3e2c6a17fc32317be0bfc5158a63152e2b1c5858b170abe18a46368b330b8e1fd44df89c717da3284494892f130e33cc2c585891e7e1ba406880c908f63da43408f7b16523e0468386fb111a221447488a703b6141c3634f81892a086c3904f7b844a3baa7b4c47b0c12140445386fb11090bfe5ef8f691ef60bfa7bfc63f0c762daa79fc3231e7d3df62a986c69ef71d547b44f798412097a17fc2ff14ca19fc6368b129eef1fac4994f75884e3dce3d5883e9a5f08741118d2e9ee32fc42c84bf3819e2fcc6794f6f8bba1ffa17fc9e11252278c1918c6d160e288c52d8a8f1626157c314867f11c6182c304814d057305440a7847f13c224a44f48ceb0df6139c2748759110e22144538b550792088c17f82b89edb15842b188849df3178477c4d3b93d222744f189211dae0c8c69d4f6b8abe18a46754f69957619fc55c86290abe3da2679c5c919e53da651b89ff14d60c8c53289e313c2238c48489291eb61bec675860b0c1205340a8814f09ce13a444588ab10be0f2421383a29ecf19ec07a8c8a9ec3159c4454f5784ce3ad25efcbdf1ec22afc5368f3915861d1456085d11bea2e5c7a381c50e061c143578f5712b93d9607a8f189ec32f7c7b04f639bea2c427b0cf3914a93d7e5458a5716d93d763a98b0e9eaf3a74080804a9e9f3ce45994bdf9e722f7c33d8f57157a2c746fa8f4e9eaf2f7c33d8f391eae19fc55d8b131bea1d345884ce399c626f27abcbdf0cf63ce45998ac71bea3d5a7adc6f91eb315944974bdf9e722f7c5998ac71e923d5e3a68b2e9eab0f041a24f538baa166a5efcf3917be3d4655e875516393d3e3a68b1a97bf3ce45ef8ac51e8b1d545984bdf97be2acc56b8f451e971d3456a4f458ad629944f18c7d0fea17142e68a9d18c712cc5cb84c50b3e047c26e4bdf9e8a318c4f189e91dae31f444e8f4f15862f7c57c841507823d2a5efca91144a15ac25985d10b3619ac7278bfb0f122f7c38e4f4f8ad61fd42e28e39096637942cd8e4f0f121c7439287d9059220c27a5cd0704d611327a2c56b1e8a3d247a54f4d8f2a32ea7a5c5c51c720c8c5468c7113c63b5c259859b0b3e393c0608789068e086c3924f4598e2278c63e8f451e931bf47a3cdf5172e32ec2a481c50d5d3d163fa8b2a9e871c8438e82cb047d3d067908ac29e7f0f2479ec22306853cee1868d189e73174c63b4f37925625bc79acceb07453cce2128eb49e6316341a38f2f892a086c6634f2d911a2332795cf2516593ca644e89e89e4b2994212824d1e493c9e4908eb49e4b353475a4f2395aa093475a4f21861a113278fc38310093c764f189e113d23b5c484889d1e370d141d2891b089e05d405281a302aa035446188dc9e3310941b54bbd8de62ef278bc9e110793c5637e87e90e6d3c4e07285a29e231fd4787c9bd17ae2992786c6fd198934ee20a83c11a7635d2785c429084e2db2784ca6513c60ca44714f0782a22d9a782c40f15f93c0e04b80930d893c06190892e95032a0400b8013002a251a77fc30d13953bf63798b2280171284005894e9dab3b544b04efb864624ba77cc3830ffd3bde37688e29deb241c5cc8ceb0ec93bce44588dc9de3232c42f4eef925e2782776c1db112223a2775c32317da328449783471aea1bbc37880d101920f2444288a71dd318ec24e85889dc31bcc4974edb91ca076a76ac6ed135d3ade46d8b54994f1b04653863b16d9327e64f8b1c9d6b0ca41b44eaf963a18b45894ea18d561ab400b4e9d8a76151426f4e959c62123c2df4e8b881e0f1c2264e858aa615445b64e8381d20fe41ac4e7d838205b273dcb210c5a2c5a73bc1bb03e539ce25a87229cd30bcc17b82189caf09743a04e438a8a15042494e4180ca018433a8e2a9c63010401e85be9c17299454f4e0783b21b0a669ca6519a536f63bb8b289b6b1e5c3b14cdf838205aa669c9ed15b931760178e4094cb10944204a6195ce0ca421283a294bb0cd43f24a598e061cda52ac7510eaa2c92528c3350fca083c1ab4a4d86b20d7c19a824094832c642e68aa89387270c52088169493167c0cd859a948b0cdc2b887e4948320641e68ad10c5a2b3a51ec9470c5a268a51cc3cd0efa27c451acb51103128c6017802d06bd28a6020803f0e81273610589cc93e308945d549df86b60d6416482409387270c40b49d3881e11324e6c2bd047d272e194840f049a0da4640844c93872b8c3168ae0937721cc66949b98aea36f24dbc8111b69007e508801e936328344d849ab945226aa4d1ca1913452626512898892fb28b44be4971940a25c24b6c9fd12d925ae510896a92bf28744af495d940225724abca0912ad251e50a8946936b202c62e49b38fd2337a046c9f9011924e64fc8938807700ac01d499d85ce2672025c02b009501160488044808f0244023404580660112023c033008d02364f8808c802f005c0464015802a0232009c0130119007e524801e9363291400f49ab94c2007a4d1ca51003d262652e801e92fb299400f4971947a007a4b6ca35003d25ae52c801e92bf295400f495d9472007a4abca41003d251e526801e927328c400f40838106007a040c081003d0106020801e807f00fc00f403b8076007a042c085003d00f601e801e80b3) (ReplayFast.packedGroup 6 0x298c5158a2d10120c8c2fb85c70fea26fc4e48bed194224243a9889d19be3cfc5948cad15fa0f046838345043a03242c185051e1e05541d2458391ba237c44588910c763eb2282ca99145a20243a98b29195a3c12272c5df18d5081e63683230bee13942238eb71f86081c2e387f5137e26f44e38ca113322f5c4c38bc519be3cfc6ba83470192033c3a98fbd1f7e01142148427072609b4341883b11661414453426d8b8e3e9c0ed8ca6808b0c8c2e387f5137e32841a380cf01923cfc66f8bc5138e261c4de8bd7138a314c484883f10821a14341804511662d5447288a71efe076c7be404585b20b74170826d0756055446e88a50089081e2128eeb1f860c8c10385c50ae6160c420883f0cf6263c2dc84c50e8e2caa4c7c7f1122f1e7c59545838b8a278c4f08ed712420d1c2bf892f0dd62cac3f884c51b8a16fa103cfc31f8a210441f867b0d061a142b98a91144a20241918cab0b062444493820705460f244cb83a5028a187a103c583122e24645fb8911124e2d8c7758a8f14b6288c19185f7131e162c3e485610ac6081c1e583a305ba217c14a888a840f3ecc16e82e1040e3ee24c7ca8f14b603240678ef08b072a3c52d8323068e03240678583123e3bc22c1ceeb151e296c5488a251446263c2c18f7a99572a3c52d8a2310120c8c313863f0c76187c0a28cab1222249c1d283ab07923f1e16e8b6c99572a3c52d8a231e7e32aa7e2ceeb151e296c5488a2514460c8c4f189e1075a3b5c7bd8583068d3f0e2fb8027044a08741118eeb0b8e1fd44df8ca119be3ef47df8fc19f623eec21484270f5234ee2e387f5137e2fb469d4fbf901227bc5178cad14a53eee2e387f5137a2f5c42086830d0a20fc4df8ca119be24245f6821d004e0c8c7dd8223004e32ae7bf8caa9f7b20244fb808f195a2a1a7ddcfaf1f7215842c4847b88f624ba7dcc88d1116237c42f81551f713bae4048a25152232b45924eb790120c8c5358a6d13fe280451b8ac3195a171c55f87f5137e263c6508eb7068e3bac2c1c7c90b061c543b68ca29d6f171c3fa89bf121229b44048a01195a2afc51b89ff14d63adc11087991f613ee616e83aa9f6f16447b6849d114d3ed61df814507493ece4598b55114e3dfc24e85909f63171c3fa89bf1942337c4de8bd717da20f441f86850d06109c69dc8b310be2d544538f7f1f5a3ebc44544e598da139469d8f829f5f158c0648d689f5b158424b85889de30dac7618ef101f93eae2ef85bc9f530efc4194fa791ca239c4598f7f00ab015435f4d3b93c631f469d8d6715f13e6e7cd88dc89cb0c8c2fb8a6b146e2b0c55b85c7082a0f0427287f5107e21044df86850d0632844848cdf068a0e941d180c91e39328e4048ca29f4b1e7c57b4fa392f227f27d0c3c11e413e7e07e836a9f3b06ac1b54f9b9f2a222a4bcc38312f13e662ee84e09f2f11347ab8d749f2b158437c88e29f27033c48d8ca906893e4629f848b09ed13964f4889d13c224244f18ed70782105451b89ff14d617dc6ba8f0f1d6e13927c6c41509ca2102787c3c103a2113a75bc3c9140229b44048323044e0a9c55f83a3195a105455b477f81ea091c5d644e593c63b5c66f89e112120c8c20a83c105a60e941d18d75068a02940fe815511ba237c479888b112208a424d863b09ca1dfc2a9851299bf0c8c1e58b3781a20d12169c9e9113a278448489e31dae0c8c20a83c1074a0e8c1a2844d014a05541698eb6873f0bfc1cf8b3719be2cd2671c017002600fa66fcf0f0cf6337c6714f85868a05dc1d24cdf96121e9466f4ce3958a2cc4584856d19c6318a282c5050df23e12282c7650a0a1daa787cb09158a2cc42b68f0f18c53c6e25985a098c71fd43a9874d0b8a17345938b2d18c62aba66fcdf516592cde1c88809166e28b454c8ac716162ccc2b68659106620bc69e82cd0ea62ca46568cdf08092cde59b8b071cb71d5455c4b379e36202432c8833105e0b342b68e2b07223e34638867b1cb6339c30d805f00fe2cdc7c7cb4f0b413e36404865910660efc2b68e2b064617dc4f18d011dae38d457c8d75152232b41128b249e37202432c8833077e15b41918ac31e363e2e71a89e29e3719642b68e2b14da3a0469e4e359dae31f41a287f5018217142ce439f85fe0e7c71a4e5996c60daa71acf39161134064f4889d13c224244f18ed7064610541e08f1a873f0e441cf8a9917be2c2a1cfc809064617dc1cf8a7d14222ae453d8a471a0219ec34286830ae634f432e89970ea22c0c656878915de10541e08e591c6a20fc49f893d1dae24241a283a5074602940bb8f1d85ba319a72cc3c10646278c4f089e91dae242444e8345074a113448d844f014a05d418180d51186217a729c9e31f0538d65088a7d10620efc5fd8e5315dd34f64048833105e396430f4d01942229f440483230bee1d445818cad15de10541e08f1d10810e7e4048323072215b432c8833105e0b345ef805f1c6e0e7c59b8d0099bf063c0cc86230b4231862a08b4e97bf202432c8833105e0b342b68e2b1cb61d740cc806d1722188c0588cde8ebb15b432c8e34873f0b341df8e2b0ba638dc2cd80c103321494202806d068a34f463042ff97be0bfc56d8acd15a231b456b85c70fea2b345688acf0c52157c33f89bf137a24a45eb860b0c12210441e839f0eba24ba17fc2ff18da)))) (q (q (ReplayFast.packedGroup 6 0x3b6a27fcff1018613fc7ebc5c509663f3e2b5859e89ff19fc02a86bf16aa2dac44384ff0aca18227e3c1970285319e19183cd084a314c5098a4b14fe2bfc31e8dad139e249c5eb83a3107e210463482dd0d0a3f3a629c62d0cfe36b44b3884096e718f46d689d5139e31f45eb8d6716e621021a4c1ab015205520c2c349030a081c5858ac70ada2f2c5998f3916152f2e5858323079a1d4c5948fd70ea62ca45858dad0c4e3f1c1e68b0b0ea62ca41918fda830b0d242fb820718a62af42128a83142e293c19183cd030a27544e78ed7124e2f5c1a283a5107e21046348177014a1eac0d78c66830b0c8c1e68dad103214445e5897502f606141d283451dae24aa4bac649112225d27ebc9d51dae31f41a287f5018217147f04fc7981227247eb87f498a70d242fb8207084a314c55c89ff14d60c8c1e685691f8e21044f189e11dae30fc4848d751b5a0e8c15381fd0c8222ac4798d2904513f1e2b48a3714d60c8c1e686850d063f1c4ea89cf1dae249c5eb8345074a0e8c41f80a51e393f1e34186850ad228dc4ff8a6b079a36b440c86410d663e743fa8f3915853e7619189bf137a32844848bd71aea0e8c41f82b51f8d3e1600a898898a7314c2b48f3900052dde6d6862706460f343f585d31c6e305c0608b768ad30c8c1e68f84800717dc19183cd1f3a27544e78ed718fa249c5eb8bc5068a0e941d1883f10820294342815511ba230c06a875f11c615a40018fef151e3f4e2e687f49f3b17dc19183cd1b5a189c3208fdf1fd221044f189e11dae24844848bc5074a3e747e94fe99b5a3fa435987bd14453fa66d686b31fd23fb43fa8a5a98a73fac19183cd18a63e1676489d5139e3b5c4938f8498a729ec50785f706460f34629884113c6278476b8921187e24241b58dad074a06ac3208fd298a7291c53d8a0f0bee0c8c7f68fef187e314c5514ff19d922d4475e4fef8d061a1419183cd1fda27544e78ed7124e2f5c1a283a5074620fc0618f1c9fdb1a0c3428323079a36b440c864117962dac5aa87ab107e278c4f08ed712123f4c1d24bcb86462f2a7f5c755160d3fa619183cd137e26f461f8ca112122f5c6d68ec9074a210432086851fa53f9e4ec89870d813f960608e368f531ea44594053804a008c02981169fc712cc3924fe18966167a7efc323079a2a3c53d87530ada2a1c7eecfd70fea26fc6508fdb868a030478d4fd99232324408b4fd78b8a2d0a7eac4ad0b353f4e1918f3f068a224405288df02a930066008f3e8693081c1a48fd1964218f46d689d518fa3b5c19183cd1ace0d1459980cf1eee2ac27e5c6e90e410d26103842506923d447e58323079a3f444208eb713c53f4619183cd035e0e944958eb79dae3ada7e5cabd0bee3f445418a1706460f343d58fcb107d3f4655e8a83142e293c2fb8323079a3f3c6348fcb93c6278476b8c3f1212337c79f8dad074a19147e588d9114d3f3e19183cd115a22cc46f8fcf1b5a20643228647114e2f2e79f82ab179624427e7c32313aa273c76b89271f960e927e2c3a30eae20fa1a4c323079a18f46d689cf124e2f5c1d283a3107e210416e868b069227541e68ed706460d142bf875f11c50d2631e8dad139e2f5c42086830d0a20fc1e68323124e0e8c16e83a513b2261c4ea8ed712ca30fc2fb8c4b1f923f145358a37115a2d5446f815501a20d242c581fd1f4d3f3606883489f8b25947e488410d0a20fc16e8ed7064635d466f8f3f068a08740678c531f891a2e34186850c7a36b44ea8c7d0d16359c561468b8c7a36b44ea8ed70bee0f3434585c714b62a3c5aa88db1f970c8c66f8345019205527e4c5630192162a345c63d1b5a27544b28c4b13b2261c4e78bd718fa3b5c19183cd1ace35d466f8f3f068a296c547821d01921a2a7e2ca6714661a2a7d6c6f9135d1a2e17f80558d06015217fc8b30d162d52103c39105fe081c56d8ab314e22b647d68acd17be1d5456b4fad9f5a31b456b4fc38ea22b4a7e0c79f15a936ee07a8dba9f7f37c449d4fbd901220cc4188789132d3ee637e871e9f5b2b447c5c5c70ddf10943774d3d81460daa377c7f51be226f2062c5c711662d547bf80c51f4e35a2062c0cd018a1a2e4538fad110d0e7e37886ef110d081e17f83910646081c5908b1f14322a14404839f160215b432c8bdf106634f458e83bf0cf63e2c638439f96422af45418a4f064617dc1cf8af307823d443458eb7868a033c7bb8aa692ff1bf47b4468b878210541918911124e2f5c1d283a3107e21040d782dd0a6a1416449897f0d150e7e4048a85143232b43a88b18840f0bfc1cf8207158a2cd42828eb7155d3ec67bf8cf31f4f15842b188869d6f3adc6368b309efb17742de4f7b892a1c82782c8b316aa217c44588a71efe3eb275bc0cf0b92289c5498a5f064617dc3fa89bf1942337c79f8347043a3f02282cac50bee14147bb8b3099573284629c5730fd6178460bc91f13c20dac42080f5182d14165498a5f0b8e1fd44df8ca10a0a2bec20a898f9f76341a282ca271526111c52f810904da1094022426d8b8e1fd44df8ca11e7e337c4e38987137a2f5c10e8fbb1f6210a4213883b04d9081e1cf82ff040e2b1c1918c530a0a2ac44c78afd194f0f047c94505958e14147bb8b3298d70c344e94c53958e3c144c7ca99145a202465685838ea22ca2282ca99152e) (q (ReplayFast.packedGroup 6 0x19643cc883f1a0215a2345c5d30c36339c2ce859b18023c722b4c75115ea13fe2f48b42884f174c2b68e370b363c7407584830c3a01a462140459fe6186a001c185008a205443d8569000505f646180d480072c741e68323000610945838b730c7a36b44e7892717ae0e941d1883f0d162102001ca8f14b6288c58e8ac3088e0f34191800316263abc33f8c531b5a10a421389d5139e276476b890717ae261c5d583451e7e27c441e821d01822c9427f817d0b8a3f842ae89af0c12182c23f853102a2221c7f644ff818213fa2b4c5691ea11a2e16e868a8ad301141e68edb0ad2278c4f08ed7187e2eac40c821b0e261db43958ab91fc62afa395c0451db63fac022856913c230fc6d6862d18c515a60228ebb1db62ae451b89ff14d6109441f884118d219ec34285690fea1acc6fa8dad158227543958f268ad315a41e689bf187e36b440c86411f393aee0228edb1d763faa76dc63d1ace31046d64ebb808a299433f8c639db6000e21285690afa10940014045808a3d42272c55f17790ae67fb82b8808b318c7c18d0d160e2a3c52d8a231586278449489e31dae0c8c66f84e5008a2c4c2af8629125e0ae630482b90c1513967c189e31dae318c6868b0719be2b0c49083231e922ab427284251d760da27a4cf49200f1d2c59550059a5e16047fec5530d7d13962b984e49e932a3c52d8a2313c63b5c4b280cf0b920d1c10d8225164a1bf47bd8eb78b22163431d8d2e9a1b278c63e87551ace2ae2631c3911e9219ec33f8c6316623adc5894c639e9219fc7c189e318fa34345628b150ada318a686cf8313c631f47e98f490cfe19ec1c887551536343455d4f499f063d247fe44e58fe23d942724ff78c5e3fda800c6ed16493ffe20a8ffb8782246a7a4cffb1ffe2b143a9874d164e3d245964fff9f06278c63e8ffb1fa63ffc0c287552002400e3a48ac0a0032804536874f157e17ac25986fd198e1c7416588290f0e3c4c0364fff95361fd43a9874d14823d245554ffb9f06278c63e856d1ff62b146318b309ff73e0c7fd8ffd9586278c4908323084a3c941b58b2b01ea2e5a7fdc6590ada278c63e892106463f4c3aa8a9b0baa10941b580f516862e5c5a04ff98df224ba7fbc14d0c153fd678e86229fe707043114ff183b63f7e45688e89f772d3c31145098d8a14243604f1d831a02c40754d0d8baa343275dc24d16553ade2e88d0d8ada202432c859b0b3a339c30d8ca7831a02c40b589c3890a145c4e1475f815602a4497875f07553006242851701ca036c0b589c3811213da103c323138501d61918345074a0e8c06481af1e39011633f86850d06284c5258a7f15762bfc58985c700ea30043fa8207008a271c21384151fda261c4568f7f11d2076c74286c693870f2c75d42a987560e9415482dd1efe2d524c7c51116d503163f884e480eb1a0c34280c5084e01d2022c5c70fea26fc6508bc7131e01124bfc323079634321ccc4bd0b8509b61918ca680eb033c2e486830d0a0c8c3fa80c5137e01d46508fbb068d031606785c906461fd460089bf138e2fb46508c91178e0d1c10e80c5006a00cc08b404584da0112103c7f51712337a0c2c207030a2b6c1cc8acd12fe3ce41cc8acd15660e4456b8eb713c230fc7ef89c29fdf0f3c40c82ab07453fb6214842716a925fe0c2820715b60e645668f3912fd3c661948f189fb7105475c497f830a081c56d8399159a2b4456b897f13c6278463e8c3f1fda189c7ed8fd315393f6e56b856d15661d4c7ed4fed95ae2acc40b8fdf8eda3d3a4bfc185040e25fc56d4fdb95a63f462f58b4292ff2b5c1cc8acd12fe29927a7c7530e9a2b4c7868ad492ff2acc33d8df51e950e6656883910c7a25fc567867f0abe3adc4f189e1187e24a44e1881b0c1618241cc875911c53ade5678ad10cfe29924bfceb715ae10944bf8c3f0ae61fac19485dd182d3ae61e3891a92ff2b445598eb715ae109431e8a6f1476280c40d8817079e0f4475c85c912fe21044f189e712ca24844c386c10d7e142c453832906d63ad408582491eda162a538ca710026005c00a897092ff2b445598eb715ae3ae42e4863d10360f441e78817084a29bc51d8a030d0a1a0c194897f107e278c4b2892106d63ad407b824904960bfa4bfcad10d061a145378a3b140625fa75cca9d0c7a31544bc8aca9d6f2b4431e8a6f1476280c6b385c7137e26f44e38c3f17ae261c40d881700aa0f3c1e88eb7107e2104342897f8f5625fa75bca6f1476280c214842712ff2d543bc8b6a830b081c0c2897e96ef1d346338b2e92ff2b1c7e88b0b1e9e2c2c2b58bca8bfb18f475c4185830a081c2fe8abd1576109462945fd830a081c5bb84250bfa25fc79c8b0092ff2c3419183cd0c6636b475b89d48bfb2c3419183cd163a1d4c58c8fdf12fe36b47f68911124e17f24bfc9cf17ae20fc3a6879512fe3f6a7f6c3cd06460d140608d7504360e444e18dad0eda189c7f487f50b8a16743ef871e9fd326fc4de89090bfb2f5c1d285fd10813f7e58e8323160218cc2af8dad13aa273c4718bd70dd220fc3a687951fb732ec58d4c678966331a5bbc185040e319c2128c531db62c4c6298a7f1496284c2b48c6706460f341c88f77154a3fbc42089e313c230fc48489c316ee0e8c2ae875b11c53b6e3a98b0f0e9a3d24588417d9e06015436088b302fa) (ReplayFast.packedGroup 6 0x338a744c5d710e628045368f41157631c42af89e3177a238c56086e91dc613143f8873d05ee1ee434b8ba31d113d267a78f3f8e9e2afa628c78718a11b263648f3e9e8b00b40188a110cc6168a364c09b013e1b243734f238cc6333e2b5859c87273c8c5bb83930cf61d545988a550bae2e8c5488a2513761f6c3e88ccf0b713cfe04d809f0dc928565d1800d142a194c2b98f3f1842079c0b54f41901232b2744ce8913750e4e7a08f4506462ddc1c98755155a07bc2f88c7113c640245838f3f1626157c47186e914aa2ef45958ee3098a1fc439e82f70f721a5c2ab86e49e7f194c34786e09dd718443048151029a18c45b3497f86460f2c7e6439593c231c21c9c32316ee04243aa8a9100960e4c42089e313c23b5c2eb9009160e033c1a38225164a3bac589855f125e2ef43748b2b1dc613143f8873d09be0bdc2ab87b887271d545478a5b14460c8c3cc883d13c6278476b89291e7e25fc8048b07019e33b41a38395072608947758b130abe3d24305850309d23c2a804cf4f14a93d065bb8f411e4710943cc883f13d222747914f4f8bae198c2b58b429e8321cc7a24b5b8bae2d6a791c75515f20f047a04b779e9e2ddc56d8ad11566402479150158c821e0440b50138c860f4440d4f2396ee3d3c56d8f23156540461e7900f8f062062791c4251082278c4908f23065240367c58eb49e9f3d3c40a88770309402e5ec8d669fbf0f3c40c4f4f96ee2b6c5688ab3030a2b647a788711fbe402633d867f159e15cc3f585dd0b7213143a58ad49fbf3f7c5654d538c4e354a7efc41510822acc4f18921082a1d2c56a83291ae63e2e3bf836a9eaf076422842a98b8e0ca41b58ef10ac6028c05482a91ad13d3e5bb8ad715a22b647a78acd1f162b6a7a7cb7715ae2acc7a7875315a53d3e5bb8ab3030a2b5c7d088291e9d39ee20a891a96ef000c5bb8fde9b1f363c3614b77958e2ddc51c8b2896ef2b1c5bb8b3316423d5c60489db1b5a189c73d863d161615b427f4f57958e2ddc59983cd16420c8c5d59009161618f46768dad156227544ed8921113a2fac1c18f5715f940261e68323068a03045d5821b158e2ddc5e58b329eaf274c2078f569fcf3f9c6d64c85930e1b0a5e5c5e9096632143904b7796421d4c76d8b2916162f2c6d689d51dae2eac10d8b7697972c8476d8b0b1cf615b45e54fdf8006061459a8fdf158e21c457e830d07820c8c4e9893f1242103c1b58369139603d41238bad165d40163aa8ac69fe7125438e4feb8df2222a7efc0031f972b1c3aa8b329f7f189c7ce4fa189663e762b585d10b353e5e05180fc9f1b17542ce4f6b8ada19642ce4f658ada19645a14f5188462d527a4c999125218443e4876a9cab3f7c0ee4003857206140018e551a022c7a792ced7068939561c8887115e610541e08fbf1ca90ae615c8d01884a34046f74ea3987e247a5a8cb511b5934061e689e1195730fc0874c0196a20d124ffcc3f182d109e6458e37015e109a345c3cd021d15a604b8e8485a73a8c2ce42b980060c8c0c282b9158a29ac51b8871156e10541e082d3157215a433d867f0d062aec3f5857304da2a6c2f085bd01ea305c1b58ca11212386466f807513d220fa2b4c871156e0f0420a8a3713fe29ac191884113c2242449483a30ad23dac55d4569956e28dc4ff8a6b0bee0c8c1e084151082278448483a313d222744f18ed71aea3c3c1538f8c85a7000c15c8ac507220b4c33d867f157615b440486590d150b4e2be82b9030a000c5628871156e105451b89ff1082278c4f089e91dae22747ff82d315760c8c1e0841512120e940a8814d074635cc1a2820118010b4e4f4889d1ffe2a6c2f68323078210544f08909074a05142b688090cb2188c30f8c610b350ae60018323030a15a415c8a5f15262c246808afb082a0f041368aaf1e4a19fc3428683162a32ac2b987eb0bc2337c1698b61182e242403a4f25882a0f0442089e313d23b5c490889d1f2d34067928b150cfe37b46808aaf1e570e0c5f54f259f063c9433d85730fd617742dc84c51e4f1d2c5964f259a022abc7958eb7870637163f488bc9a03279c4c389e31dae25945138a9314be0c8c06785c912fe0d1c10d82251d6e2c9c24a8dc4857321c468082b91d5f10541e0830d1f7e113215cc32315de2bc45058a77148619fc2af86291bda278c4f088e312520ae2680ceaf1a0227a444e8c6313c624841918aa11e4a19ec3f585730bc23d942de4f25884a278c49083231e4a0dac1b4877f15ed3aee7d3892e9a0331c433d8d01082a37ba680c7eb16c21e7c6804eaf86463e0c4f189e713d23b5c4c3889d12fe3ffc5778eaf0cf61fac3a58d009d5f033c76b8bc5148629dc4b285c9068e3adc24a822515ea086c6e2d0051f96238a680caf70ae61cae2ee8b5a8e27105413645698ad21cac3898b149887241c4c047138cfe37b44f18921064610941b58f2501ea1c4a395c003030a1cac4f4889d1886318e20a8fa0988721c44f1892106462bc433f842506d63c9407a8b9715ed300606a88bf1eb62212395c00306461cac20a83c1061a2104226867b127e322c4908dc48e57061400188710e552dce20a884093e314e42ad472b9bda2bc22b4c4250ad237bc4f189210e5521ee3f48c348e570c8c1b5836901ea0934389cb97165915a6212856d0bee000c2be818510e2))) (q (q (ReplayFast.packedGroup 6 0xac3a48d1b144142ee018802f0e9e1d2466550b9998e2882857c63d1b25427e2f5813aa0db00c4017874520d938ce21b87e710d638ca423d09f0022003c00687db100e203c423880d135628244a38329215e28647208a3d142242d45128fa30b92429c4b890b7819e40f2853c319005a00bc85350b5863200b40178d671db626fc5028c3f1abf357c1ae50b39ace2622857d0ab03ce42ba846d08d0cee179c71c50af901a201c429884700c2019485786770bae1b82857c7db2161427e008800f001a15748578807101a427c4a350b18b9e38e2857d0ab0fde1ab421b80870112019442d886d0ab61edc018802b1a3541ee043907aa15742ac3d882ed05ee0044006800f12d600ac01782850e962572856c5cb12d9423e008800f001a157c847509f8abe007c84f8e38a15702342a3853d006200ac26d50a9863200b401783fb06b9429e1bb835aa14b1d244c450a38f5e4272850c3e50769427e2e78e40a13b1d244b5509b85da0c5a787c4131e1d42662148ebea12f157c2c5509590ce3342664c7a1199132963cf8ca482ff11440bf844ca1270a1450050918f421a0c41e508f8d46251a846c5f10dc1422e349885aa0eb21cc4194c5d81920d1218cc011001e003418c89890fc21d3c62e506d8e422872806c42b1d8620fa7b7c011001e0034313863d1c56007a746c6590b4138be20d83688e1b30fc40b8bed125e1c342c44c5d98ba2872652c4c5144128c60e381c10771272e016802b03ca070c09c49b1805a00ac0a1813f039603d471743199d1a1f5c008800f001a0c644d889cb145a21ac7b749cba0ea28141998a09001a003c0088e8d14620c644d883fb13560efc8368a110fae329450c863d1036273c4938bd700ca018433c87dd0fc6299472f867b0cfe051430f894686333a3422389cb063228024e5d075140a3a3451883331412103c1df831f061a11344e5893f144224848064e8d8bba41d4502833314120ddc506840f0fae0c7c3f187e10022003c0068c5d0ff6287483e886910de28b44d583c70efa3a3460b508780c200b4015907ea0eb1774006800f002241d44d5908710de41f218cc063005600bc143828b05d20c62844c5dd20f9421e3eb8c28a10b2164841c6ad0d5610d404650758fc2317450e906d14221f5c018802b0022003c00685dd09ba2004262896b20ea033c4fe8385210541d6008800f001a41d4841c74712b941d68368a110fba1f5c18f87e30022003c0068385070228341eb83451dae275483a86270c6618f44a38a190d1e187c8188c30946b28d41a250818bde1fea652c8750bde329283fc143027e06dc0fa507d806200ac03289f189ba27c4270507b81121eda83cc43310d6216a171c2e316d92fc65f885888937127424d8b66a0ef0c344ae50758022003c0068c5512ae0ccc6778970a0e726bc4e750718a82188a837c5f5027541b63f185d31c7141ae0dd81f4a0d3100441988370fba0b2c1ab50678b9e333a832c37d20c7039c1ac50618802100c0364c07906220bc38f819d180d417e207905906d52f7e5ef8659106620bc1f983f50a4a01b282ec55f20b718a46795059925e247a82bc2c10775415657e840f15d9414e1db82bf0779414657e8ac7209f0f1c77f504d85b6080414b504b9b460eec1788ecca09308ec38f4e1d88360c8470e8b5ca08f0f6c0e984529d3f1f7474f5045950a005400989a2a0870f743c28818a0831bc4192892ea07f2d8c4d7836b06d21bd407b80f9170940f61e6863320770d145f8858aa0730dd45f050378fde1aac3d78860a06b21ac4bc503390da3b2a818c1bd020d40be0d98b54a05b0dac16f836c98af16742cf819d18ad40ae02484dca05312bc7ce5027802a005c01e502583de050a811c02d0062168a810c687107940762af860aa0330d142c287f49fb3172c0678b898fea2e241a24fc5854e08a2785c1ff0451303e60789ce9def033c08b4eaf9256278c7e24bc5804a008c44d8bc51fb227ea680c2c5062d068e68081a29cab18dc31c8f0a920b24144ed48cd82a2053406a41a396ee04447578ac5034617bc4664df197ee23b2466c67b10de1ac41c88ef7156e406420a8abb0d0e1a2480e8ab9119a37c448848cd8782105451b8a6b06460d1466f80cf019239544908ef106d620fc07e89e9119a22744568f9f860e113272ac415127e278c2278f751ca93bde1918799084a20fc4f1892106d62804536867b174603d43f58e7f0b7a26ec2ae8ef7157d068e1918c39156e10541e0884113c63b5c0d185f30bca2a6c6768ab8834730e455b83c1082a0c8c42089e112120e944f4889d13c6248476b86b1068a113c0608177014a068c7918ab9019e077447288c71f3d407e3ea87fa9d5f04445bb8c391d123abc57d501d90de198c7918c8b203a0474370501d90de198c7918c8b0dc202bc0c980eaa037303c49d50198ca62024370882f1066065480bc2cd080940262b6864f0b39400e3f487fa9d1317bc7444f498cd220ca744c86f18ed23ae61c8b76872717bc63b411196ee1ac41c98ac31d122adc20a8def07820c8c4f189e113d23b5c63e8909113a341c1a2874f0fea0e8c1d2844f03fa0a9c0bb81a3022208a40ee88eb11e93a261c98ac516ee2b0c744867b1e7e175c5d18a0114da26ec3ed87d10b7213148014e8986462ddc7a48ab91d123cfa7e6c69b0d2e) (ReplayFast.packedGroup 6 0x28b4405886310b2216c35186ab0d5a38e673e808d1c570bcc1de4ccd92e228640068011001e19dc50885c9019e1fac03a8a0d03b20c8418c806100ca045446888cf19422d8c1a2836b077e0f04206841b12ae28b440583b710c620cc42d86130ce125c62ec8185142225c431380cf0fd60c8403a8a0d199a38ac1a28ca10ff621a4516841b182d38ae008800f001a0efc1eb83c11356255c4378ce8999b17640c28a1112e21fac008800f001a15cc4a38633100a26aa4b8c075141a003400780111d1226ac1eb8321019e24661a28ed713aa33ba402c86f0ff501d6006800f002201d44d590bb144a081e4388c6c80eb003c00680112176289403a801f102a081c1b2c5e900c200c401680650b3e408c2b68674840f00c401685e510ea407c2cf4075a176289403a85c5187241f203ad0bb144a01d450e8207143221d41b24409822e24741b64365806200bc2f787210fa61fea103d0bb144a1ac48444075a176289403a89fd0bea081c83e4075801e0034008802f00ea42ec5128ccd12e2102451684470e8628843f4880512ba1ddc19080cf044a0d1c4888b6318a63b5c4ea891919222f5c4fb89ef004238ac8218a35102e092c1ef863d0c8a22445b588e916aa077c1b28c68900b1fa4067832113ee27bc0158021005e0e0414382470efa28d41ef83dd1c560d1c1108805102e27544b28fb70b15201631e8a1910ea17bc4024e2b8022003c00689111dae2d8c4ea836d102e03d431e86331432251c2ec8c309bd725743a98a1d006200bc3a690b89a3710b41b581b110813396052815299970f748074c53885a03e41b54a158022003c0068a191bd628f21cfc56d0b410ae62e8859e82f7011c08d4111912224d203ac409141201d40bd839f13fa28b4008800f001a26244d590a912e20ae41548a1903de00b401585db02860dfc08842a9884a27dc4f780210b8e1fd44df89bd12122f5c5b19099107e31a415442b9801e003400890a912e228b42128329005a00ac00f87ff14320ae41bf8a1506d603d42ea813e942b38644e487f50b8a06123ffc00d0022003c00f85e71e890e7e008800f001a26244d5839f003e1ffc50c85cf1e890e7e006800f002226ac8548011001e00344c485cb12e228b42128031005e27ac66580cf0b96109419489f713de00843fa89bf137a32845eb8b63068e299441f8c6906d60da40fd81b11d8603dc5aa839f1d751ffe5168031005a0044007800d1fa626f45eb8a650cfe15ac68d46778ba606162b58e3882f71774007800d002201d44d590a910e21024516817b14121fac3ff8381030905ee5048425065205ec2ec800f001a00444388677125e247c1b5836901ea091c3f587ff070225745d6824d12d519de43882dd8de6400c5104207870619da0bdc17b10e20044007800d0abe251c2ec868f142905ee008800f001a007c2f28f4480eb282420482dd00ea28140bd90a7144905ee2048075140a28b40bd87f5137e31f461f820692eb191440b42078652109418c802d005e0d741df8eaf103105ee18c8031005a0044007800d005e0d6c0bd83730fbe25743908753143905ee2e28319005a0044007800d005e0d6c71c8375215a284203ac6b1145a109419489f713de00440078021001a0f34629898900ea081c1a289111dae2f5c5b1892713aa20fc5328c6906d63b0c1d28fef1b5a20640d888b30a2205ec4534207879a109419489f713de081c6d68ce513aa273c4908bd7124e0dac63483a5014604340d58ef0840f1714008800f001a189c2c29023003d01d61e68425065227dc4f780211da61fd44df89bd187e32844848bd71b5a3fbc41f8a6518d23fa4103851100ea25d2629c5d910ea0cfc51688050702068a33bc02d0056409216ec409145a2824212832913ee27bc008800f001a286433b897118a60f344a38deb1b5a33944ea89cf1dae24845eb89271d8231a41d283a305ba2d5446d834506d605dc1a44deb8022003c006863d1ede15b400f4677881228b4504842506520c644fb89ef005a00440078021001a00bc853835b06ba26241ba83bf12da17343fa89bf137a30fc4848bd716c6206c8098fef07463b0463483690c82229c16d88b2881319dc841840898830d6c22a835c908f31046b34409801a003c0088deb0cee211c719800d001e004433d806300c21f9c43590a71d8a21644b88a0908121f6c40683210d320034008800f128e429c4b889ab1432390451e8a111df240f44fe838308d6072c7f34deb908e19dc43388070fde421268dce8d128d19de4238011001e003476d86771bd626aa33bc7ef1c56286440a8edb1f4621742198a09001e00340088d1b12e201840328857101a251c33b8989215627f40f7908ca1570c848588a110b9640f62af90b68cef20542ec8061006200b4032859f0ffe19dc22d86e09c573b6c7d18f6f1c553e8e3ea87db10ad38ae35888151db621742198a09001e00340088d1b12e20c846cf8a250fce215c40689471c8228447158ef98b923e8a715c55f207a033c77c89fc9b3f1ac4008800f001a42d4715801f13aa367c71c4edb801e0034008886b1c6742ec4c44e2b94320044007800d1db636b400f8627147a15b47154d1b863200b4017835b06ba346c22a885c9a370c64016802f06b6117c1ae48478022003c00690ab108e38cc4c4843701120194819855b0062)) (q (ReplayFast.packedGroup 6 0x27a476b892111c624a444e8b3706d60da41028609203a342c23f80a91de6054a154c36513fa0234081806100ea0494015802d027641ac73f81b50372072c0c28a111432283418c8011001e00343f787eb145a262420d85c705521fd44ab89c9076e227463d41e58baa3f3a046c36513fa0044007800d011a061400f408d80ea28340468a2d0836049450c836513fa0c844fb89ef0022003c010800d08c617142f081e513121fd44de89c917ae2d8c44e8ec1108220fc63486b51d86113c5aa83d31efd118e006800f002201d4506808d145a106c0928a1900c207d41b289fd064200b4015813b01ea0dac4908e1913c62724420883f0cf619fc4a38573216628b43f58ca50b7107964fe832113ee27bc008800f001a17142f089890fea3ebc4de8bd716c63b0441f8c691de1023603a812500c207d41b289fd064228344fb89ef0022003c010800d03ca19ec35189470b4a0234403880f1356390450483d7147a33bc508840f139e423c49389071e6902361b289fd0bbe0c641b289fd00ea049403081f503ca16943f787e5006200b4015813b0b3e03d42da8a11001a004400781e50d46251c0928a190c52423c37486ab011a018473e87ef00ea283418c84630b62255c21c83bd0e0e0bcc177873e8b630c8482f44638dd20034008800f064201d450684630dfa27544b58cef0f9e26ac70c836b1d1a42922d2c02d005616942d8813a88c71ba447141e586ca27f433b818503ca1fbc03a812500c207d44fc806513960efc36a89b1144a17844318d2b10b620cc5c684630ce126c61b289fd030a26c450841858baa06124d8c12514320d944fe8321005a00ac2e387f5137a2d8c4d8836a9a7323cc11449cb8cee01d4092806103ea0044007800d13963a3471949cb824a0d944fe832100ea34e44e5836a9a7328645068011001e00344908e19127e27242268d3913121fd42e285c70ffd34e65068011001e00342f09087070a41da4e5c36513fa00b401589b181ea177c09d46778fde01d4092806103ea0d944fe833f00c60044007800d1356102c36a85df00ea049450c836513fa0c84016802b0022003c0069087027603d433b898906d638644e48d670fff061400f467780ea28341eb812514320d944fe8011001e003433b83851422257431e8cef05bb0c844ea89db1dae248444e83431a720d9a0f2c7ef00ea049403081f514320d944fe8321141a0cfc031802d00560044007800d0fb6201c407880d1c8226ac2058a0914220f5c31e86d51b3e33bc51289d513b6178476b8921113a421c09d8343089a0e1407a895d04ce0d9a092c06300c20cfc03a81e508160b7451687ef0d32049436ac075141a0c640318011001e0034206840f12ae203c72883b4824b0c8403a8a0d001a003c00881e513560f5c1b289fd0bb626c416e8a2d0d321b5407a812506d6388c48f8e190c4e32844e490230dc22844434901913111b563f783d70bb600b40158011001e003409d8c4f1862072c5088947089e18cc366cdab12790b7603a8a0d001a003c00881e513560f5c1b289fd0bb60c844fb89ef005a00ac20d82dd06d603d409d81cb089e24fc49d8ed717ae0d1441f8c691a36028c77842dd87ae27dc4f78021123e248461f8ca1127e278c5ae8cef06863abc2278841107e31a415a851103020b640d48b6c83cb0d944fe85db064201d4506802d00560794516841b05ba19ec36686d513da36ec09d46cd8ffe079451682dd0cf601d4506841b06ca27f42ed8321005a00ac4f689e313d2248444e836b01ea04ec0e586cd1f52113a3ffc1e5145a0034008800f05ba1a3c4a3836513fa1ffc2af867b00ea283420d85db064227dc4f780210fb61f444058a090782305c650890912523d6c4978d7507461bec15387611dd50b760068011001e0b744378e3285bb0034008800f05ba1f4c3f587f1131241b44b542dd864207945168075141a106c16e80f506d624844f18dee85bb0d944fe85db005a00ac09d813f0b7a072c2ae81e5145a0034008800f00ea283420d836513fa176c1908e330022003c006838512ba0c34228893f05ba238a4b8c2f9088507961b289fd001a004400785db0fde1a6443288071bd2216c17c8edb1312272c0f28125020625c437241e58bb627e4016802b027617040f28b8c93970be41b289fd001a004400789cb2146023271cc075141a0c640308011001e0034206840f10b621644ab869d0d3e1a4c71c4edb8be63072762c3d708360c844f189e91dae248444e834306d23aee1338eaf87ae113259bc3d5166d09a617e8247005600bc134909298f31fd463c844e9d0b202c41a4d0b881e342a728ce5110c10d960068011001e0d947194ccd908231a4282498b87ae3f624b8c53d01190d961908075141a0044007800d12e228644c589ab12320d9400f491987ae033c31e891886cb262c4b883649317177403a8a0d12e228640068011001e19dc5088e8d064231dc7c983d507a6218c51685c9019e1fac0ec8ccd01ea03e407b8e8513161b0433d867f0b7a15cc4a3498b864201d450689f713de00844c289811316259476b892117ae22741a38369199211440fd830705fd3a164fb89ef0022003c010800d0c523dfc4a385730b7e16f42a2867b0d4a02341688e8516aa1b1465b8cc89d1b1fac03a8a0d06320184008800f001a1034207841b12ae) (ReplayFast.packedGroup 6 0x2d460068e94945b00347274a25801a3932510c00d1e8128760068e468f2700343c94a09801a32b24ddc00d137528160068bfa932f00344cb406d801a01b216ac0cf03b21b5416a811b1f62228c0234a01833a06441dc49f98a3613da4fbc5eb01d527ae00687d7007a01045da49b185fa0a124d1cdb9127d251e0c7816a88b71bcc47141f3801a07cc4338871131221cc1fd8081007a01040418085128e11144d889a3106a116c3dc89eb0d5e27dc3e987df0b8527de4c489f70fe242744c449f7801a280222dc1f310ce21c44c483fb08b60d5c3f087d7001a28124d1c45b03e6219c4be887113120fec50489a306ad26c60068081007a010404287db0fa2202435785c29347003422d81f310ce25f4438898907f6020c49c8a0905960d643a7895f0476314418b819308cd251e006845b03e6219c4be8871131221cc4d183fb12720ccc4058be106b226c44f18965128e20d4825818d13f1251e00680c110160ccc04089390c4e066c4f5894702da0eec15e8e4f003e171c84b49eb801a24e44cb823d13ed26c64058333136220d4006880b12721e64638883f0cfe10344a383b5057a265a4d8c80b06661e644d8445b83e621c451041f3801a0fec041808503e6116c1bb837306ea262418b896d00ce0b1c161883710621f643ee87d1100e202c1ae897d0f72255c07684251452198c4b589a30b9a27aa22dc00d03e60fec041893908b628743ee8831058e149c18b806d0f1e066c11d835e943b00340208083007624e41ab83590586066c18b8e4f00da08ec5e0851f09b5116e00681f307f6020c41990690fba0c5c1ab8ee5047627dc4c441f3801a0fec0408083145a07cc50e883283e700341fd8a2508e224e422d8a2d0102020c50e883118a2149c3c782cb06ae0d7c3f187d703e604c471841f383e6198c076445b945a0fec22d8a2508e128764038a1c88b70fec22d8197032620cc51ec7dd06b128b61fd8469144b0ddc510c37313121d544ae4a1d9016111250cc19703e528560c8816c94230dcc70b4a0d8a5640ba504c00d0fae1f8441c8a05810602143dc8a01945242724fec7b90e8127e662889f78e9e257a4f7c35906ba0dec12049cb8fe21d024d8c00d01063b345b4482190ca351a3ffc3d710411b561108325068d19de34c8df48b632d445d543198f0a0f6440c42df90de420216ac3d3044e0d2a154c87708d509a60ec8114840718f448c81a98f9a33ca0c2c41f16d901d643887fc80cb069c0d4884080c3150c27b4031889a00be40c8021987e24f2007c2df001d004610181fb0685003e16a844c801b0044007800d004238ca016c32d0ac624ba010c5dd001a003c0088021140a061419489570daa26ac18c802d005e0d6c1ae83bf021e01d45068031145a106c0108a0513aa276c63e889d0b621134512830d06f62802018c185001a003c0088021140a0ca44ab86d513560aa43139023142218f450c82690c66251c4d883bf00c201d43498065131216c44e4889d0cee00c2032c80f0fce21a4601885b0dc210ec0f84031801a003c0088021140a0ca44ab86d5135620643b68693101e01d4506803100ca00bc3ff844f143a072c39186df0fbe186c29b84f6936300845028319005a00bc1ae47ff801a003c0088021140a0ca44ab86d51a5226aa36ac319005a00bc2d2c3f106b90aa60108a05063200b401785a51abe09a650c89d513b631f444e85b1144a09a415445a5801a00440078021140a01d45068319005a00bc2d289d513b631f444e85b1144a0d6c1ae837b06fa0efc36a45a58042281418c802d005e357a0c2c021140a01d45068319005a0044007800d005e061420789570b4a0d741df83f11356285440d85a5004228140068011001e01d45068319005a00bc1ae8a19077e0d6c4ea89db18fa22742d88a2506f60df436ac95d1e7625b22d2c075141a061420d8a2d001a004400785a510ca26ac33bc7710022003c0068269131216c44df8c3f0042281418c802d005e399c1ae45a58022003c006818500ea28342078957083628b4407840d1d9509a60068011001e01d4506840f12ae106c516880f0fce21a471c41858042281403a8a0d063200b4008800f001a00bc13489211c3224fc4e485b1030a2892134c011001e0034134893f18fa16944c485b18042281418c802d0022003c006802f06b616c44fe83791bd516c6008800f001a35ac3ff45a586d2091c1b580f50042281418c802d0022003c006802f06b60dec4ae824d175a2882231c633103509a61b48021140a01d45068319005a00bc1ae83bf04d211321b2c8070fc90ab62af86330b150aa60108a0500ea283418c802d0022003c006802f030b0d6c1ae837b077e3c844ae412587a63cf2046c4390769018e68f825480570f4c1a182ad089900861b289fd0bbe01d41b289fd024a02340818087141a0184016802b0022003c006813b039641ac0dc81b51cfe0084685806312ad0086046836513fa040c015802d027606e40308075024a41ac1548e7f004228b442d8185142228640068011001e16f42b989470c5206d4043893f127a31f461f8063141236b44d588632165018e18c8063001e3562010c07506ca27f4092808d020606145088a19001a00440078061005600b409d906b055216f42b989470c5215740e581a1064228344f78021083619fc4f689e313c2))))) (q (q (q (ReplayFast.packedGroup 6 0x36c6d741359b2e027404c90bf051637dc54481351bc942fe6cb8daf06fe29e42b58e3580fe01f403d90c514e20c841eb90bf13aa0cf471a50bf9bee2a2485f8f1a9b5f026c04c8daea18f039c1bc835aa18b37dc54484b31bee2a246cb823b04861c82861cdf7151212b419e8f9ca18305045428ed1217f189c40b4d8d87ae3632687c23b1a1d42f61e68818a17708ec1b98356a17338dc0578c8a972b20445ca50b38fda203c3f24d979bee2a2453690b3151a13146cb50b78fda1f9285ac41b1abd42ce6fb8a890e9a42c65c78a90a15b29d44088a80a157084c12f4c11848e3042854c7e91001429e1c28800a14b082c12050a387e220d2088c11107c5427607385a0a133050454285c50b8e0cf453e80e7199d424e073835c97a715cc5e9508f803203c269fc40f1a7d42362198858a113027404c807d1fcd421e403886718e942162bb85751271420e00e84b6a0fb0c841b6507790ce10f26fdc32113aa24841b64df79bee37ea6b7c80b104635ba838c01b01d541b64388f388a23367441f450b8a22142c363506b8cf637d282fc62d19e1410e1048240a04f05045bb4f6f90223dba812c09d01320a2c10482889f9b19fc4f64df98aee1f926e5c6c5035b1f142284141828229f40d68a91171e37e20d6c14114fa178c0d6856b1b95370e1eb8bdb86420d125cac16919cd1b2631c863716d506b60a08a7d0c9e370a0a0c141035a027c04d807d00f601fc2af833d1502176c8214141835a17c45ca814114f23f3454c81ad17b62a5404f809b013201f403d807f0d9221d4548833d0dbe417c33d8a810c6640942c580c102860dfc3aa8a6ca04b25844b28bd713aa20f43ddc7bb102d2e560a08a790b8a1b2443a8b94828306b42f881409bbf0f6c325c647103505067e68a99013e026c19e86df0cf627b45ed8a95035a3f3454c90251522026c04f833d0dbe01ec03e807f20be2a04319855f0282278461f864b19de2a343a68dde828319ec04f809b0132050c0a080c10b6a27b44f184d912ca12542c750258fd6026c0d685f317b62a542be8fcd15320cf404f86df0cf640941be8800a04b01f403d807f14e2407c1c28a6d1d8a27b280fc09b0132016c0a18141015e03c2325c1ad013e02642ed864a9f9b06b45ed8a95013e026c7e68627203e17c436f4bdf860e2f7a7e6cfcd204a21a45488bdb19ea2a52812c5c5013e026c19e86990dbd3f360d685f10d911c3638684a093a31e8c4e845318af605a4408861e85c708d41ae41ad97b62a5404f809b00fa01ec03f833d035a2a442ec8fcd0dbe21a433d868f15322a043198d7d151a1e7c44f883c835b29a42e5833d17b62a54517809f0136023c03e807b13ea01fc2eb86df0cf61a643478a99150218cc2af87f51ad226fc4de80cd17da30fc4948bd70b12118c40b901d0c1220f44208501056e06b429882e29bc70f1c40c4d098fc615dc076835c97b7026c813809f1bc621bc5488865204a19ec36f8bdb1a1141a61868452a0c3121c3f24de38bae1b225edc87314f22a643cc841b17b6378a812c87314f22a6420d9024a0bf027c04d90438d1e1b7a817c0cf14d1378e3fa8de30b8a29a46f28d6b14f9409e3298dc2a04b2a643a78a89204a29a46f1c5db1bc5409642089e318fa35ac7a78a7ca0470d6c0578a1c931b3f64067898c9b7f106c54c4d97813e026425984da9a3b05a41dd424380be365c6df82430ba2403c68e424384862a446df8a890e8a2a326dfc24315221bf46df4dcb9686372a80fc07d00f601fc31e8633150a1a4c54050198c66364a6cbc243172b378c54849918ee22642397c633102d090e2ee833d0fbe027c04e809900ba365c53e859d20322a2480f8705172a038426f82430e5e0a143a88a6ca03f40645448743151940663ef833d1b2e13fc53e50138042113a7f4c6af0b79365e02f857d1fd2365c807c489096d3fbe0b486229fd31bf45468701013e027404c807d09c21c643a58a6d1fcf098c1424fcf8e9629b27e6c5d90d913ef60608d689f6f15b43f2430588561e8c42142e588561e8c182824b05c91cfe3e9873e9f632ffc2c44fa981ce16727b9c3f11edf0ccc1da4f618ede1d8a7a2c01b01d93be61ad835703323be27a0c33306ae3cf61f683ef00d93cd619a870106b60d5c38f87210332149477cc2cd00d93bae16b8f729dcb205c40d878107a2229a15fc7d10fae0edc1de819d057e01b276dc37b06fa012a761c161033d3a5617c844501121ee273ec56b1cf93a3638087229cfb174c2cd4e678a4e06740364e518aca3d82727c33320c539361f988309c8f20cc41b87db0fba39062d0871b06b938f6149876a9c7310dc42d4e3390ce201c3d8843510b138c66fa8b97038a041a711ce23103631e635a86b318f1388e4ea89db18fa22743fa86b7089d385e41f8c6900ca0b645aa4deb95f638f45754dbb897e01026d5c0e101d205b26cfc56d20e2339a4b6ca69002a005c009896c9abf0c841b44d5983ae18fc3604d47833203aa68fcab315aa2b2c77f8ac899c70d6c05a8a1c97bf0c2c5b6400d801a2f7a656c00d20c132960068fcc994700348134c51801a3142603c00d180d315e0068c5698f700347de4c03801a328a5fdc00d19c5020e006808281030034040403d801a00f2042c00d010900fe006803e96d300347184041801a0102514c00d1451) (q (ReplayFast.packedGroup 6 0x1ec02e8a710486027404c87f5137e26f45f68b631a06086c145872106fe12547088a689a07328403f807d00f601745388321013a026c0d48347068629a406083bf06fe3a6c70f8466826b050454285c700fe01f403d805d14e2027404d8099016a18f43b68135137e26f45f68ca116c60c846818a6906fe0a2c144821b048e0d1c0608eb11d35340e03f807d00f601745388df71512033c64e8c0d8b22086c24a8724945f027404c807d0512409413141a999422fb403f807d00f601745388141150a06a464e430399422fb403f807d00f601745388141150a28bc04789f50b1a16443e6863b0c7e34bc1a3405d860629e416e805c8b570ca41b6405d952237dc544824300ba16ac2538c0d1a0638343f24d0380ba16ac24a8b9514fa42640a08a8500fa01ec03f855d0ae62a043148fb08b57090c04f80990b552e5619e8df71f422a2202fc3291dc101761818a7900ba1f445ca405d80ba017c3c888071add2e566fb8a89048601f4824871f14da08d43a6825f17762a32181d0990606278c63e8da11afa2a345ca8fce860736a454a8d490486027c04c83030b57138426d85ab0b4e12f4704430386062a446d48a951a9242646fb8a89092a12cc2538a7d181a1fd44df8bed1a061fbc3f88a991a0a2a32681d09902822a14121807d00f601fc3f28e6b0aba340c5404d4982822a144038d4915310c0e6fb8a8902822a14121809f013201f403d807f0fd617743fd84e1094e30341818e6b10c642c2181cdf71512027c04c85dd09c2129c60684950fd61fec5ca8a6d171e29f422390990282090c54a80b50eda1c7c11a90850fca42b449e830310f942666fb8a8902822a1484c8a91171e29f42e48e3514d142660a08a850b9a426453450ad82822a1431e807d00f601fc5f68c3f0b1231542af90ac9cd720247354a1d803208d450e50bf87ae3622837c0c10b213dee19c87e49b531dc405a4d438fde15ac3f24d3584121cf25e4c9cd076928364038bc8880f177c27043098b8e36e205ac0b51ef641bc54882dd86ee2faa09ac1411ace2a1205ac13514fa05045428d3513aa31f405a8d67152102d66fb8a891ef6205409a8141150a29f431e82dd14f234d44ea8965139e2f5c4ec898713b622743f580b5046a2e545368c3f048601f403d807f210a1f941818a991f9a106c540881114ea0ca41e38e7b1a86305a181c80f1cea29d205acb9514da29e453e8141150a090c517808f00ba016c4fa8da9077e101c85f87e50aba02d41ad837d14d217240ec8d190b16162436386c1089e0c0c18480cd0a0e2dac50640b580b60d4405a88bd01d942fe0a08a8500fa01ec03f880f102242c654c8fcd150136a653e8141150a090c02d835706ba0df40768da914d202d42e481d90fca1b0433d85dd1cfd3dee8378a91217e01fc03e807b14e204d453e8141150a18f47bd85c50b9229a480f90b1070627543ff8a78a17f25944ea8d349ef704d453e8141150a18f47bd8cfc9a6b04d453e81411a693dee7bd8a7520de2a4403f807d00f629c416e813514fa0504542863d04861fac85880cf19e60ab42ae8a8110221f92858c9211dae41bc548807f00fa01ec53881350136026453485e10642407c1c2838314da29e41eb8345018204ec07a836d049a35fa7bdd06f152201fc03e807b14e20b7409a8a7d02822a1431e8243013602641e68323103e27544b28ed712420d1406080cf14d242c47bd855d0abe2a043f585e10fca050c406838500062a62858ca69013602642e2813b028603d41c28d7d06da29b41268a8c9ef72eac10d8141150a18f46fb8a8904863dec2c442dd826a29f40a08a850c7a0b745488dff8b8e37fa837c13514fa05045428f1b8b8e18f46ff4daf879a28d216ec31f026a29f40a08a850c7a01f403d807f05ba02cc19d80b9066e29d453883cd103e275476b8daf19da29a26d7c09b013241ba16ec141150a04d453e863d05ba0ccc53a881713b622744e78bd71b5e01f419a825f14da1f5c1218e7514f20ddc3fe886b15322d843ca879f0e722a3273ac3c718d538d61be8d638bc239c216ecdaf02822a1409a8a7d0c7a37dc544824300fa01ec03f8a711ac60b7453485c9019e1c8424a8f71048636bc6b18df715120b74534813514fa01fc03e807b14e21c8418f8ced079a29d46cbc339094e24e216ec13500b603c46d7807f00fa01ec5388a6d14fa0504542863d013602646cb838314f20f5c3ff906f1bee2a2404f809901ea04b416e840f14ea0ce449c84a7097a13626d7c13514fa0504542863d013a026403e807b00fe2e545388e3514f20e04145821b102e275476b8e751b5e29a273ac31f193938d603f807d00f62e54538831f026a29f40a08a8507ae2d744ea8ed71c6a0e1448c8a689c6b0c7c04e80991cea0a2a6d7cb95070a365e2f0901e826b37dc54481352161343e6fb8a89013a0264117821305092e566fb8a89013a0264687413582822a1403e807b00b601fc8628a71026a29a42e687f5218226fc4de8c3f17ae3a4c5408d9701d63c740598819217a2d741df8a7514f220445ca83b70cf6103421988411531365e03d807d00fe0504542813514d217343fa89bf187e3a4c540856d1bee2a248608f1a8f5b1a0c3d64135a186365c6fb8a89026a08bc49c857101b636bc1bf8e3514f136be6fb8a892186365c09a822f1272) (ReplayFast.packedGroup 6 0x4e02d8012802f016c00b4ea180b63a82516c05b1459289602d8a249443016c510479380b61e4a504c05b141126ee02d89ba99a3016c6684a0580b628124cbc05b132d12ee02d84ba8097016c0254b8d80b62e32036c05b00d928561dd83b5037e285286ac5610ac62e1274fc05b1016219c2198859106e3a7c1da83b710b60bcc2a48ecf0c26004c0b650d389861cea868c05b00ba004c00b801500821cea867c05b0cb6195c03650cd8fc615bc2b8835b045a00f2865c80710122c5a0a3c8ab028e217a864c6ff0e022622862c05b195a20c4861c2cb06b93e1602d80171f09430602d90c10d5a1aac00950c180b61ab435580151d42262277cc05b0476412439085251df142c61268b1aa15b106c1b550998fa61f547b950898aee041a79ec05b1e79421616682cb06bd40f60108de2949b038c1ba8a4ca06318f4678502f80b6136c26b85f50095339667287f4a04f16e42e185df020d40962a1901f8ae618945e9861b1fe306446514fe7815e041a7e7c80f08720ed417988609d9f071c7674fb18fae1f8439e8a591efb0bdc12f466580b61984332806c92af016c00a8013002e255a460c8c111913dce02d84b316861c743908a490a4e0b2c03648978fce225a7b8c71d0e4a13843808049047d3d8600e829e9ebf1fa439c4f23845e39a274dc7b110c1328e0de8ca29caf05841dd4e1f898216e247bc8f711dd38561ec830b08991b960f786e499cb26fc61f8362835f183c30481af19c929c621b843514e1384608280809c1b24bc60b4e0993c22d826fbc42506520dc26f2c28d0ec936fe6eb89671bc536a612c82869b4317642dc4d99884a365e49789e1108935fe6cc8cf09afb1e6456d4d7992ce2dca6b7c3291591352683988169a5f2b943a18ae69a3f2b2c56483c71a3d343e0e1843c9a13189430d819102d5340e033867899831df45724cb1819e36ba651c0b702d529a602d885b14d2215a64ccacb153a2b245fdc40f1d712e5602d801319452e3e3db886096a31e5c56a45fd8bfa2c043198b0c953304040788142952b146427b4a91853a0ed2546ca890c4a186c0c8851f0cf12a2629b85150ab52a164e086250c36064429186789503040c2de49638b9207644b18cf284d3033c1344a7d8332102a53cc2f90f6d26ae02d8015002e004c4d54a7589ba137c28e84b694db0bac1444a6983862e32517c049051527d617b805d80b6017249cc5fd102d068e13281a28f6b20e449c4003867e000a3d9c56b1a110c0e3e983028e7f016c0c6806c8e771cfc39d46738f66022c3da466f8cde01a433941a39072068a49cc33f0345000e41c8002926f0c8c81e438b81263fc21c4ca1f1ebd0cf63768f6086071f7c5a842438fde33020a0c7051cad04d64058f72813f173c791409d816e40c204dc05b002a004c00b896a8133151439b408f993201f203fc05b0f5e12ec03d873c80fb016c0098017002a28a203dc05b1961017600a8bfa80b7016c5ca8a7d0bbe023c223805d026a0e2c534807f00fa01ec5388a9100b617143fa89bf19420c846fb8a890486027404c80cf193a086c390828b092a0c0c536405b813e026426f84c5026a37dc5448de5013e02642708495067a023c6d48a9500fe01f403d805d14e22a440a08a8514fa171c3fa89bd17ae35244df8ca1094e137c1908447013a026c02d8a2f07160e2409d80c101e20d1c00c821b1fcd0e2612181010b6616dc49c8d0f0fc90cf6047807f00fa01ec02e8a71152205045428a7d0b8e1fd44df844714da0e24181901f205d04d602e8df715122e3c09a893714d104d62ee81348353235c4b441358212090c6fb8a89026a086c38f8141150a023c6d48a9500fe01f403d805d14e22e3c53e8447013a02643f58beb1afa1fec1c3908910c6208c41582851a1e084454c8443076a106c1368a74826b0504542808f1bee2a246d48a9500fe01f403d805d14e22e3c53e8243013e02640d4893f026a18a454089f514d207646858a750fd6177473584e10676365a0d4c07f00fa01ec02e8a711bee2a245c78a7d067a0c84047809b01323b5c4908d89068e32741df83c1018229a453a85f5101604ec41980f510c636fc1b54135826a0504542808f1bee2a2403f807d00f601745388b8f14fa0c844c289f514d2033c0ec81a917e61b04468855d0cf6045407a87eb1ef927d602e8df715122e3c49bc5f5203e0e14536874b1afd04d60a08a851bee2a245c78a7d013e02642e285c909be29a42628beb151a0e147e740b58b8e33ea047c07f00fa01ec02e8a711bee2a240478a91171e29f453c8141150a090c49b838314d20c842e480cf026a2a5405a863d0eda1c7c38e821b092a3dc464e4135811e2a4453c8135067a21c44c68a7513ea1f9c61449f580ba409a4c6c3eb19d124de0478d78826b023c5488bef14f1023e0478b9514f9023e0a08a8514f237dc544875514da04d454a85c700fe01f403d805d14e2090c04e809b0132023c4fa8d030c4e18a431d863f1502202419087f5137e26f45f68ca117ae2d8c697821b05160a14390837f048e12545a78a6906d22634067840d077e0acc2c6846d115e157443389370c362a641f0867b14c934be03f807d00f6017453883210afa026c1a38343193a03041df8a6910660dfc80f88671d362a643cc8e15107d340e0a08a851bee2a242e3807f00fa))) (q (q (ReplayFast.packedGroup 6 0x1f40a08a28a42f02bc01e5215881e2bba909c38f13bd482e34a920aa42318f458d520f96c22b92906c79f14ca2b9a8adc013013600548ad422b84560862905c6210dbe06d40b552098f62096c3a0520790c2480c30d5205846e0d5a901c543169d480620d8adc943311b42348375143147fe1e683a8a3fb16fc0578b68a3f7186c8fb86229adf0c846b751f99012367c7b591f7838245f28facb1d155a172458351f3884a2baa8f8caeb082a2bea112c22515b147be32c8bc0a3db004c0b551eb881e2bd28e2ccf1238947a664c8ad0a3cf0ddc1ac51e585e20bac16751e38fe216e28f0cdf5172e1a845ca51df8fe21f9419d833916d1477622191bd838e46f28edc6a322ea2e3445b51758d4645d28dbc333236d47660e18b949a3f347c56c4a0990e228228ebcb7715d947565908b0b15b62bf44b18ab0a3a7195403651d1838e1fc4350807b002e0be43a051cf8fae0cd419b8b68a39b066c0ce835ca3972b7c58587b515994726406886714111b9643686e4a00f401c5614c41866e31028e3c3cd078e2b2a8e2cae518aa2bd28e1c3f706b147062dc85bb0fa2328c31251bf95d62bec5968eff158946f604481bf169e18928ddcac10ea22c8a8dcc191037e05aa8dbcf3d06b946d6258806ca36720445be91a10c353fbe408857b1fdd46c600888f6a35f2ba4598868b15ad361e19b8d86a35b170c2dc85e1013946ae3dc807ca3072ba45999183158542f65748ad706461dc485e41a395d62cd456281a315b146a61fb835ca34f2ba456b83230749014e02989fa9acb0c8c6b24bc7978e281a8d2cbb915ed468e045843ca3432d3c2428084a33f2b943a78ae8a33b0de41ac519b924234528ccc6a70c36465e2bc857b0109465659491938e9e2cca8bec0b122f9447681f87f1016e44728c8caf507ae2b4a8c7c7710ede2c9a8c6c29d0431462e21c843b002946263a78b28a30f1d1c55c518595d22b7c7ec8a9ea307068c56b51818ae6188a30ec61d0fb61882222c089011611128bfcb771a5d45f60c6816a884f109c87e517b8fda1d0410987e4a2f32c6c5738af715aa3fec55551778de62c12858d0b1157945d62b98de0a2c7458c581506386ea418a8b9c08b0112110a879c37b21e545c61bd8356a2df2ca48b6c743165d45ae3828b9e9dfb1bb477e5169862a0b3a8b3c835105e0fac43f51658e9e2c9a8b1c63d163145862b9861aa2bf457456b4cbf8fda32fa8aec74f15a540fe3f885be9f1340fc4d7842b1f11456e3a1895e9caf3cf472b5159838606f41de5157965a18cc588515590160cec1de4b7d8af62df27a8c4211ea13d2611d837306bd26ee4398f491375454e34d869712fb00544be4fbb8a3a148c37345a5866616926cfc56d1b3e3eea70bce1706b92e262d0859b018217145c44f8f8cb215b463d882f18a2063c0cc8d9f1f1e188a8a8c4a309b61454249514f80da0fdc2e04da9845a36a28a6c52307ed452e3f28335066e01028a4c7e106b5451e37e8b4ca28b1bf439b51438ad645062ea8fa8a27f08dc1af513d90ba21844038880a277039c0f251398dfa1ce2783c14d1e0d44de262873a9383270426d51338d5a44ca89acdf5172e1ab43558b94a2671aac02e51318dfa023a897c6fd1ee542f61e690bd120b24141d2512d941a20cc1ff8c50a25712942cd4e1f8ba2387a894c59f149203aa893c6d10d96166a140c313050144963148962a1a71ebc869512387ae113a890c9f50e79447e264874092fb004c00b897ca23b44243a0511b91e622aa88cc0cd0ad1445e6f283b4a22b132426580130081444e0ca81f09a63189c69851118eaa2b02736c80d1cd9443e11d8ac098770f1c75c8c3b127944360cd80eca21701b425a859aa2131c14381803ca20f0b0c18b51058bce19942ce5103846a0d6a880c7af0f622e52750cea10aea170a87fc4c10b753abe5978ac715b6376c59442b183f60b6c15382b0997332e43614e17866e0cd44be47a98f561ea22e0c0e306b116ee2dd85c0931f18cc30743f787f20fdc03648f787ae003c22683430056099c158c25511ee08a20c0c3d7127e27544f18eaf089e2d7467782b11c2e06044c74ca9889a32a41a150fd8fd6174c6ee50fb900e219476550f9906220bc3358cac874f202c3f2433187560e9c197833107a20f3c5b350f787f61f5c3e88357106231d416585270f1d43d61178720a1e708b41ab50219cf63ca47e64e55846a1c8a1cbc9e313c2266447183970ec91b264df89bd187e2f5c7ba86c91caa1e848104e558852404472a88b31dc91b264de8bd71eea26fc61f9011108231a434488b316aa1b2477250f18fc608c4200835ca1db1ec442c4e73a1da10042018e72a1db1f8c3ed835d21da164c6288834a1df0eec0df816ca1db1f8c074835ca1d70fa41f3806ca1d320d4873c3f507e601b2872c833105e0fd462850e389ce2db2739c7df00da314473950e18dda34a43bb8dd284930cac1248e2ea1bf27844848e5ea1bb05b403681bf07e60a6c1da50db8fbe1f4c5ad50d9a1b22afc3a68b22a1b31d143a98ac0a1af2c9c3a98ac49ccf2c743148b1280b7016c7334edb80b63b6a15fc05b057d3d0602d8f409e6b016c79a509580b64252006c05b001932b602d8cac994b016c6524c5180b63142603c05b180d315e02d8c5698f7016c63d4c0380b6300a00ac05b0029) (ReplayFast.packedGroup 6 0x2c6c57b921f15564b1c0108eb8a6ab2c24585921515462bbc93e8c811fb54d4e44e8ffaa6a31dbc569534d9b0a4d329a7cad30ea22aca9a6c01b0af60184312534b901231ec9928caca6930f045d2471395ea2b945698b2916062c643898aa8a68f3ca47ff52f396ee2b9a91fcdf10b1132a61868ca8a09f413c6b78d2f0efa4bcc4ea89210e8e34dc55b481f939e207a91ed241247e48f45945345898212f427b8ff0a47f1d0c91f534385ea098a9a0c79f16694cfe3cf8b28a67b2bac5848b35163e2abc57d8ad923e209b299dc70114b94ce604080850106352a99bc7e724ce215c8d18a78a66b0ddc44b504fa09e2b92999c041010a4b7a907d20f16514cc62b6864f0bca166a50ec3351439257e009895ea65f3204917532d841200fa995c01b020d4ca62128adea64f3f0456d5323901a1fbc45b932310b54c963c3865d105d4c8e8128a789fe3186c7f886249cdb1fbc8d18e6ca64324ac1d2531f886a10dc7c2490586520f1c6f1840f12094c763c482330e454c6e4cb8829047a1c8a98ccaef1596327455053178e9e2bd28d1c08923454c56044801b09ea05ac3125313831e01b295ed2bd25a14c462ed81069c7321b471c530f8dea1282986c4bd204d37f605b8dfd0c4a4c2e28c861ea04b20342a39024a613340c30f5307898245d26dac6f31b69470e1b991c2a60b0c542334e1f8fde387a310c0690a4e1882981d22f16554c06406843b01024a662bd9298a5ff1464312527d95be49f475a4ce799ce45f41cf52fd8fde39b24afc015002e257a97dc4c125f3317c81352f784a20da26a5d1ed002e352a97ad29109ed471657a8de315c940c68e2922122c61ddc6f18aef20622bca979d1c710314a3e033928ea5e31f5c1ac52ef820200f2976c1a503b94bae32c856d101220cc41783f1195a149428d91fb073d250e4a18bb8a5d33c746cf52e78b9a172c58052e595a2173454e52e385de08441314f179df63c5a970c41d0ad14b7e2ad84d8a39f08dc0364ea5881a3a928a6cb1f0b9a2aba831c5df2276418c25291cea0c744ec8a0914d20c50a0612b8280a5bb190440b52db88360602918cafb24622baa737c7d71cde473a96cca9f1542315455752d78cb23e7292ec33924b90bc617883b69bcb0c8c4d74d5797323792310c61b1aae188296ac2990769411600b9044a5a700640764bf997f226fa62fcc5f06761f92968c56d0b354b3e571832315a14b365648b7315953f7e1f6823706660d5a3c2c7851fbd4b2e04284f6a5930dfc0f78470a58f2b9c62a8af69caf0ccc72b806ca58b32b4419529986764a620c2c41d03094b0e049809508a14b066568834a57f1a0c3428b5516d6190c1ed881a8c970f7c32552978ada178c94b50a5857a42920c2cddf03094a8640892a088fb14cc23e8038a57b0e7c2f58f1ca577266461f8cf125362e721cbc9e1072e32aa95cc4bd00814ade070839ea56b08f44cb8834a56726643b352b1922a2792957c6470c8a229a5a5c5eb16954ab6071835e969715b45a552ab8eaa2ad2947c56d01d24a3a934c84124d220f2954c3e705820ed2935d26b16654a4e0b0840aa3334a4c8cc52a79242357a952c3af09ea1892951c3f3132d4a8619c83bd05f6059c00a4d1d8676347294fd0a3047a265a4f9c9f3107d4a3e86785a096fb0ccc0b4928f16f94a762bc861f0c360584279806ca537189c271861aa53305a45be9053076e189486791d3033a146433c44658dba119436f514f86ea453a7c2c0131f09474e32891d2a52f193c2cd5295866615b400c816916fa03849478657047a46da949c4f501094a4627a80169a0701ac681528f8c4a146479e928d9b460eec178829ea5170b2420552898dfe1c0401e52878af2005c0b38624a50b2be41eb8ad6a507109482a52819e7a0ccc91b527f8fd6368293ec24d157142fe76b90bea4db46dc19982bd24d949ee020803d0b7549e687583b8a4ef2ae43a88b02980721c4601527585e60bbc4e54fa98bda3ea2939c5490f7149c619987e4a4df0ed41738468a1db1fb487651eba3d62b92904c7ed241149b679e83b4a4370f9c14c921aa4d7106c57c52698f4a494a933c7e710b549965b1907ca4c7204430d861f0a2e0584036526182ce0ef22a2c5450a921d0292fc3390e0a463412e8014a4bb0a6c10c525b8fae0ce492a52598e962b1a6e9c7711ba6043a92bce690f6d08961128ac4a4ab020c042808123553fae7f5885ea4a7106c57b525195ee493e1eb810ea49b0ccc1f29062a49712d48db46198c320ef2924c1670d2a18728c6d18d0029491e5bb924595ca1d4455a52358fba48d2921cb2d164e1d1c56252418e862b92828d051166948fe3da8ad2a47b1d1c5634d6d884a35b45b04ca78ada47ec6538d9ea47702248be505195da41445974ea3a45e3a8c62a504f957e413c57a5239881e2bda908cb0524222cb291bc35d06ae0df407652358fc6188c0228e12a1171f9c4068869211535e66bc8c54a46731544b38dd6a4631e7c6eb522f849a38fa916c81b238e2b246778adca457471c8c28ac8a4530cdc4c452279e52375a912c5730d1e186a911c0b70079304e2b98c12a4432bac571863d15bd487e573841515ed0d8e5768b3506c62bf290ed20d1079486e18882cea4330ca41d4506995ee41a4560518587ae2b72781cf03150528a68c28ac880fb)) (q (ReplayFast.packedGroup 6 0x41c2df84830e3a314441588291d854e562b985b90b7a122c04e8624848b0b241225393859a102a9c8cc01103537c66f88cf2a71f1d2c562538d86422ef245ec383117945c611d9170a6fb20449be538b865a222a9c4c75115794e1e59193018e962afa908d211160925ae354930092bb1c0437f895d0e9625aa9bcc06926f14a0638f87210a4a4a049bcc0670f214a7e3a58a9aa3bb0ccc79e8f4106b208f4071806c9caf0ccc408934b07e24de472b88290cbe265c94f92370af605a468e89b5053247743924e5787e220448518c510f0e1e240b08e57136a412c14e8443038e02242485385a0a60a7a9c1d37f0ad14e061eb8f3a9ee33dc438e872509c20b2415e931d0dfe347401d537f882e0c1c228537d8d5210ec42d537b864233b2970c1d90d8a1f14229845107a60f5420f92e0a6f3218c923cc7b248e439a9bbc63f03ab0754360537592ca234c76b82d4a547204441792a310614dce1908d48a5774aec4f04f619022021c0b3861f0c4a146436d8d0307763d8427b53718bde2002914c74315e90ba611d87211e6a3be42539228851708ec79a828785160a1c1748262a6df1d2c55b536d8f6a200e1c08802a6d7278c19088e2803f004c00b801ea6bb218c499401f802a007a9adc5210ab54d1640489baa66f0c5411c8a2ea6672454470452b8a6a14ac3e34c5d914e317444244138826359292dc0d10c7e162a454c0d10b151eae3d588a8872f1dc41cb4ee5a0223b9286ec01921b947e619d925a949b19648fc43f987f2293294ec811253947464089298a03f13248e8498f8abe263a66bc80d203d26ee43989bb19ae2812905d24924154c9601d9332a1bb43740b851679016459a713c80f1c4d4af632c92bca4b71f8492d526f885e49ba946c333251947e68fc92d0a38315cc8e0515b802e456a8bdc70522f5431603590c4949b019c526504b8666412a98dd31b26954a1e4089286a4db01ac9364ca78b32329a8e8c70323a146b63f591aca3b720348ed518d86724632134c5c904d13ec600e8fb0a03f1a8c80f407f8fda01fa74fc3eb1d3d34de1908d36801b20240064e6f8fc639ba831c56b20c538e634f8e389caf204472b5199901a46628ffc32323fd43ce19a90f29d431fbc7504b5b8fe22d6a791c7011e453a6e3f68e9a97771fc45dd5095900e4252941c391250536863478da0a63b1c0498e52d18cb24b42923c809264934764088d1c941320245044f8f90123e3a8a9c69922a5440e19a9102a147202c8514e338fda38ca02dc2cd00b528be1bf8a2e9fb7024c04a845296bf0744360445588aa2d7c4048c6d10de3f6c3f585730bc2358c2de85b9070a0df425e84c126ba491a530d259165d0ac61588a60a3731db46da4fdba3722d7c2b98c210ae61fac7ed52318a361e3a8f8c3851ac547be1c38beaa3732d7c32e88090fd615cc2ee85bd268a16e2510cab115b609b457e445596be1f9c43187fd1012499c695933714f241ec5108c0307020e0c66884550a7a150c310804b1066136c9a691b923de15e43125051868a37944884cb191b205525afc7eb0ae62d7c2ec8da1187220042de80f519620dec8288799209e4d9c5b0504fa6d22b9a658c5730fd62d7c2ec85bd01ea200461c8da11ade32c41c29051209e068a658ccb115d62cb457d8ad9166a47c45579349246132c66b78cb1209f413c56e8ac90ee23872827c799234a2d849ad89e299632c2c56d8aed15621dc46584b5f97d62d7c1bb8381209e4bce9798b7726d31d2c55a51a5884a46949b3cd4d1e314d960ec894296bf15cc3f58b5f0bba1fec2de85b9098212f443e880d26bb3fc46fe8b4f09ee4a249ae53639e6a08ec14582870626098a9b0c2951a254d7628d871c9e6b08d479a535797ce4d4e1bd87d326a54d564f1832908b53a8e59787991d454d4e3eb8ef8a47b48f4677532f8ad21b1a963d1a310c1490637f871ca47b116c4ea51bf870a22f25afcb5f230f2c9c82cc74316592d7e5af8c3916be368469791871646416457a4da18ae61fac2ec85bd1b4220344348a68a30f2d7c3a18af70efa0e4c4348b2f0f3236fa78fc8750be63c7a82ccb29267e3a8e3b88dbe96bf3a8c5af904f90d64c8a5afcb5f15d62cb45848b1f15f641648278ad906f60df45628aaf081e4cbc714504f95f62c7c57583c1209e2abc1c291bea2ff2bac56c8b1f1612413e207826c96bf2d7c82c8edb1d4620342b98a850bba4b1a5afd05922fe2d7c827918715522b9457a8b1926ae2b4a8c3c74322fd413e2b9905922fe3a8c3f385e1070a16f407a904ea2ff2b9c5918ad522fe28e41c28ac096bf2b7c5818b0115de2b348c38b5f070a276c90a93531545416682c8ea2a2ff2b9c5828b1b15ee2b549ab8aaaa0b31f9c5f44eb9865241649174ea397d645fc75c917f26be3a8c5758b09166a2bec8f89241247a4d7456c524186f6490a751d17f26be4904751923d070a1d0c3894ea386f60df47519354a6bf2c643a18b1aa2ff0ddc1c0917e9b5f0c8c6d752c7951a1382908c74316053ae62b987eb165a2cbc908921f258e3ae461f85e106fa35bc60b535d84da0e145574fdb8bba02742de4ea38c7a3f6c57e8ea3158d3f6e31e935d18aa27544ed8921113a3f6c9178a9aa6bb2bd43a38ab6a6b7248469b4f259e4a06029acc0b1031a03b29abc32312313ae65738b2d165e) (ReplayFast.packedGroup 6 0x4aee32e87e91cd626dc19c8dbb250146b640885730a62187c3f491ad25431c0c382803ca35b1fa43f283391b7646b2948c08b011215e4948861aa5270c845694dfd950a2a346fe52818e7a1cdc17b87b8a4c31fa412d873ca48712fc7d851598f322c82755c8110e720974108926121a13a462ad89b71bfb010401d84da98bf2044298861b2366010401d8a8909b525e639e89f50e6d257640882150fd21bf42b98f7b0fca0cec01e8dbb0e7a1cdc7558e911f61115637e87e9250208d492a42c58a8614fc39b4215842a307c05642178c4a05a41d793a70fc9085605687eb0d1e176422a8811042a21d44bc83c8842b02b4347845510221fac2b985d90b7a49fc6a78215066613045f38217248629849c3879925764ea210bc8110fca37f44ae4215815a1a3c22a8d4f10221fac2b985d90b7a49fc9d984c1097a19cc62f804106721f9410b821522b20b14206810723e24eac53042c58672204495083b5077a0b1494953b3902215cc34785d90fd63c0c1e44bc390222f0a9d4cc0527514ec63798764a75f4e3c59653ad965a2cd456c8ac526820c841268c88a757463c3cc9243107e278461f881923224ea41eb934ea7531d0c57b5251a4a22b529d3c6ff0e0202129c9d37927252f0e19d8bc2a74b09343cf8c88a747474c94e42bf8faa204415f861ea743021c045881105e627d41de83b5050a058494542998a620a7414c929d01054e7e9cb871d0a3601b29cecaab0e862aa29cdd22915ed4e5e39082cb0e3930163cc8c04a4930c849c84d4f902221bc3298d4f254626341fa90e70a422e4437186dd249217cc0f840ad8ae61fac05686a3101a11542ee91750b7a130425e8a6910c62a349798b950872474401e8f7b150a041c400812909c14e56219885aa6534d641ae52f3a0f62e0222fc0891ec102b6056845f17d60ddc1c092f2a2b72b54548c74315a5117e99486a50d42177440880ad0fd615cc9ca8c5f22b610bc3fd880108be0e0c626833915214e562ee88110fd615cc5f58f7b117a31343fd833b02d2004c9b2c45f05e14ca62ee8811015a1fac45e83c8a50f286c5298a8716d949f62938790807b010401e85c2a4f32b641908ad9193a2aba90fc263051142c64088089010e059c0409287053e146493c4f7b8e023dea178c2f107753c0e2de85b9020212f49448f7b16d131365b4810718993aae2b991ad0c492f965518b0917ca2b321e4c5730b7216f49ca84c11d5503ce1908918815b02b453080ad0792012c07984550d4219ec90689e313ce27a44908995130e227478185dd26d2109493e936f234a12e4643874b153642c46e5c5c903b2372a8d2c4df09ba14742ad4f0396362bdc90f8ac11c522aaa1e4c0f3015a1fac47e92f2815b03cc22a867b0fd617745f38d6f23e2288490689e313d23b5c44e8509015a0f2438940ad81e617743f58be723e2288422a867b01590f261e4874326c93bce1b58f192401288657690551616288459040ad9ade48344f18ed7015a14265718b0115e62a9c56883c119d902b690689e9113a279c4c389e11212278c38482650bee1e641e480ad26c90f269948aef15462b347fd8ade815b3b5c6b780ad0b922a7c5508a9d07822ef42bf8344815b234c0298ed71ade02b42848add14862b2c8d29319084a32247ca8ced01ee094444283c911de08a2284d3771e06234c02989211ade076428486c50aa23bcc2128fff08a228ec6298bde9de7234c0298a3f25c22b22056c8d300a624846b78a9f15422a7451984250782397c75a8d371ab23e545de8349015a0944779520da41a29949008842a6cb4d9457b53759a2a2b329b2d21f15562b541368ae681e717740794eab813a2a563128a950c3d31de2e4937481e703cc43e8c7685ab1d4456240f390221fac2b980f318be177407988110fd63aac9b2867b196a45bc132926913c6279c4f4896511a63b5c4c3889d17ce48449cb8743143e295c5458b1b15ee2aac56a85c905a94e5e50d8a5315ea2c645698aa90b924b829b2c5730b7a4e5404e81070c4a30840448a949ee313742448a749d5703cc8f88cb5a70e27e63a18751158107de3a88ac681e720443f5857303ee1bfc38085dd16d227e40798169160a2c045778b0b1d563dc433d883d13d222743f5881102d23dc435086a5003e2a8c3fd8cb508363fbc48d84f7077e1e1c41a4e5784721c92079c1f71cae1fac07989f9272d42b6067840893f31fac40886ff0ae61c045b481691ee21a8435280130fc2040405f8beb126604cc65a8fef169e2a247cc40f38fd620440fb86ff0ae61c045b481691ee21a8435280130cf61f8472b88010ff60e1465a8fef13f203ca65ac997105a0a6468e40f382d220447f78835169e0efc1fa872501e6086c05f80f5215a2b6c57e8b211562362465a8268a15b49a44f190ad06422b545688acb153a106c9b250ad9dae248485693189ee315cc2dc85bd1bfa14fc31241f78bba07dc3f58e571ee24e5e1c388009ee307dc72b85730fd60e9c19c833b27361a849cb865f18a219742ad8b69094e3dc29cbc5730fd60e9c19d833916d2395c408939718a205843118b4f1e854e5e4089396a7371fac2b98b690b724e662418f4283ef395c2ee81f6a72f1c7441a84ab21cd3b0e32f899718a23b720fbc5730fd60e9c19d8339102220043fd8b69070a03bc9ca86a503ee)))) (q (q (ReplayFast.packedGroup 6 0x1fb43d88e9b10ae10d444051c5a31e30fc4cc928b173a4712945c33d164d497e71f8af296b31c0c5ac801693d70ce44f543e787ce0c4423351998fda0b143829198a417096c89c43c9879247a63518df4a3a34744252803b008246928e8c56d0b36195c992855b097e135a8d5cff109ee2a540348ca2a32f096c39d516b98022b4288ac1d7089d422e19991b707da0af41dd508189162962781c7af258d145e38187e48793145c3f3856d101a1a8c2e983c91e06429c65a507987ae4922600c3d70ffe0c84600502f8bda429a755c3d90ad1064e0fa8193032e167228bc7e70ada20343518eab0bda200464590fd02423fc42458e1f03ca145c27b4eab8d461f9c40685d3079129b68d1843d00f629b26e8c55b09ad36766b789d513b63b5c44e8d9d23d136861bd8fde801b00349684d9d87ae0d0a695c56d0cb24bac419800d1a8e1682353c80d0d4e32fa5cfc43521d925ae19b8b9e8e571fa439546a9858a122c4bc408f842a1fa44088137011e1aa421d937d20f2422c431896b067215cc8b5496b82ce10ec3548087011220444b584550af20ccc30f91d11a063742047c1370d46023a4aec37d1b89089625f8a58811f089409b8811042a1b3c0478215102204dc36780190af605a429880130c4a1ebc2788d2b12b91b3e21c8e9a811f08543678705026e1fa400a87af011d1b3e1128137102208543f486cf0fbe1c0c37e80410076021462f8bc109b6147c2ad46cfa76e1b3c7488e9b002d1b3e3d784c70e6d08966d081379022085409b82250e061c143678167038e18626a7c6fd0fbe1fa426285dd1ee216fc400812900951b3e6a78215044a1c1438187e1026e20443f486a10d9e01042d4911502d21fec9b288008db7265c36d4d7d97223fba6a7c215098a085411287050e061f8409b88110d9e022c04281691953110c22a46cf8d9e01ec9de873a8d9f1b3c868873b01060bbc5e146cfa4e60bcc5e180828c33021c040833b08a90fbe6ce883c844b04dc1f781c7042a089404380890f721fa419c8eaa87df04dc40882150fd202648d58e9104fe0fbc3f1861887df085440893b5042a1fa409b809907dd0ebe20d8afa844b089410a87e925021b3c043827f1d220eba367c2151022089409b87e92356059c0e384bf23f211569c283bc87df3a444bc91ab04fe0ebe5e18dba85ab1b3c36987fa84ff0bbc1798738844b08543f481370133152404c4137875e085409b86fd0e0a1c0c3ef822510ea311c13f8215010a14c45e0834e844b085409b87050e061f7c112827f936e020c04087b921a108961d78d4f042a04dc382870310220224045808508864a6209bc3af026e21d41128214832b0b54593413787de09fc19c801d003208541d78195011602246a788110fd22e9c12c82090422110c1de8e970c2a04dc22a8819a7261c7a09bc7e90bde130c2ab880114ea1b7c09b804a87df085440893b504fd0d3e2ab902e84ff0ebc10a8811032a465c04587e9174e0b143128169010a131c39b853d04be1fa42f784df04f22002122c583158d06561d78c39032908963f49080832b4bfc19c8811042a1fa40ca822524be021c0b387b90776084439c4225867208241058739277a0ed20cac2150fd20ebc97f92810bde200400c8d4f102206541128f3d07de0d3c76d86510ab2497c9058b4f09c108968c783bf0fd20ce413f824524be021c3dc8eab0e7210341238225195220646be92a713a909fe19c82591ebe1ee41768e69277a09fc9d04195875e17bc00e80191a9e085422a93930e3e1c74119928b099a474c0ca86dea5ff08543f493bf250226dc6dd52a58f322ca2654cca915b64a945694ca9995207dc952c83f13c230fc6944ca995ea2ca422f8abe844b2b1456c8b2715f608941908ca8936f20440b489b70a61474636d849104f701a413d47319abe2b4222fcec5107d0ebe4088215075e022c22f87df0e061c1404281690a62189428c873112bb340c33c829f033a3472398c3af1022117c3ef82150e0a1c0c04281690c4a14c428c808b011225748738d1d1d9a1cc4221445f8ae6117c19c881122d608527b0c6ed0f324ac26fec29b0775117e1d782150fd20b144ae83af232e08543f4845f1022186c3128d0302c205a40368085276612ac263849288bf465c40893b9074e4a9404243af90220ebc22f87df1bfa47440b489b7a5fe26da22fc95d08be0ce41d782150fd23a4421885731ec13c8657e8f21158d3d86408821527523d8222fc95d042a1fa422f8431085e46aa22fc3af12ba08543f48e912502117c9dfc5790af64eda22fc167102208549d4845f0c4a122c8fc4e9192f201ec5c68738875f08541d786fd0e0a1c0c8e8865d17823a429dec2f90f710ebe10a87e912ba0ebc19c8e6aa7771e643b786ed25631d8c958883e875f1fa41d793b98af60cec1d343af90221fa49db8579074e0ebc312848b25014ede01f80410e794ed619c916aa05f130c81753b39bfa08543f4919724aa2a145acc4c716b137f610a87df0e061c1437e8dfca75712fc94053a986662e7a95dc871188d474610a87df0e061c1462f51ad90e226324aec2150fd215cc95d91d1254225744088a85235a4ea419c8b9ea753340c92a8dbb0926146433c8a0124ea0a7a9c3c017002a00f295dc215235a15cc95d84cb0bba478a95dc65d0ae61fa495d89b72541) (q (ReplayFast.packedGroup 6 0x16f47ca84d3084628445a0412d810e15cc746808b136e020c19c8f23168104ae2458af9011a057c5838b1d166218f440686a30fde133c21c8ae918aa276c44e89cf124e275449083c7081a0ca41d28bfb028a2ab440685730c4a10e457482f505f22be4043808b152a25b45b28bd30b724c0c095812d14da2b0a267c88110b5057e3f786a3101a057c21a886710b5057e2458d1915d22be420786a30ae6023458387ef163a021c045880d2186384c5958e8d23562a545e985bd099e177c556826d15ae452c864815f18a2433e392823b0e962b0a861ce1316813a3600d930c9c2715cc043808b1c2534662458ce78d461fbc4068573011626dc0438d191ef64c344c44c1595be171c571448b811a339c245880d0d464a9c0459017168a1d2460a448b8d46022c67390170fea339c3518e8d2646219c5a0874915ce48e44de8b63137e24243f78573010e022c406832906d603d45e9848b152a05148be93c7074a452c1df87550fc2443c1ae448b8036122a84fc33d23d540ae571840f15e5405e3f78573101a17148ba85bd097a46aa746c7ef0ae6339c043808b0d46384e4068e9b0f620bd45b28d85a35613145e94d4b8e9a2ae268cc80d0d9e2d02673c6a3101a1b3c3f7808b0ae626dc0438b411ef64c340414c5f932e4a72620c05f15c5305667b8a4498171d2458d4a45948a2c6a4e0ca8913810e861e1844d054a0e825cdc3c316d52d9600d87030e82122e2bc848b1a112d2e3a48ae6948b42bc59649f7a4be2b8a4e1d3891631251e4199017105d1cfe6b78b648cb7012484f461792da18922cac5eb20550f263f68a58873f0124142422b923e41f20f8cae3153e346456e418b80b6430a0b5cf8f257902362b6880d011a193c34985e31816186c0b58b4f0112155c29f86dd0dbe137c436818b03e204bc804416ba52e0236115808d0d4605ac3f783c9101a12cc25789c30ada165432d839f240641ec9a68d088b2b12cc2b6880d0c36187c97f920724060c6c6c2843d10ae46844a3845d14a10f2640683c9096612bc4e192a70fda329c252856d13ee196c2ca8a451512185c9018b4f0e7e25b44308f0321a6468426f8c4114bb09cc12f4a458fda15b44068625148a05949b28a5d01012916406856d0c4a1fb468491ed1c26006478190d32386097a4fbc7ed101a186c9039203169e46f421e885723320fdc22e833706b1270e653856d0cb2308430d89c327b905ae115808d0d464b5c0b5928f0ada20344fb8a450fa64e7c9cb90cf0c352916947856d101a4cec52290cf0cae08f49cb87250dfe016c9e44a458ada203430f831b19cd27de3f693850dfa4cec6e48a45276d05ae3f791e91f3a195c96b808d04564a3c351856d101a0e7c83d934d1a1205ac4b69026873f0f242b6880d10ae2184440845d08b210d421b8a511a964c54042870714890ae61cf8bfc845708ac25993e684571a8c40693e70456195c867808d272e1c0432d856d0dfe4ce415c8e1f15290ae605882b8935708e4141490f8dfa4e5a211cae915ae2a3c52d8a23217a47fc482840d0842108c14a886111161e54487885f061e15443e3496d8a7e122c54a473f803a13dc030853f22f50e7e8c78c3f1332205c945431ba0f606fc43042cf86fe3052115c56d1ea64f3a046c6a3101a27dc0469295045612cc199880d219e195c11e83ed27d209d49d391b72786005c2cb932484571a8c04689f70966203494a83330ada186c30f839f02ce08ac03583ed04ea4e9c97a422b8e7e146c1158299846a3a32115d29d18bd023635183c9011a2c941158b9b101a15b432c93e484570f240468b250d464b5c5cd408d901a27dc3518299094a12bc4b6878b011a433c2ca8599211646dc0b4823124f502362578f3d094a0ccc1e4856d101a186c8d99263011a13dc2a1829b0462389c1da82cf1e821f4c219822b063525b614c84af094a1a8c2b6880d0cb2186c70f84f6853320344fb83331f3a433c1f6827527d2189c96b86a3169615b470f89ab208a25b44af85cd1c0909d621c92d4845709d4115408d901a0a6404649f78d464f9c40684b313ee433c2b685d127d64e9c0b48625151214fc26b53eb8ba24f9c84c856d0d4626dc2e893e7101a12cc4fb8657219e3dec99286ff272d4e9e25993a7272d2e6e5cd8b4093ef15b430f853102c227da5cdc3c9166215b440687ed0d9e389c3ca87af1f0a059c30f86250c4e138c6c98b9b17394f969f2861aa7d3203421d816720a54f9e1e491e916814f9670f8b4ea7c71dc44eb89151b694f8637e90b2a7734ee457353858fda4e129efcb510ed54f769608e5d0f1e384c28653db839e15a29ecc99927614bae2688284a57b1964975882f10664af4166878e8a1b4b0465690c28a0f143428386bea16f1ba485b8efca7af1fb41b253d59c9220d29e9c79716454f463818705010527de2b6859b13ee0e7a95ec56d095e146c95e8622a79f15b430f8f1d073d33966728ae6a79b1f341d253cb95ee2cb44828ae6a793361c99c53c795ee2b546b28ae684671c04119871ea78b3144036883505921c7a9e1c339002a0a748c583b4a7830de477c4ce595ee339459653b995aa0f3459653b3905e20cc97590179cba405a9d4c6a30fda203478153a182ca2a529c2c6fd058a2d3c38e9379273d4d96381870501014bfe2b6861b0116021c5a78ce6a54f) (ReplayFast.packedGroup 6 0x2363a4801f10da21940468693101a1b3c21c929909764bf417b82ed0fde15cc582839f06663f3c1f693a301064cec5a0439f95ee2b5492883d706423f644ea8aab1dae36243aa821b073e2b0225dc7491659122e3f78573003e1a4c5e993110b7111563768af4842f0a541d141a1a17e27520afc3c71cea008440e401f811a007c10a86a30ae61caa095d1cd246d007e00f8b1d011a2c1c0d08b3102be085c66b84e302562cac0e7d3e3215d04ae095815f042e2f4c07a86a3204a4bf4206801f03422cc40468ae9160e2c74857832913aa24840e786fd1396091c1b341cf811a007c58381a1163a2cc440686a30ae604ac0af821719ae13c404490af13b2261c4eb891513aa25943b884e30fde16e42e28bd30a5218f45748a8f14b6288c59286ed067a409c2ef87690f3a028405b8aad052a0a4430f867902e63c140e787bf0d8d085e260812b8d4604ac00f8f8514da4bf43ca808d160e06840af821719ae1edc2718b1d166242bc4eb8915173a4e145924217803e1a8c0958f8514da4bf426287b68343057c351880d0342409445b88671b59068600f86a30fde20340958f8514da216c4338af925fa1edc3ca815f163a15cc0d08b25098a2f4c66b8103013a2d3c30f890f132d06860d0808d160e296c51187ef0ae6203424884c5155a2f4c66b85c903b203d404e84e30c3e0cf431389971336267c4d082a311a6261c44e81150d8e4dfc88c415f82be1fbc2b986a3101a389c10b80890a86151c22a42178d461fbc713812b0975057e00f808d160e2c743f7857302561a8c406848b15f2085c7bd815f1c0a2f4c07a86a709e213d42a190e72596485c97e8d1d02d20404206829f099e2ab2353c5730fde2034702808908ab18940b4902682bf15cc3f7880d1ef61a8c095801f1f0a26dc0af81671312189462f8b4f121d085e59287ef0ae620343b7821717a6115497c8f8501ea122c57c808d160e15cc40690371b0a1034556809d1fce189430f84f1132e133e8458ad7064209a472c88ce88ab03d42458af9011a2c1c3f78573101a10ec5c0816726fa040c3ca86250c3e26d455684e3105a2b5c1dc8269051a4acc4684217901a085c260815e842f15cc26584c91f0a059c54a401f803e085c351880d204a22dc6d686a70ae61fbc2dc85c517a603d497e845908ba103404485df1fce2ea41ac873f0fe9085e22a801f01121fbc2b986a3101a1a9c5be86a30fde2d6422a801f101a133c3f785730d46203410b8f7b09ea1b6a5bec4332532409a5acc6a30ae61fbc3538b59003e022440692f896b32034046857308aa1a8c542801f011204ac81b84cb0f5e2d64219917b0db704ac351808d101a02142988d03053e2df436d8d1c8d4f130400f44558d4e472400f86a308aa36b68128e6c88ab1a9c00f87ef0d4602242b9812b101a491c7bd8dad1c0a2f4c2dc80f50b8a3a342ef9027242e02745d485310c4a39ac22a89970cba20b427186e9081a422c68e87f5051a26fc4de899916c634549ef4e058fde15cc40685470a7e085c97e4dad8fde132c3d791448d4f1a9c00f86a3011204ac6d69025264641dc97e4dad8d4e007c04487ef0ae61a8c40692fa8d4f1a8c2b987ef003e132c2dc85c517a603d43538867101a40dc20680891e063614083809d17523f9c3fa85310c4a26fc4de89970cba20b4271899916c6422c1dd90b7051a34549a887689b0b15cc3f784cb0bbe16e2609cb2d1b5a2b5252ed2e71546171c553449182063eaa15cd23922f1007e351812b0ae61fbc4b68a6d25fa1edc2b986a3011a203409587ef12da29b42488a8d25fa007c15c86fd098a335c6099203037a46ac30f801d1a0649f439e84db14ba1c9215cc01f0d46405c09585730fde25b45368491101a4bf43ca84c519ae304c27181bd0c3e189c15c4d1995ca2bac9108e0494db15cc40681c3037e185c5e9449182564bf435187b7101a007c2b98d8502564bf435187ef0f6e203442d88670f2a007c80b857312da13243818cd71826138c90184f301ea06f424887f5132e243c4df89bd1cd626645b1831f213e0daa4b6c013270d007e2b9812b0d4626dc4b692fd003e12ee3db86a3025615cc4db896d25fa02344068a6d0976059c54a861f003a340c858496d8fde10ec8c580170079007e351812b25fa1fbc3db84bb02ce203442d85730c3e20a44db92a10c4a480c54a8c5f105a0ee415e8723051a25b42dc85c51826040c07a84e3136a1e5424587f5003e26fc4e38999192234643b3876f26a22bd41348aa889772e5425d8bd29a3304ac97e86a30f6e1e542b9880d208a059c54a862518be138c901833d121e2c6200fc6a30ae626dc3f7812b25fa1edc950880d011a007c0b387f50c4a25b44de8e6b18262d8c18f80f506da091c5dd4d09a0224abc772425f8422097a5eecb0115de2b347fd8aa296cb28bc104826294db1fb426749df8e0a277a508c0fd06dd134e11a93be8917219c406843307d6216c5ee87d72552265c4c6442384760de41ab415f8f6e3e144068167087621843ea82bf0cba187a096ca551e7e2b0a095c12b0d4615cc046872b042904ae351848b163a1fbc0af8b31025620342b9843510c21dc474d8b2b011a2c1c85789d7122a36d42718625028a1e549d889cf124e26a44ea82ed0116021c4fa874b158604b45748cd71a123fc419482910142))) (q (q (ReplayFast.packedGroup 6 0x3fc2d6803d09822e5201ec5df0b5a11841898a2f045a040425e85b30b6a00f207fc0ff0bbe0dfc02480e701c604742db92170a3a12f426e45b7803a08b479a8c3d002a130453a451da42e128c1fb806d062a16da07fc5df06fe01246d4873501fe2e5426185ad09be137407392170a7a129c7b88cba81ff0dfc0248da90bbe03fc0e181e301023b9c25f80e309be137428e83f7260a01b239ac25b06260a222dbd21f00f7022c0438313051201ec23345ad86fe012477384df09ba07a428e855587ee44fc036446186fe01249788555051211842ef8ee68aab16b41bf87d706b608b48e1804903de078c2aa85df027d155602481270b6e096c39a805d0aaa137a2dbc263011616dc8d245ad86fe012409c85ad1dcd25b637e871c92b3029c0c18b66921b17a484c480d8abe2c5a3dfc86f106220bc39fc66719591a8e1c2838106f61a8c09b8a210d461b462b982150d4f1a3c5ad46a386f62b6c3f58b0b070a2ac4067838115fa2c5c3518b21100a2cd41eb863324911a8e58586938abe2b6c1908afd15622c2c5318a2b0d620764314905d0b9247545f9896917da1a04604889d13062cdc9bf8d17265d19e619983591e8203a4165806c89e31fa489c44ed99a6259c91644cf87ae0c34366844c89170f5c20d8cef0302276c76b8921113a0d0c75d8e2e87db111c19f922c863724840c041a79012329a0b5c6590cc62b8433f8ae282ab1bf476f40638f322d8495540458cf6007c031804502aa2ccc598879918e24d144f18b1d132a069c583831b0b921a943508aad1f0a05ac59586f30e962b0c18983ec86372c1c18d801f166619ec63889e7130e27944d489e3132a248476b9345163a20243cc8a8f14b6288c223832102d62cac379874b15861a943508f8505a20c4c1f68aad26f6314c64e83bf05664ddc2b4848b1a621afa245c5690d7e1f1c31d888887db177c024837f234a0a2425c82470e590c6e56b83fb02d62cac3a58ac304760dcc1ab87e105d1069e59893450ba21964404801f25a23dac5268d9f22ce063462841558d1e055402281a702d60afe60585c71689069e3a481a70cf636020d3c01f02d62cba046c01f011906960d381a506d50556022867b003e055459a8c7113c631f42b68749165a1bf415f4155808a17447b2404580c60554598868f003e2ccc3cc8b250cf631c44f0899917420a3419e89e51352278c3b786ed14b6288c22385f7163a2d040228b07005a295409686a50d421fc466c8f8512f20b448cb93d1277a2f0c57483291e120a4414a8f951f4e222c4868959061e1f1c2a8855309d901162b68b25003e2ccc3cc867b18e227844cc833d09c6202432c80450d421fc466c85d1172e478466a8f6b015e47420aad1650d1e2d040aa867b003e1d3c18d41558cb215b435287f1098a17448f08f9d19aa3dac25291fc80c719ec00f806307da122c5998b3124d2278c4f089e9121222743478ed7003e2ccc57c926b14b6288c2fb887f163a3e3c9238c7b26962c1c57483bf1ade2b5c72f83a319be0d141a18f0f014a05540fe8f9a89170fb403184bb0cf6007c3a48b2f24d2278c63e868f003e21fc6058f8f1ace2c121f6c06316810afe3fa85c51ee5018e031816b803e1bf4046c6a10fe21314940406382d60234347867b003e018c52a82bf164a4a949078b1920162c0a15fc7270e9e288c52d8b07166649ac57486ed0ede31c43cc8f0913c6278449089990eca0a4c14a8fa711f2095475a4063803e21fc40487270cf64a8c15f8833077e0fc40318b2506372ca458c8d831605018e52a874f0dda288c52d8b0716662be456b8c710642278c4f089e91ae600b476b8f95113a00440078062857f202400f8613132e016c16083bb0772407c8fc408d811a05ac00f8a4d057e1b4443f42bf8cb220249d9408d8d1e02340b5d1651661023600f887f102205aa00fc01f183e02320b2c23d0e3d023604681650112007c349880d0ae63b2c39f88b682cb19e400f886d011a02243498dad02d2122a046c165011a007c349880d1f0a0afc5368eca857f02340b28f85003e21b44328af916621dc433c814502ce1a8a0b2c01f0d2620340b282bf0636409445b431b82ca023400f8693101a15cc3f78ecb14da25b215fc165011a007c349880d057e15cc3f78ecb0f7e22da0b2c6790fde15cc00f886d099e0234349880d12ea05941f68af706361a9c4b689bf19fe4c1a0b2c6790fde15cc00f8693101a059418d896d0bae4c1a0b2c6790fde15cc00f886d102a1a4c40693a912da29b40de816525fa30c45e987950b8a1b5c6dd922509c61fd43b889bf1da647141eb933b09e125d633c87ef0ae6007c046869302d2059c4b6848b8982122a482c78112e9233e0ee8450899f023400f8693101a133c2b987ef1d9622dc53687bf92da1cfe5c6854323b62f4c31285db01390afe00f8693101a10ec0b3937d057e1f54328861e899f007c43284ce811b203400f8693011a1b6e76582f9116d1a9e3b8801f0d26203461f89991b264a6c6da45478fda1ec442b408d803e21b4432808d16622be43b88679028a151c351c90515d119e63f78573003e1a4c406861f0c2e1b5c2dc454799ce023600f886510da023426783ed0ee21d242b9801f0d26203467293cb0b8a051430b917489e3471c56444cf89760fb62b9801f0d262d6a1cfc6fd2295) (ReplayFast.packedGroup 6 0x19c16087891b4219e409a83bb12fa1fdc0b3856d08860e9c9e88cb482573a9c431887110de393c19983f1101620a47aa8a15025628b43368da10cd60af414d804b06ae0d746a38f210ff21fdc2c98f23074e022424792de825704ac10582bd1e423cfc0cd8f2506b21bfc3fb90610e393cfe79080ed00da27bc29192409d4f0fc440588331e7e3a9c00f8f558cb204da79fc3f1101620c4419852700ba0ccc00c8f2500da412c05890c49e4b019c0cd89ee9d4f0fc440588311066149c02e8333142a0b04516806d0256066c10589ee9c9f0ccc1f8880b06fa393c1ab8359011e038c06c897d057a01b475388310a4e20ca753c33307e20df41ac80d906ae393c04780e312fa082c15e880b10e2218c7538f23866605b417884431b453c860428083010200ea4bec33307e2202c4be4f0387763b961788e9984163a624bed0ef0269257e19983f110160dec879920506b20384074904b02da021c0df829f02691b6e2e984c51bea026e74e91a480bb0ccc1f8880b106220cc62887890322473411a928c80831a6436d4017880220c200ac76f1605004e009895f12f9004e00988390f71004e0098015002e38c404d804100ba1cea492c92513791cfe43288210e7e20c2718c03b1c613aee3fa89bd17ae37b25f9c6290abe2fca167c5df059d257e01d8f85002a005c009804100ba1d3c3a4895f01363a6e37e87ed0e7939b61908c9c8077177401d4e6790d61fea730c0c117953966280800a92eb106c19089749caf243461a4e418cc61672718c7491f0900ee00a80170026010401d91a509be1fac16a927a994b178c3318b4298f72c7c5178c7a94b3167c2918e368773175c26285ba87670ee43ee83b2890f1fc42628a751ee200742438a590e7a2d6c17b8ca49c4f21f46364e13961618f459a4deb9bd60ca45754e058fe216d40e289789c0302644bc81c5207d37f6066858a9be7441c2334dbd898a35ec65d853d250136b681e8e8a9b533df439e4d858fae1f4c1b98ef89b071f5c3ea80e91c81351e291835d239a16643384d3197d63b6c7cc47a789d21e9c3b1480390ea17bc401499f8ade12b42d0805b0e4523161b98fde8e1b29fc00f8a96856f30fc5f6855f08c6205c2c482b70306143c453889100b223144a7870d01a60d047fc899e8e1b001c053870c933f2fb47e4899f1109347640793949a2f17948044cff80ce19d2673c29307452e6e1e28b9a996f32dc4f64ce5996e3f3266bc70526ca4f4404290d099672f5c7e64b698ada2da2653caef15462c2c56f902115fd32062a68d7a98f72abc57d8b09166a2c540ec85c90cfe37047e64c5f87760ed40df8970987b41549419200986336f459a4bd388362bc25e1cafb0c662bba5cad2831d692df61e3881c835306a408d4b65907e278c4f38965130e16445778aff154607646594a919b5e461451a4a7da0a629f41db4a558aae1b72412c9ed0836466c4f1410d86420dac5b3841b16c902ce57e8adb1b862cd2057c5d30fd63ce4431886f100247c405780b2817324ec5eb893f1242334c7b38ef2816702cc25980b8820b0bc465440eb8f3205ac4f18921178502e679c8e7d145a20a472b40b38ba61fac5f391f11e7215ac05c8e7d0b3e44a44128019003602cc6a240b9a3e21fac2e98be71e72218c43788710ad6129425780b9176a322c260867b020a1abc22081c113d629548b78cd3273a03ac4f389e90182042c0868987113a1674697862705721b043a18b1893d7202c87389eb076d04162e9856b18c20412075d20d13d2227469782b9152248344f4889d13c63b5c6b782b91eaa48a205cc5d30fd62f9c8f880b91ed6196421381c51fcd02e607a91f10fd6174c5f38f3910de21c44318b95017219b471b90b91a8e03ac4058a559ade29543cc8b7d02d72d84900883e81d719b473040b9895e2e54252806d0172027407a886310de21c42e9856b0fd62da4075859d105a20945ac8a550f322f0c49089e302d649a205cc7eb0ad6006485c80b9104a35120b5cb6102d52f0e6b78ef2972b03d4431886f10e2174c2b587eb0cf607147f381070d5e1674045882d104a110c7008d6f14aa48345bec9e312423bca52acafd16422b6c57690551a6e320452a4b6795a237cc5794b658cfe2bc25acc3391bf92a56902806c820b3dac32c88091fe902be7188b971bea02bc0828f6b0d5e3a742a48279226d29b62f2880494ab2bf41e08ffb1e4246fc55849eb867627aa1a5c4b30bd213fc2d187df01821c8410d834a83ab18bc0ea4a4d9cce2c1a517c5fd162a2c7c3148b0894432b4c5878b190abe44924dbc69721fd26864058831105e0fcc512499f864a262637d892e92eb0f5c7924843a0ca039c4168cad095e168a3c6d2a5241d16de16284f68b674cdc8da45ad937e278442187f5166511860368c510f190a263f087e3092507ce06c81f2807b177c01e428199863a4a01fc37f00922d94144403d807a0dfc024813f059e03640f1803f08c20a042dd84bd24f5118601f803d21fd00fe0248e9d007d0a1e3a18b0e807f00f416781e300920dfc09f80d905024ae4024837f007a0b3c0f18281027e03642308287007d0a061168281002900fe024837f007a04fc06c80e7060600fc5dd936314e90a1e00e8575060640fc1439151239d1476293867088c30dfc07180ff83d23b9a01ec1030bbe)) (q (ReplayFast.packedGroup 6 0x3cb407e4c7398e62582349c693162d235e33d867f15e22a942e480cf206e2c4446b8cf30aba1caa46bc1d912d22fb446b898302361b1c0218c80a06f033c33f8af103b217245258a7f14261a14341879f17a60c847c983d507a640dc2c5896917da22744c1937f265d40de86a8c88888747c4580808f15fe19bc636886316162fbc577862708862a8c58081d90cfe283c53d8a471c0e154c2a8841b1f9a20944f480f9113a246c81b84508887023c57f8ce515dd06fe1dd83b5037e110a510caa914422bd282ace5d10614116121904520a710ec21c8012a08b090c93390ed207b1ab4009503787aa2f7a7afc32108362f5c5b189af107e357c37487950f3e091c7af8b1aa04f19fc6cd5025876e4aa40c8806c81bf037c0404d2187d63482661c72f19860ab27acc6f51eb138c621b84351c61115e22b9112a04315c42b780810fbe407e25990f4a02f06dc0cf5011894a135a805cb3116662be49198ae89ff71c1412e8e690e713fe638184c91feb478c34b8e05a07e38148f14ff18cca442a50ec0ed0b8a28748974c758e3e1c7411e84b500d928762b8856f010208d463340ed898a1fc452e8ff10fbe1f6c3f185750aee02047fa8235143a451c663871f071e12c463a91a926f203b27fac5c5098a3fc42bb857501021f7c3f88a750e7a096402546dd944a1b7441785210f1d31d61fd887318ea20c4886818b14493fc652e87f1098a17142df91e3038a1a3c7f8810694bb29748fa4da58efa18cc6d24ff18b8a13143f891e30b7e071400d80b7066e3fbc33d8fdf14ea1ba43ec804b1fea09cc7f84ff5803613143f885c523c616fc0e28fef14ea012c7ef87d90dd202dc19b867b204609e47f8d1370a92440400993bd05e60ef48cf8ff523121ccc7f88f989feb2c1c5998b131fe3157c7844fef8dfa3f7a7f4c2cb04813f7e04c897899c71f8c6714ef9902e2cd274ac67f16012d965948b190cfe2c3a218c7d706ad09be21883b483e710c40094083807a020a042c7e10e061c140f98c9a81070fec1b9808501060cdc64d835701ba0b2c11d806d21ee149c8438c75131a1f645b28e9508d20c4c1378ba78e722e9c3dc4e95837211147484b6588e211ac1378e950e71020e04283fb06e6020c7a48a3d18ea149c72e855481070214041910d07f60dcc63a87d90fba28f477c8b649f571fc446a4a4d8af615e404040858fe2208c43383fb01060dcc7d58a51010a1f8419b82831b764a040448099137102161fd837310462944414887310ce02140418c9b06ae1f940aa80c126b20b2c381904b2462485c8fd88d50cf63f7c4f1896518fa3fa458e8aad149a2c4c58385c9212d3fa63a78a410fe93f7e3c68c7123253eae1b987df0fc615dc77c8b6519352a5637e8ef885071f8419a833724a902163f48f9a81070dcc042878b0a4a146c2938a9505060fec04183569f3721c46154f998e9e2c3a141c0850f1614941414a9581c215c42d04083845a0204381856f1b91020604080828f170dcc74183f715290a0e6ed878a810b1f5c19b83350fc24edc3f18373094a376c141878f05960212141c7e30fc2146c6e440858f1e0c54141825b097e372439b82c50f72007c27c4083810a020c0094f8f8fae1f8c3f0801f10ce13e47218de89f0b2c1c3198b129efb1314904913486071c0494483029ee32cc41f78b32804333bc01093809ecb2c3c3a88aba973f21b45cf4f3f8d561ab4262919700250aee15d831695031f443ed8a809e4b178c5a148b58f2a22d2791caf70e9a2ada720c0e70bce3902790c55f1a913a9e0ce86749c9f1a645ad428b86f2012411d93c11e6a0a2c66387d7066e129c9db4da1806a00dc83e4d878cc620ca670c80b1342314433483f510650d4e72b84b3121a2efc76d84e10db213fc2d187df06a5301e2918c0692fb299c5358ce1151d19e68d188590a92216a2c9ca2d0b2643c2220c37717e90e9e292859a82570e9c298812b00323a9c4378679088214c433c8ea710de393c1f8833322e2012c095815d016231441ac90a30ff219c428f852309c1110619983f110160eec946806712f90e9e199812b0a620064753886f1c9e0fc440583a708824d6406e83bb251a25f603582c10ce2428a220c53102560064753886f06660fc440589ef00d6019c338850c874f0e9c09585770fd614c4753886310e221bc19983f11016361c2e980af0882429422183bb011602dc7f4467982563a9c19983f10ae203846c38359047a1fe4516859c8a6304ac7538863026e3d542988fef18c24ada1d3c12b00320ccc1f8880b136a02c493689ee8257393c19983f10256428c1d3867912fa0d645b2ce5d01d925f633c83a7011e04ac851833307e20dec4be8e5d246d25f68528e5d12f919e6753833307e22d941ac87f90cf12d9609590a30f120fc41999171074e023c3b68ea710c621c44378e4f101603049ac83bb05e2368c946828d081a1c0411a82110e42110c24a81c3175a257c92c8799107e4f644f0495f95562cbc5888b0516361e642e4862916c919e672783f1066645c4025812b21463a9c40583590b4a1fdc11a871b0e2e3c843f2848d09b90e9e09590a31d4e0fc41d38c510f0e03a433c85a50ff21c6c2d143a7874e04ac85185e90f1e393c292852125a2257c02584e0942b17a496843a78256428c753886310e20ccc1f8880b00d6) (ReplayFast.packedGroup 6 0x177487b84c1021a02bc8cc8215206e098c0408219010e0bbc8aa86af013a41da086c7eb05be02bc6228af3019a091c8f88c2715a20c84086844309aa218c59087991a49043656883210a12308c4fb40cd815e466410a87eb188a47c416f80cd184e04346b78af30a122b445808b0d1222157c7af822e821b0334075d199184e04346b780af042a1fac62291f105be08bc075879902d615744f1896511c61bcc82d4219a332309c08687eb188a47c416f80eb815e31b44318c3d045e08542ee8d6f0fd603ac6f780f513ce27a42de8987113a19ec8bc8bbd1442157c6e58af0821b47c405787eb188a466410a82df159a0c0c65340cd815e466410a87eb188a47c416f8443101604ac10c870109aa218c08680cd15de2c145668a0f14f6291c5518aff16160c8420d8fcd174a0a046b989e1077e0f4c1ea882504a6266441a80f921c646e2086c0af0fd60b7c22184d510c64664374812b042a31145798ad116022c34590810d0abe4182086c7eb05be2c846228af30e0219ec640907713c603d44908b66819b02bc10a812b10c6033427d829d15e22a9458b854b0cf641dc07a8269123a04322a5cb17154a17245788a4b142631c44f389e9130e2274970429d815e0854314905d053a2a8433f89fa819b2b3c31480cc89f725845eb8863025602bc10a84fb16222c5c5e98bb889f70a7433f8c7289ab202c872429d815e218c349422f98da218c6fc42198256202c0579199042a1fac62291f105be32dc0408f7b067208bc10c925d0aba1c8438f828d133a0a746368beb0bba1184258876d10560a14431871109f6134426a86730f32056c009854b0cf631c44f189e112ca26648d093b120b72aac5888b1b20b62b528d0d3b11609056e0ad8ecf076e070c2dd519b84b22eea822c80b10c641124dcd1330f7202244dc51998dfa131478a89b3206e452a65bc80b196d46165708adf153e41745645133a26649ca19bc3371b7636a2871c4e921c545ee3338a049d2b3a5457f4fff9576157c55c4a219546157c552426d987a288476a8ca70abe2c34578826d15c1329e5778b0115be0f046534ed5959e157c5664a2194423b545678ad1159245d433f8f089dab35bc7ff8af315de2bc476a905c9fff35bc8bd86ed11c626bc49f89111ffe14228bdcae315c219fc3769060817f02fc04051758dda2b4a5b2c43708d928865b28a21160545c6576832315b520364068b0a980f301c417514b8bba131439585491c09451e3f585dd18da131443e884d100216ec8808103070d423640787e710d64232894c85b086e004a812c52700b64092892c1ef0be21b9a6d4cda90e6d3ca620a8c1b1e523d5a88cc4b11959444e1bc92aca21f007c43f934a925b0eac496860ea21b1b049ed86be872b24a41ca510b87f621cc41b451d9066147441850558806415203ac38300e943fe3f3935c9f8f038c7e350f7813646942dc85bb01124222879c5dd1af61314771853d23490e7e264839ea1df12ac39150b791fa1f4c3eb816508c2100c85b47bf90de1efc34f90d388063142868c701047d432619a83370101431686484010806314486250c9900e219434f50c5944a20826a3cd471069430e00f88650ce11a7e41888330f12289206ec0dd010105963c481648d3b1a7434f50bf8bba3b8c26287af234917ce1be85f3215142e640389ba988b21c462250b786fa170218bc46b08e20bac18b469f8d3e004a496c90312590cee19d8080a1631c642d0509f803a0064996871e9a5340dc0aa4511907e14444f08633187e34a458750778fd6177481b85bc8933221c24c8b6aa0cb0ccc1dd4d278652349a830d36b13d940de2bb857501010d463ef8f3d06a23cb62ce85230b3d3ba63148b169bf337e40578b0a9bf315f446bcbeb0bba1a8a388c7f90d450a064378863160219fc58540cd8502235c3f5808f1476280c5378acf15a62b6c2af830315b2417c4ea89d913b625944c3889d237e31b454e886b0b922b2c2c58ee90e220764066867d0d021b1c9bf8bdf0ad20f64229430390c631b2140c8d708860a04405812b15b6218c8724281a3e2235c3f5808f17d60dec5678ad915b62a742af880f0b9217741818cb7050202042ba84bd189a1ab42dc42818abe43d411784950e3e16243b68280996f0cec6fc4303940628ec38486e90dfa0c0c6c98ad5014227544c881cf11c6140423b832b0015235e5f787eb011e32dc46b867f1cb3309c5674cb790722b2c09587fd86f621f43fe48d7984e1fac46b4443811e189c337812b17de31b443187eb08862b345688acf15962b6c33f88d7996e1c468df8d5b1539110e047866f18da218c5f7812b04ca110c46b8a4f161a2bcc590855f0e2247c45538e5913c627a476b8921113a0434190841b1cda38bc07b88e30056220c12386e917762c6a72cc8d7011e19bc5f78c6d10c62bcc640cb210836456441f4711a3e2110c04788d7161a157c3378c6d10c62c845f78af3142e293c3138aa7019e0c8441289ed1ebe03dc4f189e112c2244447189290b1e39b40ff860908ee1c4472c48d78886023c3378c6d10c62fbc095862723e21a4c46b8c8115e22a942e481d9196e1b02640c08f0c4e19bc0958bef18da110c8f888630d26235c2af8c7319e62a844fdc55f19e628cc4fd89ed064220944f189e11ae6238c49482050c12182c23f81ab0152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841c88a2314b62a3c56b83231d1a2cc48d78771079a27544eb89cf1ba6238c48a8bd7052a3e9c6da8c711bde14bc7f64e8d86461f644048b130abe238c78b89e30cf6327c6eb8af90bae2eb45d184609c9b0d84724c7d10fb235b6262873d0e6e091c3ca83291ad905660ac80be9c3f20e43e887db0fb217447b98b4119b237d404c928086c30d8457485d10fb61f647b98e1e8bf736d42fd881686c32ba44088b13101e2ccc4058b31160e3e146c9855f13aa273c4ca8bd718e237bc33d867f163a203c59987d10fb62d6c2eb8b2b0b721bcc25c89af06c2321a70fc80f10162cfc2628b310ee22ccc3cc881116261f443ed87d9250202645ad89fb163906a60d4858a85730ae45734e1b902a40c24acc02512b1346660a8d189c271d248674509a59e14223d3c6f30f4d18662ba8e8c82c7058c30c4dd18b924dda6ddd03723f915c62ba8ff882e315ac70f40ef8ade3f52070c56f01dd0206070808082bb0574040415982b202020b1c1630101035e06b808081b7036c04040d981b202020b4c169010102f605e808081df15c404040b181620202050c0a10101006e00d80ee81e3006c078416d803605b200cc01902e1369e00c816c820f00640834d8d957618cc55c4d7d8982177c2dd4d63819e3002695cb3526820ebc41f4b5f8c522d7a691d0211e4916de58b8b0b15fa18cc19085b69a2f3e042c74d1395764e9458843af875e2cd266ecac115ee31ac57347ff95e2157c57741a1959e2c5457881a10ffd335e58f8afb03b22aba65bc40f1875329e5848aff15be2a8c5778c3b160132065738b1115822aac57b8b1b061a3ca2639cabd0cfe2aea632d15716090bae23882eb08d531363a58aba988f384c5904c318c7a33ca269d0a909a6400a611c01f184625ae4b58f769847007c8c144f196363f4c555425d84ba13c219dc3390675300e2eb89b697ab171c6b44bc18f9a171c2c54bad80ce26ec62882390fb21c7a0cbc52708d611a40cb82c700d92e961fd808310612da640390870a4e20c2175c2eb220d285640380e7210e0dd487c90851459282607a907c93f718b481342618412098218dc31b1abd26e678684b310523c4c628496b9d6e21f23aec3d70642369a39dc0c50506040608091088d5331941a146a783020f5c74745b79b1a33ba2bdcc6d1976307443191468af31fa426288b5197514fe0e38e908a6302bc279451781ce41fa213c2c90a2e193c2f287eb0d1e47c45f384268a2f007c00682c909e7174c3f58f391002134e1c0887c831f0b242f4818e83eb1f8470d81f4880b2b2c20d8ada831f0b2419b87e9001a007c05d90a90ff60e040c787d910fa345c998864f25d10d5657e8adb18622d720c7c2c9031e15b48a5418f859242a41c0800d0fd21fec2b6801f06aa10140c78282880b130c39d827909be155c43e418f83ea1f640c7801286ab096c89b43378bda0e1485442c9a3e204da141d14b197504de5f781370af60854353800d003e389a0c7c6a50af6006c04493a0826f007c10a8137003a07d43f48dbb044a49844dc873c826f0854040825903ea2eea05bc5ef01750036006818e80c30cd419b400d816e0184329800d042a04dc0d3c04b21e5063e0308653016e003432e82150ae6043439584c50bba2f043508dd0826f1bf4761406180c202de00682150fd246fc00682150ae61cac6a7808c80c302dc6138809001a085403080b70af625ac0068d4f042902ee3f48be6816f31b443780610af6003410a87e9101204dc311861b017602dc3f2800d042a1a845f584c51a9e2eb42ee8279234904de0c7801f001a04dc030857b003608543f48809034e13dc2a0853f184202dc2e141a78a364f520c7c00d042a20246018871188e20cc0258a050a4235ea030c00d042a1fa40fa8061003e04dc0c78a091806397491a8e6a831f003410a81f500c21fa400f81371012063c0d38c51246a4f1441a871f0fca134c72441a7801a08540fa80610fd220240d3809922c1069e0068215031e069c02580691d12156c6bd41a7801a466410a418f80c220240d38e5d106a063c8c041f58e061c1404041a780c2003410a87e9003e04dc4049235034e02042bc8516834f01840068215003e04dc91a87e90e0a39aa030c01f001a08543f4806109e602043828809034e20d409b8c031c920a0c73541a7801a08543f4801f0a360186030908119ae16da030c5430f72018404393d10d5104860cc82c906aa1012006c00d142a069c3ae400d8bd22024006886f0cb246b4298856d0b363dac6cf816102ce3c740fa89fb16d2048466e8cb482433dac2988659101215b42cd8d9f1e3a04846b14b69901219642b6859b1b3e05a43f493b5094a2da2510cdf903ed27ee25a8c5121d1003600f8f55011e003441985ed21ce35f4695491d870a3b62388c3bb05e20a7a349c4d5145a1e2472645a78e962aca2bbc0130a97040c2dd44fb8d3222da245c32109150a7681b89b30b4e42a2140cafb22fe2aba138c74b157901f62bb85750fbe16bc356884d00f908667748b0a819b47c4066810d8aea007400d87eb0bba12f42dc85bf038a3132075c2011a25033606691990fd63114117883918da2fac13880eb087e0bd49a1880b06721c041088bd5037d03ae0668beb04e231b408682190e02084410980eb1a461c7a10cc0cd17d609e43f582df23e2) (q (ReplayFast.packedGroup 6 0x1edc32689b915d648ac5648ae50eba2a7c56e864108ae281c51f8ae307da27544ec89db1dae261c44e81f112360b5c6b78d9d08323af4113856920d6381a4dcc0af0eba19343db8457070e21ea3dbc45717c6115c3f487b710d21d74326804b098717a425984dd09c2130c4c748698bca30da3dbc45717c649123aec457066e2ad43268ac90c8235bc75b8add0f6e2bac3ae907924562b9406086a9100b086c5e547b788ae1edc79c85ed13711ede22b83372489193640285e50c9a0dec3db48058c9a3b6c36d84568c9b21ec22b46418c82201456f8627140e29cc51f864d10de21a443a8aeb15da2b746648ac912ea03048334cc988ae201456f86410bca02ec3dbcab506a634ba326c3930c832b8c6648aed1a621934320862b0f6d34c6321862f0f6f1edc5754cc995c6201456f801f15c218b46c58aea8c9b201456f864d15ba33248368aea99933324571880515be18b4570856d156a201456f862709fe34be3a88ae49993193456e880515be115c5f1c38110f5193641c8ae3100a2b7c22b87e9088e17a43fd887d0c9a2f8c2988ab497c7115c1328b8d80961b6a326c457100a2b7c2238839066e257455a8ac91ade30f41868b8d0c9a15443d08cc913ca26a43e387510eda3c34572464d88ae201456f8337156a0c3440a8a0714e628fc3268451089a1ad41e98b6b16aa092c6b9464d927e24ec4908bd71c5e3f34125864c971b111c22b8d11127e2484717877f1de520162be88050d6218a43db9220928f15cc141480588ae1fa457185ef100a2bac3198ae110bb13142b9868f23c5115e42e8adf042a2b8422b86330c522bac7448ae288af177442e8adf171a2a7c4a38ae30b9208545708d2f130a25948c28ae717c62b740ec845715da1f9c5f393689a5f217410a8ae117c6251c5718adf171a2a7c2e48add03b2115c57687e7140e28fc2ee86c10d8e1fec340886315d634bc4b48965113a27546ef846307b24e0a697c85d042a2b844a38ae317c62b745c68a9f03b22b7c2e486c70a9a157c8c28589092a34c222bc67f1b82115a4a3cd2f15ce17bc4a3874b26ae2ad24a3cbe30bde2e343f5894697c72b9c5f5838126d12e368f8904e928f2a7c5738ac90ff621bc434894724562baa4c7c4b326b6156c662872500d643424bdc5e506a52176573885d26d125ce5768a0714e628fc56e8c3d0635217642e837b159202bc5758381245634bc79c8d6f070a2a7c56e8ae7128e007c4348ae115c618b4354907912af086c730494795ba2bb461e8be290bb395c69748558ba639c2410c6ff01011ede0068ae0892f17b440044578cfe48320f0c865100e010440381e110ca1a7422b90fb116e02245c6853d10aa175c37285b9211216ea22bc80710ca115c573869d1c621edc42e44578d3a1fb465f8e3912ad07864b98ae912f6219440381e10cc63d3c4a341e190ca43ec40380410fde1a646f4898f153e25cc574897b1592175c00f8ae115be157c24b85cb019e35a4313882110661b8462881e108ad263e8d1843d07521eda24bc97315d225ec5648497137e007c5708adf0abe2b943768f0092f74314240497390ca0e4a326c8b312e6193247dc53505b222ca45cd0c906b9125e3fa8749092e2b9a243c5dd0fd62f9c0258c6d1af6131426e90f7090e1b4c2b5927e8f5308e451247699ce608d40704497982a125c5ad90db206e466c955468d8fbe3f7a24bcc15098a1fc456f85cb153e0ea47f784818e9e2b921d4c69b02060ee20c2cddf120a229c0c287a9107d0ade34280650d810ab65f682b705590d8619380c9068d0cc647d825485d31c0c382921683631f646b68b3303620ba41808f7d02590c063ed87d903650ba63ed87d9168206ce2e88f72836335b4599880716621dc400f8b1306c2288c52d8a8f160e3e142af881713ae273c48a8907036233ac0d98b2b0f2e4ec20d9cb070abe241c30484e909ce13ac3058151029e2a3c52d8a2319d6245459887710fb206cc4458f0710be0a8c1e783010f3a22e45d0821b1cc62c920d9ca8f14b6288c583855f0fb21bec7a68ef4836335b4599880716621dc400f8f85102e273c483892713ae24544ea896513b62c1c58983611446296c54781b105d206cc19786fb052a1d943b4879d0c0e0ea20d9c67b122a2ccc00f8b130abe201c59887711446296c5478331131e05440a6842105220a4c240867d036512063e887db05fe2d542e2888716d616e437c849709721202210c7670ed21e743cd8fea86632ccc4038b31003e2c4c5118a5b151e13ac27386070d1a0cc4194842107530ea41e790e307a24862346c60709d213ac148829316aa22b4871888712f60f44063868d055a1adc45842e9836235b4599801f16261a040d9ce4d163906c66b68b33100e2cc43b8801f1f0a205c4eb891513aa24844b28b0716260d841c88a2314b62a3c3ec8b2b16821e5c3a1874b0f4e36d49d88ac30c0e0a4414a82931c9206cc0d890bd05d234fc57c4e4989ce13ac2af8b5521c6252c44380c70942163a70fc6fb0ec9339e194888b110e217c7a88ce69adb0d846b68e49168135b61b087d10fb2387c561874b1ada2caa726c7db0fb213142eb8ff49c3f387c5838e4d1d190ba61b982e89d1b2cac3cf83610fb21bcc74682e920920dcc3b68af916c236fc19489e31662238c404855f16253a3659586f30f3e) (ReplayFast.packedGroup 6 0x2b9c1df840d0bba43dc4078b810666368c25e84c10fca4f0c05e448f8f2e123a1a8c79706a2123e61391f1155639cc3cc8e63003e2c4460f8b931cd601d491c8c3a86a31f7c3ec8e730f2e295c5458a1f0f32398c00f8b110ee21e6c3ce8c1f172627bc3f58ac1061a0d4471a8b5107ae33bc3a884cf064236b44e789db27a610643548ae7120e22747bd86ff10be08741118453014239440eb8f1286a31e5c5608e730f32398c60f8b93003e27bc5558beb06a200845a843519ce61dc43cc8e63183e007c4f7835102be01d21a8c7991cc61e543ec8d9f170239cc3cb8aab061a1f7c3b88c1f1726007c3f587f910a221846f085bd081a123c0838e290e0e24f41a88c3f1271214673987991cc6307c5c981d90f2e295c50f879d003e27bc33d885113b2276c4c3889d1c0e114c68890471d5521463b887970f32398c60f801f13de30dc428881c93df2e4c31687971621214635587b70f2a203c6cf88510fc21f7c8468e7310c637ec5c0801f077e0f5c1db827527862d446d58ec713dd3c5e10d89b09cd718b43ca8e6b1e2e2d4456581d91e52225644a89829e531b042ee84c5197619ec3ef8de09e2f1fac407862d1b2627544ec89db12ca261c44e905d1e2e3ca45774e6b8b8a172479487951cd632ec26287df1a9e3cfc6f04f298212307c3ca8f2916a237d479f8b8c9e531fac61a87970212203c3ca8d9313b2276c4c3889d070e3c5c57b8f3f1be93c5e3ca83d703b2448c229840d0f82218433d86c286a30ccc40787e7186a174c2b58d4306a23b1a789c8ad21c6237c0a9860e9dd31bcc6a44ed98abe3b82763c5d30b5a167c38c835c9d7f307c85f4e919a9e32ea747d34718353a3608591229d0f1c0c38280809ce71e5c57b4e6b8f2e2c12731c797165d398640792709c93177499a4dfb8f2e2cb26f1cb2122b22d826c1c5c510b9095e04582572319351e3cc833c98af0fec175835694fb3c7453e4711901e1c422d8cacb06421c0437f87df0b36167c52480c1016216c439287e10fb21db402d852718a201b457d82c107762a422d8c7d318ae2be437f87010fbe167c06d80b10b36189c5248acb0fc21f6410d8801070e08e45168afb081616c4388807498af1bf44c7c74915ed208629c823d18ae167c1ac84ad219114e61ad882106bd137625985e909c2137429c898e98f7204404787e91f6d2e2e3cc816a933f32ec3ef873a92e70cec9f048218fc2267c864454f945a10042a745ad8e0220822a7c66d145a314411e854f06ba1f8486484ad0e45153e516823d0cda31442cc854e86cb202c349833306ca28b432c8829047a351c1ae854f8e464c7441043658666202c3498769214631443c3887f01d2360c8db90b106c908ae33e862b0a9e1afa109c4c51bc61bf43f8873d1b52091c10882131c4a16b45ad8df50b8603d404e8107038608ac00f89731716201c1408a2f1bf648b24b9c80f077908ae5bb822b18f639244b98e6b2679392640883bc8b5b389437e87f10e7a36a4109821119aa3b8c8a587950cf61edc04c8fef0eba14fc702869b038217142e88b7718f626fc2d687f524d531ee5f68c7b230a2b8a63dcc3f077a0ecc40583bf18f628bc40d4e258fe203142ef81031fde478a6f1c6fd0fe2367406285df098a3b8c08191e30a9244826e0c80f23bd367e3f788b710b210e43db4d9da3de2b5c6c6c755156535b617c83b88b4f169c56a4d638e9636343b886f30e963ffc9b94d419c4a494c20d936e93ff0c8420d89ff16b934c61d793ac9a5f26642ff8db485f30be48ec4cc98efa378a660c80f1a82215c21c869c98cb2cb461bc81518ca364a60ecaa5019e2bfa5b2c08f159a1cbc5674b4d9022367a156c6330559145e1bc851694db107c75f4a07897a40424dcd013103526262ea8ddc8b2b12f425285948f6f1aac81e47778c723b1a3aec6a50d42004a326c8df035d190606781a889db0cac4c444c38fe2122c2df41018fe2122c81f85b9020604047ef448b8fe21f7c5a6903688af1dec3bb928687db2d4c6b3434b93aa273c63e8bd70fea2104589867f163906f61a581bd1b4d0d2e91181bd02d9079e0f38b6480cb01940ef42d78642346a14ec3d708c504de4df8c3f20bd01d609b807508ae09b63f485dd18da131443a90f700960e0485441f197d643cc1c0804a826f01d432084570fd22b7409b8aeb04da2bb461e81f10dfa131477182830e7a1e5481b89f30eda427a0f8ca9f03e22b7c320829d08ad09b609b8aeb15ba01d454f81f115be190422b826d053b33046b18487159109b60f88adf003e2b842af8c1f026e2bac03a81f115be2a7c57185c915ba190422b87711322358c24a8ac91bb6069a09bc29d00ea2a7c0f884570fd20b7c2ee8c6d098a218c87b8aed1db6012c8cc813704d90a76743845680eb115c03a895d159101d622b87e9053a2bac03a829d15d60c840f884570fd217848f887fb10c62bb461e8d4f0af10a7616b8ae50ea22ad41c28457053a1cea16bc4571d6e1784320833f15ba115c37e87e9140e29cc51f90a7156a122c2bd8aec83e3115c0f8864d15921edc56e86410fd20b5c5718a6d15d633bc91589d51dae12cc1a5890f0cc90b5e3ae82d70096115c0f8864d0d62130a16bc45703e21bf42f490211ee507c63db8add0c9a2b2432089b915d607c42f28c1d15da13b47b38e2083e3))) (q (q (ReplayFast.packedGroup 6 0x80c8dd82030e864c0212ed0550a39080e0ac82dd02b2080c04788eb00e9080e06e825d0096080c06e93af01ba05646368875145e02cc3cc889f107a31cc0d3867f05f71d2c58842a19ac62c42122c9670e5d056605980dd02b2012c1018261048a16da130cab90e962c12122d3af0c663502101c7eb048907962ac84b109c1056612e80dd816603740068e89040e47bc1aa85a702b22b046398fff271905661018aef159a106c190874b03ca2c1206ec00d025642dc06e86e90fa61f6437e8f9b0f7e02cc03a8c810e9631cc7ff8f0881bb037438f815902ca118420180dd02561c8425390c906ae0ddc61e835d0182473424a80b30f3201d485b804b0f7e20cc3fb87e50aba43cc4af935502d5037606e84a70e3a05643df90b700961fac2ee84bd21ed05663e88823185103760958165046a0a842308403216e432406e91e7063a20643ed87d105be10fc02585dd21ee43cc26082610ce60bec0098e1102b1206611a87eb206e1f92141c56b05051ce692190c889a7039c410439380ea0f349c8434f90ea2dda17ac73d042236a2138c3b518be06fc17a873884bb09742be84d3069e3cac059825d0afa134c01085f5072609c42dbc215092f31345884393a37e1fa49a98215159e2434578434f8bea2c5410a808f0fd2257485381a284bb02cc01085f5072616dc78f825d15f60ebc58483531cae12cc41f8ad9070a27a45628d31113a3c348978497198e0d3c631885084bb0e4c2db8f1f0166206472b83850bea3c7c3b884b306a602cc01088d70f6a01d448685b11ee633147a187210fb61f8c9c9820b26de06fc62f825d15ed243620d8c0f249d235e25983530166008456585a71b7e3c348978497198e0d3c428c07527261f6c3f193bd179120660108aef0ee2106c6df883f00ea278461f8b5d1c6a2d922dbc36316010e4e05980210d620d8c1c98b090b062bfa269c0b30abe16dc358867f0c52134c4b58d95271a2cb22dbc0b30b6e18cc1aa87eb0bea429c45e8d408b6f38d4059857d0abe00842fb8b1f15b23c7c19083af107e278c4f088e3187e3b84374857918c9134e010867f09a62b642c1c77113f5134e35888fd12ba4d4c63889e1187e42bc9c78a44872717d43f98215011e25742698c228407099400680b31eee21c41018bd30642079468942039eee21c410180b300420d54314867f0abe49a44f189e113d23b5c494889d0c121d2c50f8a8b14ae494c57b832119120c341258d1100562cdc87143558bea09c637e90a90fd213146de9281025202646be420384ca02cc579827116360c8420d81e58dfa15e20d3c271163502ce0598e89034d02ce101835503ca275476b839318722b6c59a87eb15fa0f5c5df80b31b12030410d8e3717961b2c5948df522d90e4e10185d90fd62cd41aa8adb03ca276c44e8b0b0da22c5c40686330726160c59490a7117a2b1c53085b715fa084c73a86fd1c9a32ec26283a9043640dc03a89710e7a206474b4583966a1dc4376937287270e4c9b888d710ea0e1a101c203158e14c410188d7158d080e1aa8adb03ca27544b2875116521fac1b18b0b16422cd42c18afd10fa080c4998ab08b0722f43a581f1165d0d8e4868f3906a222f443e4355984e2b1c2c18c27158e267c61387eb11fa012c122c6fd1b7907de37e894683cb1fac0f28363161632340fb824483cb214459a835503c9214674481e483ef0d8c58581e503ee21bc79c41f783ca2cd40fb835595b6493c61c8afc83ef0d8c585897b03cb0d8c585885103ca07dc1a8cf391cae21f41bb8381009613720fbc36310a22cd45908b2920be2c5c21381f683cb0d8c4288b0b03ca3ce4486835110f907961b18b0b10a22cd45908b2920be33c458b86270ada3ea41aa8eb722dd04ce259885502660792428c94b10a1267e3a58b2e92972c2c8368df90fd230d44a58edb0db5252e2b587e9186a1f9e39d838686c70d8c3f381a7834e21466fc8a60834f288459486fd0fd237e40d385f51b8a3b8c87984c502524a042a485ba8fcf2c848578b3486c70d8c7448b3486c71dc440a857d102e18cc58b808f18720d8a351c94b0941125e3f491390bd244bc25980e10412331a1a8c383092d0086010835104db2fac1c1826c86a300843f48be900421e541a887df19750d4635180210f2a0d44395cf3f0e550d461a886a3183e008402584c50bba026c395415f8ee2057a351c7e700421e5471386a31e7232ec5cb8df505d21b2c83346a38f3200843f38e270bb21e543518e908fcf0d4401087990f2a1fa416f822f19762e346a7435180421e544cf40bd90c61fea010c7991cc600843f38dfb10c630a2010c7991cc6307c00f8795102a27bc3cb8021211a21ac724807516a24ee460989d51dae02f4555937b1e722c1205ec7970f32398c81a802180421e6473187e706a246fc05e448f9dfa4dca1a8c7991cc61f9c47e8b50817b2b043cd879d14ae2a2c73987991cc6307c5c9801f13de1f9c3ca83d719de133c4ea89cf13b6103476b8907113a41a40eb81d110be2b0452b8a8b143e007c5888cdd064236244078125043a21848718e510cf61822010c3511ce61e64731801f0f2e1dc460f8b9313de1fac555848f1582012c0108b51017a30dc5be856b1cc22b9a05ec7991cc6307c5c9801f13de2aac0108b51061a07643f5879513b6227473a845308a2) (ReplayFast.packedGroup 6 0x2a0c33f8cb8805f237c53b894114de1dc4017495f90c6301a45dc755151e237c53b894114de115c3ee87e30fc209943a8895f150e26b444e8fdb078229cc9da88bb0675237e46f8eb70ea22a1c61c81f0929712b41a0494188ae099439c4457809e0144037807100e6013422b8751250d115e22b84c50dfa09943aa8a8f0fd23c5439e82f71ef1115e22b88df8eaa2a3a22bc45715261d445438cc704ca12cc63688630405115e46f8a6f08ae25045418095012e00843e389a5187e184c3a88ead14e62a1c53f86fd18f5250622b802f187229da017c3d7005e3f6a22bc07300e201bc028804d0eda3ee422b48df8eaa2a3c46f835b06ba0ddc1df8a771fb625044d4895e91bf1d5454787e904ca252c02589670b8a237c1bb880091bf257c4d6889d14ee4b0c20d8a97183e237a4b3c755151e259c4afc02112bd259e4a58a670182024404989a711a6046a4afc095012e1f1c3b6876f1f722a1a4a5c75512ba2a3a499c0e302ca1182487cdf5172e23ae34d8fe691bf1d448798a8691af1fa461548bba7323ec2187ceeb061d223659085c71615215e1b98be090a301b43328c828ffb1fa43fe479194b6288c5ab470f90b2215c21a869c8a7f15747ee447b856a446c23d4099813214fa345d36714c9184e61f868a88f71c3c785447988f211ea1a8c4a520e2167a056c2391fc5018600f8061015a003c00f8061015a2ccc57e86530c9e0d4459a8b0b15b60c844c58ab10be22172056c01f0165018637e801f00c202b40598612815b02b498d4613803e0d443264393898a36a21a8c6fd0c4e007c8e98653047a2cd438f876d01662ccc40b89d518fa360c3fa4061803e184c558879100c219641a8864c80c3007c56d83210c262ac43c88b210c4e2c2c06785c9072600340304393803e2cd4326808f07251e46313801f0ca6193c59a8791104702cc5994791803e2c2c5a98d6a8c27007c30980b31f95184e00f8eb70dfa3b0c99b91d30c9902b629184950c4e007c329865916422c2c3c887e10dfa1c640568b330b8e208c3098ada904732b41ae80c11045184e329801f0cb21e4437e80ad16662c8458585c7092a189c309882397fe1642309c791132e1e24119801f0cb22c2c06080cf0c262ac23c8c997003e19645858653164205940598adb1666171c3fa89bf17da0cfc00f8b211666196458585c7132e1e241198627092a164406080cf1562184c761879123ad184e52687d30fc21bfc97785df017e184c2de4791803e19645858627092a2c8459985c70b22033c55880c1132e1e241198a4d10461f8437f87909047265c1f9801f16661e24404871f1d860af4563882307760cec3a684831f622cba411c9970f1208cc25381689043340c94848198aa219f435f46178fc60b8c81b4061801e185c0608b0b019e2b6c32683fb1e922ccc3fa89bf17da1bf440a8809008a01842c48495263620643f182e314992066084861f013a3eaa030c6fd0aba1fc403081548c2f2ccc3fa89bd16c626fc5f681090dfa1934585881516422f042c5855d101a1fc440480450fca3eac07a809d17520db430b8089010e091c4fe47f781ea3eaa3dfcdf5172e0714083464da3262cd43b8864c8f2305a497780be8c9b2c843df864d16162cd46ff8b328c9b2ca43268791104217142b58f9d149219d440c87f690432c845998b350f222c5c67b8e929033149c7ce479196521efc3268b3516662c842b687f70f22195c40b859b13aa17ac63e8fd315611fde5998f0d087d1e463268b330f22243c21f47bf988e2ca47df864d8c9a12cc623464d966a2ccc67e84b318fa2c846b38b0a801f2ccc007864d0f7e464c59487f70966311c67b8ef88fef2cd459987f5137e30fc40b86271f3a311a3dfcb33164217142e38b0b231215ac897843e8c9b003c3b88b3486831da42a7909c843320dc72380e918a1003e007833f10fe2ccc590834123262ca42db8b0b043220342e3864d195a1efc338819b0e922cbc37e88190fee412480248198eaa3aba3fbc71b094e385a3dfccad165216dc585833f258a1f7441b87490eaa3abc38d8fbd06b919365948787096225b421f45b78ed212cc2a785a10b5a03a46288c5b106d14063408b5e8683003c599910f2311003e1a08aed15fa2ccc5908adb23ae45c40078b0b0b6e26fc6508d07043614022dbc7490fea1d3c59785c5165215ac897450186822c8456d91d7166645c40078b0b2312319c21f400f95da2bf45998d67137e3284683800f087f1d24597400f95da2bf41e089bf19420d1406489bd16c6003c21f81fb172910fe5b18a2b14c6140421f400f9392227463e8307001e10443ce8293117514064438fa71f5910fe393826511f209545ca4341964221fc21f880b07222bf45998a971456298c3a78b29248e1a4c02e8b171616203456d85c71ace3ebc6b489bf137a03445f689290b1216dc1a083d31eb626bc37d8355111a140432645b790161a4c5858b210b8e491c4068afd00ba359c4df8bed0b1212544e4889d1332328456d8d6901a23ebc58b84d5152e28ac5318749165e1bf4663890f12da118410d876d00b606441a1831f0b6d19ce3f0831f170516de1db82f10776103414f828d089a113c0fc8307061607448718420887f2ccc31384d523110d5644888ab11be222c23b81ae863b036c2cf42dd84060b744ae848685bb)) (q (ReplayFast.packedGroup 6 0x38c1658c51229e1fa482185250a420b4c86c84c50e1a272a042c03d20c61b941fd8375106a0e2464d835701c619c4035851f0a460b4c042872b0fd3083c06c86ff04811cae3f98050810b0fec2ef803d06ea021403984c50fe2410c3a0870da1364ef423342d38bbe130426b401787f6315c18b82d30fba005a372c3fb06ea201c433851d106207a416946e38496094c56042e781b20d6215dc2e7057519063f9812c86930e8c1d58179069116ae2178f6f05ce119a2a3c55f0c522f52238c23101b1115e4048c51256910262f881ef06ea0d5c1ac823d046a03648a790370dfe128c25e85590926146436f41f7a1921f8c2f581f6871343243f087391b8e4362169c471058e0c5a0fbc0e71ba904de34b869b0025046638287f1098a306439e4097807a0dd479a8749148a2b0204ac2e913bd00de7f38ba906b900ce01b80330ad6025c52b86fd036500de09b8a52806b19ec0dc40338232296c0198a63012a290c52381f71466172c3fa89bd16c600dc01a8d5c812b04dc04a8a52826f04643a78a5a812b04dc4de8b63012904de523811914b607dc6b58a32812b00d40198a63006e37dc51f8137146e32f404a41f7812e295c09b8383146d07c684f873c806700cc51b813782321d5452d4033948e046452d809714ae00dc0198035026e28ec0f88a4f0b8e0e0c1698a3283e3025c52b8699037313142458b5a826f025c52b84c5091604dc7278a4e826f025c52b81b9092a376c529811914b60e0c519801f1496291c1c48a4303e2297c09b8d6683e3219c4038ba48373025c52b84c503ee291c0dc801f1496157c0f88588870713142ef810083ef046404b8a570b8a040407641f1812e295c262848b0232296c4b08b6303e21d3c52941f1812e295c3f68037006a1bf473085ab147d06e600f8a4b012e295c31386290c66293c52f869910ca43ec403882f0a8e090c96280130a4206e4371411998da0e0c08c800d149504661c188711486218c53181f7149e046404b8a57006a19fc204848703e110261c1886314c607dc527867f10e2290c04b8a57006a25740f843838bba07dc04b8a57070628dc2628beb0202122c26189b3021a0e04708887d22021caa1c1c1190ea2294a0fbc11914a6307c43788750bb2298c52f8a430efa07dc3a88a3683ef025c52b80350176387451d411998da046452f8e89149e07dc525803510c621c45318a43081219fc0f8c825147504660fb8a4b17d6025c52b87e908ae28ec1908da1123e248c61f8ca1192204643fd8641148621d41c181f08c8333bc14e8dc30c4e3f94523445797d6025c52b8edb08123afc531440997d6025c52b8377148600dc01a841b06de24844f18a61107d07de04b81f714ad04665f5809714ae00dc01980350b8a17642e985e10ff2293c5238a330812046406781d91476235c52142d3864242b204bc2d3012e31b21c4c033006a17340ec8c930fe90e163f7880f07ca0ccc68e926f0f6d0c762e88fe0812f025c169c74914b509664df8c3f1d59025e04b874314a5025e04b874b146d025e04b8c271475025e0668a5f012e298c3938259148e0854525863305a62fbc52142d3819a297c01a8e2084b3033452f87eb006a174c2b58c971b42290c1908e21123e0f5c3138ca105a5025e8f88a33019a297c0198035003e307c4358a4b149e290c31681d9184e28ec67789d512ca234c82e81130232291c0608fd6812b368451d40939fc608e451640918e021bfc18e40738dfa1fc42628cbb0e7a135c66382090a7a40dc702407186564e2a037c5db0dc9014638e8b40809f021c0df404d991a456a011c02f004600cc5b6402f809e0134547802f14d601441bd838514de299c0378a93015e085453f86411d122a0a037c02f14d60134547805106f629bc190838514ce01bc53b83d708ae24fc49e8ed7187e0d1467680c114f636c471b406f805e29ac0268bef151d013e028804f005e29ac0268a8f012a024c1bd838114de29dc20d832108a224fc4908f8b1abd013e0178a6b009a2a3c3f48a970e1a307c541804f1526218c48e8d5114ce29bc79c8640809f013c53b8a97009a2a3c60f8a830e1a18b4028804d151e00bc535837b14de1b3422b4051809a2fac547404f952e0134547886b009a2a3c3f4802f14d635445378a97183e2a0c3868bbf0c8225f2026c04f00a201bc0388073009a267c0378071009e01cc0268051071200bc53586fd012e4124537809101263c3453d825914ce172c3fa80cf192909660178a6b134e09645224097812a025c3b68749151628843fa89c513521f1c530c7951dc528864d3802f14d61d2454582591442299c522d037145713147124a218b8a01cc038806f00a2013402785cb14f615ac897838893fb17442599021149127be3ef909f206d22e62a785a1096a12b465688b8935b201c4328c0712d9269e3a48a8b0e9e2a1c4d0c6fd1775267e3a79286931740845a1497b8b5a16824b5c23b06ae1f8463f90c892cf0fac3e887d7131a257e812883087131d241c4494190ca268246fd10501ca3fc245dd0c7045a0382320c091012629ec2af86290b921902017c06f00e2013c039804d00a200bc3a5838888af0f5c7ed402f8eaa2a3c4a084570fba1f841328093012e00843a888bb150e08347a1823f0e3601ac033802f1526003460393c512be29fc4378627152e) (ReplayFast.packedGroup 6 0x224a161c033005e22b203cc033005e01e215ec02f11210aa601788ae80b300bc02c425d805e22aa105c02f16d5078e01788a6839300cc441419f805e00cc3d5413d806600bc675412f805e2e12091c21b068d047e33d8d96823b0ca457440c5803e0fec403886704b9026e38187051c21025e3fa89bd17ae1d3c3c640959e8a485a03ec37312d501162ef804500fa0ea426280850d3221b48f183b922023e8a042c0450bbe01f426283a906ea00f404283f70ab20254232852309ad02563f884c50d2e3fbc04d903f1c0a1f8404a4085808a01f426283a9007a021404d873900fa177c262903f06ea01143f88e4d012d026e3f8868c812f0d6417487e4810b13141d485df10ba0dd40f7803d1cde478c86d809b0fb640dc1ab83f90462369c85290430776272c395870c80fb0114042809700f9026e2ef8e6f0811025e1fb81ef0bbe00f41ba90d91e6a188425386ff272e0c5c2e086d31cdd01f602281ef0bbe00f41ba90d90a6a01f2042c04503de00f41ba855921b212c403ec5df21b23cd426b84bd0c410116022803d20c6021403e809b0eaa025a04dc3bf1f0e3e6439990d7108e2f4203ec375018a01f425e812280fb0dd4062843106be01f404d85df0b7e047c08e8123a1920d5a08ec4a309b214541448356818b01f404d806b007a0dd43f980c5048229142588119097a1bfc249851b00a1046686482e6818b01f4042803d066a08d4104820f018a43642ef84c50fe240fc2a289cb0fca040c42986ae818b08d403e85df007a03143e881190b71031603e803d06ea29443f890d880fb026c042804520c600f41ba87df0fb61f8c81b835706b208d403e811d0232031208ec209041601a408e8123086e040c13780190391048e2ef90d9098a272c88085ba823b1fcc43b82ea8233131486c407da06e08243ea87df0fe6048c03e8119023901f63ea86ab05d601f486c41238b5e15d42ef812f14e90476357854521b1026e1ba809b0fc640dc1ab8231229d026e04285df06ea026c08e82a9027a078c3578e9d024604bc97885be827b0aa408e80850136177c1ba819f027a16fc07187d70fa210c403682c3057a08c42338621038e05b418886ae833f0aa408e808501360114831866f0bbe00f41ba81030d5e3a7429d811f09ae0d7c1c4806d08ae067c79a84a724450e261ba8a3d06be021401e80670586421415e81bd08ce0e24188c3bb08890aa608e85df007a0dd473791e306ae453c11e90d8823b021404d80450bbe00f41ba87f3098a12f426082a9062207a4036811d0b7a4bc42388430823b0474977823106bd0c461ba86e485530dd435781e30233071c154409b8bbe418c1ba87ef02321aac3db86ad086a16ac0f4806d062211a4424855b013612f42da90c904ea05bc3af812f01b2138479a84b68ebf43241af8231017d026e2ef85bf0246026a2d5c7b7086a1aac2ef9063007a0dd423383110ab601b4071813d06be16d426b84570a6b3cd4253862088af420c12041198fde177c831803d06ea378424886190b7a130497780131e6a10d425b855b09c2048c08f8467147a0c4484d8860810b177c04284571cdd02161ba80850a6a0fdc2ef80450ebe1fa408c86210ff2004c2d5906308ae1fea2e0c5c100d91fee3f483f70ae60dd42dc8359229e1f448be93088ff315cc2ef90630d4239bc2dc914f0fa2208208cc53507ee00f41ba83351e6a046486c47e982061a942dd475f8bbe00f41ba875e8a6b021402287f3003e177c01e837500d621dc22b831707ca14d43afc4c5097a1b9686c8f350c430364977813c8a6b01a42b985bb0b72470465187d126150d6e017803312120ca45b08a65084a3c6468d85350ebe3bc2062c5df1cde16ec08e8358810b078c2b9801f008a177c83183750fe621dc04284571cde0d6c54686e50982188406280128dcb177c2dd812309bd18861ba804503c6021422b835b0bbe39bc0f48573007a131425e90d922060d6497783f70b7a12c43e9939f0c421c721adc5df1cde15cc3e88e7f06b616e430c92ef046a2cea22bc0450fe6007c32690630cf61b944088457098a1fa2372c75d0cf6007c02287f310ee418c1ba86e50fd20f94199926e8fd31fcc00f864d0ae6177c22b8e25207e346407a868a8dcb01143f988770c9a418c1ba84c5097a43240628457a43a278c63e82d3857e1fd2062c3e524dd02162b990630bbe00f41ba812f023a0314042809b097a036479a90d8810b15cc2ef8e7f0b762a3425e840701b23cd45424045810a20542ef83750fe60b4c64d80451cdd0b4e404857307f6177c1ba87f301c60b4c737835708ae1b9441a861b059648c2372c3fb06ea177c7378357007a038c22b8573132e08c406c84bd23c64362169c8150089021601e83fb0bbe0dd404281e905a61f8c3eb833521920e2425e8c510b7e3fa408e835e85a702142ef8375193604bc08e82d31d3a35f2169c08506ea326c08e83fb06ae078c01e90630dca177c35785bb098a12f43f480d8810b00f483186e507f6177c1ba82d3010a1f6c3ee87d1101628f41ab872b0ff2021c5409107038e119a3fcc5df0d5e18642dc80d9098a1fa611a90d88e57022c2228df285a70dd401e90630dca0fec2ef82d30fc21f8c3eb8333219239bc25e85bf02061abc72184450a4a129c23382c70f1d0b4e01e837520c61b941fd8c9b06ae)))) (q (q (ReplayFast.packedGroup 6 0x14463358a2d0cb2202c87390dd16b1125e3ef8090870b1f7c2ce43078aba3c0207fc37f01fd0b7e07a9264854301241bc8fc70a2d0a1e4188e5d0a3909e61bb886b070900c63be830d006102de3d0831680f30a847b280790fd646fc05b83070bba2fac26284c3091643dc8f181c504f21abc2a4913680f30c0c03c40b79d1201e616f8079145e200c16f8079145e0a1c5888497016e2b3a24bcaf105be01e45178c1f01662c5457f82a107ae2f4c010851085bf1fac16f8c8d159d0b7e03c8627015e174c71b8b1501820b7c183c28716210b7e854838115e2370c76b89d5249d06863f5902e80f30b7c57f8079015e2c5203cc2a10b7e2b3c16f8aff161e1fac509877d050e2c4419b8aa5092e276c44e8079161a307c43480b315e22f4c3728e8d1c3901e616f8aff00f22bc41c086d880f30b7c57f85bf159e0a841438b11092e276c44e89d9130e275c48a89d51dae0cdc5528b0f0efa2054509844707ae076448d8453060e0c2c01081a10dda374c5ce832117f6106411082971d7a115c4808e070a5e01e2143c2a1050d1b663f587f31c5a2002353c56b0ba639f452486748b7f0b7c6478afe85bf0b7c8f88aa485bf39643f58a13019e16fc2e48b0d183e200c16f80b315e21b9458a45bf8fd61a9c58a8c4515e21a9c58a82a1161e09945098e89045e2c342df81d917a624fc4c289e30d8e383c41f46a7819e1a9c2c587cd17d60e049c883d715e11a9e4b289d5092f0a846788b0e85430a845788bef18da0a8457882fb10d6080a17dcc6d05422bc443a887110d60d8a150c45f0166307c3f582a1159e23f424b8abb009643cc17d44978fd60a846128ace8543117c0598c1f18da218c19f8497154a2c543f585e1214e17cc22386a70fbe15ec15046a788be02cc60f8c6d10c60cfc24b8aa5162a1fac2f090a70be61cec15045f38fd617848538132892f117c0598c1f161a31b44318b150642246457f83d7249e275476b8dc312ae362222fc021088e31b442c883910fa1a9c24b86d90d4e2aec42c8b15088e17cc5678bd308bd1b663538c6d088e20e4025880502b217a425984e10db239f2402c8591072111c71346a790b22c5422387eb142646fc6138acf17a60c8437286a70182201460e4859888e216441c8a3b819a05644c4c56b0a9e13fa42cc839088e10de0668a0d02b10a26144833a85db0ccc8504197900e219c0cb8e330fda090c860931f10b5065e4338807106620c400f8b2b032e10cc21a8ae9023a0bb458e84370fde430484a88591cba262428e48598f2e1bcc00f8b130c4e1db45118c5102e619b4583855f11c2238c48a896f1b6a4ec409e829305221a043ea443790ce201c4188833155a28ec0cb82ed086e10d400f87ef2182425442c4a3b832e0bb458e8433023a2cac379801f1626189c628866d03362c1c2af8df1200e3d2456b48599062397428e856b0b862ea4083932b1a890bb640389bb1681065e87d8867100e065c56b87ef10b2216c83d87b705da28620cbcb1d10ce065c00f8b130c4e2cf45928c510cda2c1c2af8b2b0de60c843a58df115860dfc55641d59fee310c0ea4a37940a45a2519c29305221f52510c5e90fb61f647b9495392a60c42269c059129d0df62f6837d09a5210e3f585e91aee07dc4214a0d815e3a2426e813300951aae7d0809393fa314404945938b2603820b8c6ab02e1277e12688d6936715ac7c649a780d633fa4cfc3350e0a1f924cbc379227d25f64558cac92eb02042ce44d381ce134c88180e0836715ac0d9496787f641d24acd1e525a9248e2d1859f145a4c7407041338266137209fc0e706f217ac0249141219a04fa48ec7031b9122ee3f188ba91f72c7433d867f193e3554589453981ce0de411d853891af3f346a68e2e916712cc293851f1c963f8a457c5ab075522b63ef8e5501c104860908722915719ac81448a7941a20c43358a0491274b3456d4891838a2ea2447c451055e0442445c6ff0e020362444c22d10ad221e2f585a28c5f1dec3bc81e28c23184430685150c5e0972442c2352071220e0eb81d11962078a437c8670866259a42fc363040521761ea911490a719ac5168a050f1220c2424cda51645211e1af81e28f230bac0f1407195821d0c55f4033806601c2017c02f0f2111ee017847a904300bc7764355806600bc1aa47fb806600bc96d42ad806600bc15647f9806600bc66647e9806600bc6734421805e00cc21047d5805e00cc87147ab805e00cc47d431b806600bc18d46a7805e00cc3534185806600bc0c2475f805e2e6a24cc02f00661262395c03322191c36019802f12b1126e019802f09351b96019802f12e91b26019802f1e091a360178d088c4300cc0178c5c801700cc00545c1805e22222dfc033005e31da2dac033005e2f7a282c02f006614122d7c02f00664afa2d5c033005e3c1a0c0c02f006606022b4c033005e3e222adc02f00661b220a3c02f0066051a2a2c02f21a9044601781108a6b00cc0178ef48a2b00cc72844d980663e9a26bc0331ed912de0178f7e894700cc0178d3a88e300bc0198fb288cb00cc0178fec871700cc1c542ff806600bc17f4457806615a2222c033005e3bc2218c033111d1026019888687f300bc0198f36871300cc445435f8066221218bc033005e2d52188c033005e217a175c02f006622ca173c033005e) (q (ReplayFast.packedGroup 6 0x227423b88fd009643dc25c8021039e2aac0ec9068839f1dc42af863d039e13ac3798d490e5a0cb40974477805200942c743cf88b617743f58be70af627e4126857b08b609e41e38075077e19ec2ee8e6f0fd63f3c1e78b2317ce4c021e7c5dd0fd62f9c47e8335009643dc2608013100a384483b428fa53e2aaa13cc575049a007c03c855f0c7a0f3c2e482791ab607644c289831b22259461f892907b60f64625858920be21d213cc5dd08b61fac5f3824d051e09e42bd82ee879f0f3c2bd845b1556309c94f428f8aea116c2bd824d00ea0a3c2e285c9266a38d42e287eb15562a845f383c71dfe2a6a1e7ce3508b50a3e03a8575049a007c03c855f0c7a225435f88190aa61c2c4ea89d7139e259448a890718961624304860b1fee05440a7828f0efa00842af863d139e241c305815113aa25942c48ff718960f3c24d86f10a690f3e2af863d139e241c4ea896518960f3c09e90e0851f11dc250800b1292253c17580590f3a0a3c3c18e1e8e1715d431e87c3102d17f654d8cb7156d116e2bd845b0fd617f42f090a70b4d17f62ba845b0af62b5450185fd0e12093400f80790abe18f454e85c91b261bcc0e78991139e26bc27384eb06560cb4005445b849a217c385824d003e01e42af85750c7a2fac3a3838704ca0c8422d89d519de3b2440b8a0b154237c45f9878108f5116e190824d003e01e42af845a8e8f1fac8df8321247a4dba385c5fd0af6093400f80790abe15d431e87eb143e1c2c1908af719de0f5c83c891913aa275c4ed86a901a22aac47189a9113a086c2f086e9214e2b0483484cf061a088c0e8841708ae1c7c01089128e17217c12645fd8aea093400f80790af621f4636886b0bfa18f41908747113e1c2c354489f849a007c03c855f0aea18f43be8d488bfb157c31e8b2314364a4c57a85fd20f224644ea89cf13b6032449088e3120e227437a86f708120e2446488dd113e182c45081a50832448a450c0fd1a6e0c1244fc8c90cfa1a0418b80fd205921f62bd915a90eb2414304847710d3134c250457b849a15ec426cc6d0bba13142458de1109a3cfa2bdc57b0beb012c3f585dd098a43da2bdc24d0afa25742fa9035070615ea424cff30b111d1e1eb939a8bfb3a4c40d877d23210fbe24a906e860b02940bb81528593236c18b424d8aea0b242fe824c856b13ac019424d816615f410a80790cfe18f43f9820305ba456c19082b5021201c442487430f3e09344ef8d9b14360fbc41e8c890f061e041ef89e7085610b4410845719090ad6190867f0abe18f49ce85c9019e33cc5e28bf319864e444b08bed056a0f7c5eb8983060917f61648575016615f46a78947197601e43ca8582859315d431e889f0aea02cc2be82c9011e37b403c42c98bfa15d405988150afa01d430989e10e8e19fc16480788e8f02cc0ca921c8bfb15f41648bef00f21fac8df8575016618f4613867f153a2b2c6728d5a87ef25ac6ed84b107ed0c16182872a8aeb15f43f58a1710d221d456885750166080c8df8b870dca1d1c579457590ea2b442be87eb003e17f42ba8c49237e2bcc5c390788aeb069c3b888690dfa21d42ba801f0afa17f443a8ad1170e217c6008af290eb21a43f588fd184e012c8798c27034d21a69af8b190afa21a42fe877d102a31b40ca886b17d62bcc3a88abd07060dec5c3916a90d3205400f81948ff310946298f750ff11d1e3a38b2110bf21ac63647478afa20e45f7820289e713ac2738291108d117e4b089111e610ebe744811e85df4dbc57b411f88be2c9c177811f20b206561368e26823f17743f5819517ce2b6440184f316120bbc36880790abe117c5938b35075e0c843a38b2d0af206e401086e9023d1d1e3758eef1a55065622f81948db71e8c1258c8889e71d1c177885f0ba61b6c2798f390ae21efc6fa8283172e485c36583848db7217c3a3804b05ab1fac36d8df505aa35ea42ac38110a9217e22f91868e8f1fac8df8ac508be2c9c2b587470e762cb222fc2ef18da1774297887d08be15ac2598f730b3e449c37f8701242e322a22fc2ef18da1774297887d15f62fac3848b35144e1fac584820304ca46fc1bd83af15b20c84368845f10d2157c31a863110be24ec488802b24f20974479822903f207fc81b8e0c90d32fac177820306f62b641908b3516121fac8df8aaf019e177429783af15f6117c2af885f12c224442c79279092a086c39086e90fbe383242fcb35075e2f5c4d78d2b107e1ba47a68b2c8b7f12cc0488f728a5f30e43f58c9710bd0bbe2df8c1f003e31b45f585dd10d60bbc2b584b31ee62d0c353859f012222cc2d6838685df31b44358afb0bba307c3f582ef214e309c5578cd70a5e2b62177cac505de3c9a402c333101e1fac38082352316495c43045bfa30e0bbe402895d0fd646fc2df819484bf0bbc12f4805983e201442cc48717d63b6c879480598da21ac60f8cd7155e2bec56c85dd100214bc2bdcd4f0af520062628c1f21fa44d436d884d232e012a36ccd0108d517ee2b5911f23bd16fe37e85758fd622f42fa857a8a5f099460f8b1f003e01e45178b090b92157c4b180cf20ba19f434081a912d2011c44e88a126fe0baa263c4c70fda451219ac6ff0aea1fbc73042e3866a0b8a28bc771133627542fd443181920344423433188620cc2046c08d1be9020e1fd80831069) (ReplayFast.packedGroup 6 0xcec1c684c91c49235648c8b11057620ec3f889470d5e132c7f7483b9c661eda15dc9191622290c58b89df01d601e46c08b1283f70aec23340eb92322c4433d8df512322c4433d8a43162e2bfc03c8b1312262b3c48c8b110cf6277c3fa89bd16c62f5c4df8ca117da251c58686830d0a284c190900d062e0c4446580eb0f921bec37c925b09461024064836105660d12075c94512262b3c1908aff133232844a38b0d0d061a1433d8a13005a24bc2ae856109b207ec08480fd06d641f441d80ea83f72bfc48c8b110fe2244c5678aa511aa39b407a81fb20f9291e1c18c1c8a5b26f45b189bf0642345449780f50a59290e40388671c661fb465f912893bf251c58680791626171c4ef495392a611f2429c80710ce214c51fc80710ce44b251ec61925dd09061f2833306ba0d641b982409453450c5524a27979e2d82503cae113ba3dea288c66d0a2127e60e680f9022923c6478822893bf37d457f486981c244ac43449b780f21fd458949a193321daa4c4c07916261d1489b8b1086370f5c18d83212361259e3b48ca4928f259c4a3813705ee25d603c8b130e923e644d08b1092d73934387496780f22c4c3aa8749157606e45884957864240323e8c74f0fa124ee03c893b1625251e03c8b130e922c4449dcee31f3107ce21781f28f231e043c84937961e1d14588492380f22c4c3a6875316221f4643a8b0e82bb05743e8491392322c4403c8b1312263e6248cc0790e922c4a387c7ed10da2e7c71c870f0f5e004a489c07916261d5455d83f786e60fda479c89f161d1e4e4398baf12ce0b2c3c948eb8eaa2aea45ecdf5172e23ac83345598ab24492254c0e1095221a2346cf7505d61a322e4c03d027f17ac150813e851708ec2e4828a9143106418b489f80f21d3c589480d87820c8c03c8b130e9e1d243aa8b0f16222aec43a8aff1fb20e0c552475d90ea2bfa22fc6f7071104e603c87551625035e597801f1621018656d80d700c20c8437e87f11dc613142b9873d048e0bdc3ae85c301ea02741b6861f1842247c72286131669035e56d887515622c5c4068875161602cc59985cb0642033c06b86fd0fe23b8c262873d048e0bdc1b680f51ae218a459091530771035e5b1845e81330dfc06b813880ff1bf43f680991dc601fc0e18895a3361a9e26290370b850a066538281039e29746b7922b0d4e28a43fa89bf187e184c2318ace90fb073c08f47d187660edc3e8827e90eb1bf40d9427f84fe0a7a435c701203d21a607089748d3b43b434e44dd902a0ebc4c484dc90970f0c22b86c6900b1fd45984341896a0d021fcc8e307f11d1e76c8b068e1708ec6288cad22250006003800110d114565d985148de3094c20b83688da3272444e89bd16c610640d2844e8d7334e412e46a7955a2ba45838b13126e2b5a2f9c4a721911726445914882fb0c844df8ca1068a272444e89bd16c600ac68a891b04ba028c0be45b1883615d463c89ec8aeb278c4f48c7d113a1fd435c844e88ef11dc1d744ff89fe2c140e78303165913fe57b85751556362c60f8b1b003e2c44596862d09fd15d660f837d0be513fe60f801f165a073c58285750b8a15ac73884ff09663f847b98a49134e19d438085ad24fa22cc2bdc23f1fc515d660f8b1b03b2073c58288950d821b1c33d854d0ba615ac6458a071fc23dcc38092168a6b0c84816451798a2039449144b9965a2c6c7688e92891f139c3188608856f271c4c389bd17ae0ada17dca7d0b3a167c291867503222dfa097d39b025e073c2f48aee825f04bc57e80ef05f6073c2598aee85f7073c577856b003e205419f859b0b621a9c293871c825f20540e78aef01de20e41b1939a81df11dc19082dd0bca307c05987eb27361dc409782fb201203bc0608a90825f3e9457b8a0b025e1dc46388bbd1b3634bc4f0412f8de619ec34486870a2e37744ca88e309721cb42b28567025d11de60f80b30f322432077c5e50fd6193c99888110ada2d340778f7b02d10b760e782dd1609116e20d831a85bb073c57782dd039e1d2c55c42dd983e02cc3cf81cf067e205420d883f23e22f92126c1cf242103c607892ee839f15f40e7824d0da201e2126c6331b261fac0e78c1f016620542be82dd0bde080c297824d0c6646fc22d855f13aa273c4b28ed708ee0c8420d89af15424c6437480cf1a2d11de4e78bd713aa3b5c420883f0cf61e7c0dc8af715560f5c9bd445b880a364c4e78bd7108220fc33d81b91f810b760e78c39039e307c16e8075016611dc3da82dd08ee073c2be86d100f2307c2f7824d2456118c4e78bd713aa3b5c22d8c1f016606e41c1867b26f6382a23bc1cf0afa1b4403c8c1f0bde093416e922b0166118c61f80750fd64d3c8ad8acb098a10546b7848b182d0f3e03a87b501650b7640a857d039e09e404780790c660b7440183cf22b64e6c67783d713aa3b5c22dd1f126f64e721e7c80304f217bc3f58c6d098a0e0c26181b90ae23934245809d0da61a5c34d833b0fca212c009900f04f60bc216ec57d039e09e404780790c66157c3b882dd091e456a16ec5ef183e1fac2628c391a9e2fac2b89281070e29d409489b684f317bc60f824d8fd62f9c16e41cf88b615ec12687eb0bba2f9c99a82ef08b609342ee933504f21fac5f38575003e01e4340867d0af6157c31e83cf103627544ed8965132a))) (q (q (ReplayFast.packedGroup 6 0x44458b89dd1a8507ee08880f9162a01e45898001159e227c5878b17128e2c340758af114262bfc51785c71ace26fc5f68c3f1bbe315440d881715c227741df83d9066607ec06082e306b20d7411d838f021204e42c4850f04ba230c0698335014107ee03c8b13128e2c342e38d6902731fbc6d9411181f22c5403c8b13113e2c3c0008acf128e2c340758af114261f643f086fd162204444df89bd17da30fc5b1813915fe28bc2e38ddf18aa206c40b8ae1077e18bc0fd80c111164d645e08d691b46135c20692f683f701e45898acf06ba08ec3a68aba82731bf45888111139222744df8c3f0fc21f7c03c8947161a03ac57885ad02722a945fd8ae103f61684313881b077e373a0fdc5ad0e32492a09cc5eb1fc1044603c8b13128e2c340758d67136e2bfc2e285cd1f421d3455282a1157503e644f8b0f00022b3c03c8b13128e2c340758af11426044457080f9077e32b427e813903f61f7c2a784b512f504e60008acf113e2c3c0888ae101f232b43c384fd08060efc4a38b0d01d62bc4509813900f22c4c4a38b0d1ace31d457f41fb95fe359c09cc329081e26fc4de89c912122d8c44e8d3f07460e94227844d054a02a4441411b8fc243241a690ee81f3432c58b811b0fc21f8c3eb90c9027203ac5788947161a2a940ec8079162617342078a130fea26f44e389c916c6261c44e8d3f08a24dfc22780f501f20c2c1e284570d8a19ec1cc4139928e252c09c8abb0476444c628851d106a1c8c25590c2823701e45898947161a046c6b38aff0a9e3e8208dc9bd16c6432c08d8aa508462aec0758af1038e48bc58841c78dfa05544998616823701e45898947161a03ac57885cd03b204e455d823b06ba030420781c7137a271c4e48b631922227471f811b08a2091c02189b0838f01e45898947161a359c3558afe82230004567889f161e01e41f8833316260444552842311d5044603c8b13128e03ac44f8b0f00022b3c1f8836515fe2bc45868d6713922274199839121962054509810903b2071c08882af08a210346d193590b4a37341ac41c781d62bc44a38b0d03b2042403c8b1315fe359c4e4889d0666113c79d840d1576368c11d93288223071c31f863b0221071e6b389c9113a07649bf89c7130e32444df8bed0b8e1b1c2a885530222060c2c88bc113f211e4351831682c71d4c55d412581ce4672000c07916261d3c58b8919162202d458a80eb15e201e4589880d13ba2c3c37e82bb02c600048cd88ea80032c3c43a8b0f18a205cc0e389c7130e26f45b189c5135226fc65083210fda2bfc0fd8125000107ee03c8b1301d62bc44a38b0d0b8e154c31d86bf0d8e19ec0fd8d5f081a112c43087950f8d07ee123897480032bfc03c8b13161e071c4de8b63137e2fb437e8321067e251c5868a1303c60fcc239800106be13b42ae84c903f62aec74d9209048e3ac475041fb81d6099410940018b8e03242b180010b19058e03c8b1301d62bc448c8b11161e2c5c4a38b0d101a02d458a81c7137e328419089dd1426120c14f84fd091a2bfc26583d303f6058a265c1c7137e328437e8d8904361c7a246c06b145a038425a82df906a0efc5c4429f81d62bc403c8947101a2b840e3829f137e32848738831106a132c41a88311402064421c884f07760b7c19d4483962e03ac57880791626251c586880d13ba02d458a891916222c3c0e389bf19422fb419087ed142607e450388750aba2bfc49785c70df20494241863b0b1212544b6412581d62bc41e98125068a291c55d4483966e07ec42342bb81d62bc448c8b11161e2c5c40680b5162a071c4df8ca106421fb44ee8a1305761dd43b9816303f2281c2ae856b125e2bfc37c8b37108d058e0b18ee285bf1fb416f914487e703ac578880d15c20cec69442df8fda131c246848300264f84339843b077e28c489e416381d62bc40e389c7192226fc65083210fda251c586880d15c2284c3d787b1002610ec0b1847310ea2bfc59b825d071213b42ae84c90f6e170c07a810304d22a9214fc6fd05be0a7c035806707e620c441a84cb90ea430a16fc6cf24ea40dc26485a91b810aee587876d064203ac57880791626251c5868a130eea1dcc0e389bf19421d740fdc007000a171c59b8faf1aa618820e3c947161a01e45898d670eb906ee1938388816b02d403c8b13128e2c340dd8b11038e2c3c0fd89b71fa615ac2e285bf154907ee0758af1137e30fc67781bb1622071c31389bd0de62c3c05a80eb15e20f5c03c8b13064214fc4d741c780f21d1458941bb81d62bc41eb81ba816b205403c8b13128e2c340758af115fe28bc05a41bb80f22c4c4a38b0d0ee2227c7698b0f0b8e1d72075c947161a01e45898919162203ac58a81bb13be1fd44df8c3f0ee21f4449c41bb838e06ec58b41c79072071c0438919162249cc49d41c780f2251c0758b1512322c444898acf161a2c4c3f881bb0d5e132c2a481c7161e1d4c4c48abb048e1dc41c18f1b154a2bfc7e98bb505be26f20e3c94703761abc2a489191622022c3f891308377246458887b70f6224ea075c91916220aec41d8b1701d601e458988f311aa07140dd81fb1e22071c57041fb8b8a131426141c781121bf441d87f110160fac76793ab067506ee15d88f311aa06ec0e38919162220ec03c8913128e2ddc570880b07d628c476781fb0fc6) (ReplayFast.packedGroup 6 0x1aa40da81d90042276406589b91ba61dc44c38419082e0a9c30184571c0d061e5f5818f01be00541c3812b030d063e06f87eb0bc2429c00a80dd030f047c0e7826081bb43fc06e40df8fd6037c00e86ff095a061c1be902f1e85061e06f84ad0dfe15ac3f585d31492167c8388a2124e1037e2b587eb01be28847bd410d802a02cc2e9856b0fd604344ff812e821b4c9c4fd8ad081bf15ac06f92170639037e086833b0ba615ac64580bf0102037c79c8e57096628348938187003e0d8a0c3cb43134e19d445982130af504362b5810d01620c72086c1870ad61fac7bd8811037a369c0e08c8a801b00340ca40798e76200200ac18f002a01e408687df10f609b43f3418f85060052086c01512ba21d42434079802a2f8c00a833700f23ce410082830f7e37d45cb810d0fb21f8404d818f05d2488c0ce8ca91c6e0bc43658ea68403005479c8337100101e60578015802a073c08f9045002a073c08f880b075e023c100807910e20fac06e828680f3080400a81cf023e01e455b875101ba2bd203cc015039e047c10080b30256023c000855f07221fcc13586290cfe01e455981591f8509ae00a81cf023e0ebc10080dd138508060598015039e047c0668015039e047c95d812b075e023c000855f0fd608045658af302a62bd419091bf0dda37c45504201802a073c08f92bb004204ac1d7841b107e278c49080bb0e621dfc5b340bb811e073c08f812b0042106c41f89e7130e00042af83910fe618a433f8d5b00f247c454e4015811e0004507826d15de02ec08f83af02562c040108acd064209ac059841b1d2a3f3446b89e313c227a476b8999113a00ac42e82d9019a2c0c00a86ed1ec22e8483084e70402145412e42d9840649da135c0bb208a047a05dc0bb159a09ac55c826d15de1fcc010890d109a208a15dc80f00fe129c19d83b4817709ac55c881504da02ec2ec884d0ff909ae13687eb04ca09ac56687511606056447e8c1f10b109ae3a8826d15de0f5c1908815141e023c3f98b030dfa0aec4118c1f160228bc67786a913ae276c10d822304d626a444e871f1a22114c226876d03ae105c01084570f8d0aee20d8ec51bdd0abe5778acd26ea2174053891b01aa0a9646080fc8543069420c89b882a72bbc3148af280f30c844f6882520c235cc4f189e11136081476b89290c16182405481ab08fe0e2446e830500f2054a14fc5490a7a1b7a109c527074d07464fd935e807710ec21c803a836b41e4097419d81c2174c52c4193833a102a0c3c18d032238da0c2c1cf075e2c6c2af862912c62aac3f58b230ea246fc56041838646053c471932082c7074420f844e822301d457440f98b5a0012075c4eb09ce211a05ac329137e26f44e48f5b125e2d8c44e856706d234fc20488c911f2095403b8ea91eae03f2055c5950676036c977865b017e06d40c9407987aa0d12002c5a1117212d438d92c0800304445678001016a2c52000c0eb0002058c4de8bd7000a2f4c41f4005800200143d28b10800b00040758bd30002251c58680eb15e204445678163137a2f5c420867b18d2272444e8a6d16c626fc6508bed14260c844ab8d1500560c5c07a8005154a37d457f8fab096e15746794005800201e458980eb15e204445678163137a2d8c85a8247139222744df8ca1128e2c34190802b1a2a2f5c4ab87f1107e1e54634885d14da03e4570880b1426042422280050156128c4978aff0dd217542fd416380f22c4c4a38b0d1ace3f4c57f8aa512462aec1c186ab126d044603c8b13128e2c340888aa50b9a2f34075800117ae2f4c4a38b0d01d62bc40008a6d02222a9407c8841107e060c0b18b14830703ac5788947161a076403c8b130b9a000450987f51c460d2c4e389c907b2261c44e845105b216bc28592dc82c703ac5788947161a076403c8b130b9a0cfc40a87f5138e27244c3889d08a2113c3d582af12620f8c0c387c10d8d044607c8ae106660cfc00080791626251c075810917a6044440a83f103060d940928163161d060e03c8b1301d62bc407c8001128e2c345098aff0b8e359c4de89c917ae2d8c44e8a6d13da20fc634818501a635a431f86b50c76223c2d840d3842622fc05380d303064452053c0a71a79084e46382eb1f2e0b841b741858f9a06120fdc5c71ad22f040c2c5630889044603c8b1301d62bc40008bd3128e2c345098b1502222bfc51785c71ace0d2c15b89bd10362f5c1ec8c690309044607c8ae10666450c89d85231e7a049414f40f981f22c540758af100f22c4c4a38b0d101a2b3c08885c70b9a2bfc552856b0b92450455d854f1eb9044608880eb15e201e45898947161a00043fa89bf137a271c4e482b717ae2d8c4c3889d1bae0d6c0758af1082a251c5868a1303b239ec22886c707860f1416c84568223189c0758af100f22c4c4a38b0d101a2b3c0008415022221044f18c7d1ace1fd457f85cd145104460758af100f22c4c4a38b0d02220f0c3138415142619ec34286830d661ad43fa89bd13922f5c44e8dd708a20b6418b84b715fe3e8458787451ec5044620a857518f22dca07cc0eb15e2000420a80791626251c58683c71c4621042ba8d788003000456780f915c20ccc08840f983f603e458a889f161e000456780791626251c58680eb15e2084c5528539053f248c55d42138b9a268c5fd411183f6)) (q (ReplayFast.packedGroup 6 0x203c6cf436f8e0a466a112c7f104490d9639980ee86c71bf4824435b9816057a1a9cc1502210d3e8b2810c869b4b9406f434b9f0e057a19bca4101650c2e5a280ee86072d1c06f42fb8c3a0002170c62500010b7605c82d98e960612048c7f5181617142e685c7168a12cc5a180910c4e4b6216ad2ef16dd0ae63a284f0801b003448b42af801a2012150c00d0e8d0a1e00688fa832f00340cb4283801a484a007c00d001d0a06006864c823b003408e402f801a00ba028c00d00a109e6006900084db00341b241b1801a06c2135c00d1c250986006900a849b00347b840ed801a03b2117c00d143908660068a5c825b00340964215801a4c7a107c00d24d5081e00692848407003459f4201801a469a0e8c00d2329073e006919e837b00348c141b5801a459a0d0c00d22bd06760068c9e832b003466c418f801a0e3a0c3c00d10f106160068ac282bf003458e4159801a288a099c00d15f104be006887e825700341c6411f801a21da086c00d1661042e006888081df003458340df801a2b5a05ec00d155902e60068b2a8167003459240af801a2d0203ccad90c5a2b4203ac0cf0a8d01c60068a2315d205440a680ea809b00342b5859f06b20d74244820f046e4bbc1c7403b81ca314441a859901221c72018c54f0431008636c846e803f201c45340159076290a006c00d10be007c00a820317de003200ac01f001a09b42ee801500ea1fac018802108823a245bb4031849a047a00fc0310fd6003400f83771869007e00f803b0bd20134006852f22b602cc038800d002a0d3c03a4071801a00549b68074809b005403a8815015e0ebc5bb403b801a30e46368871032900c62f4800d0fd6399a00fc855001b02f479c804d01be003405e807901de005403a840f003e000401d803110c6047c05c8d1f0c5a04cc267807080f315ac03c8f3881df037c17740bd801a17743f580ef15de073c05e40ef81be003400f80010bba1fac07780bd817a047a077c01500ea103c026803b039e18b456684cf1571037e00a8075001a007c0008839009a35bc01d822f023e073c915862d17a227544ed8ed71242227406f9215159a2bbc1a282a1055d037e01d8015001a20e4117804d023e48ac00f800117a2276c44e89d512423b5c42685dd1ade01d43f5856b034232645d5812f068a086c2078d5f1a6e3a2c060824701ea0bf42cf92eb176900360268031002a01d45bb800d006214c2006c015187a00c4026807516ee47c4006821501be0a0421b8712801b0134018801500ea02cc5bb8c3d0bba35bc3f58579098a122c37484c30b72305c49780f50cf600343ff88251da9037e00a8031009a02cc03a8c3d1ade00ec10a80010cfe48344f4889d05722f743cf86eb0abe365a066c5ab019901363f588fd0099023e00f8000809b309c026804b01be023c26e830302b1023e01d801500ea047c047801f00021d2c2fe408f80620d8c0ac404d81be013427f8a3b011d037e613804d196903768648e6f097a22445da40cd8c2218ac30640cba3c6224481f40bb8eca28cc3b140b9823e00ec316801500ea057c2fe408f8062389a026c03112ba216201dc031009a2af401d874b163500ee018803b021217d4026cbeb009a047c181803b02120dec00a8031009a047c05785091222249c5b18bd700ea2bcc56883c1259e02cc53287f91ebe181472f404d8062005403a837b15a2184c49e891f011e2c6401d8af30efa342c0268dae811f00ec0188af3002a01d43f580cd023e073c1e38b010ba62f9c9678ad10c26247c49e8d0b249e275476b8345009b042c69b403b80621fac55391bf00620134553803b01ba00c44e1404d807600c4553884300622a9c2f680310076005403a87eb017a2dda01dc03115e6047c026803b127a2af400a8e7500e9013601891f1154d00ee0188aa7039e2c04579801500ea30fc3098ad106fa332458c4031875e073c018803b009a2b342f787eb17cd01361d781cf006211dc577403b875e073c018801500ea2bbc55c803b159a307c0598613127a318a01dc2790063179400a83af183e02cc3f58031191e48ac61e8d6f0ad632ac60b4031875e307c059803b009a21ec9cd801500ea0f1c20a807100620c34591844d267e489a026c01500ea01341948edb00760ebc60f80b305aa02e49cd8e7500e1013601d83af183e02cc00a807524560f3c5598acb15a61054018403b8bca0ebc1a9887501de169a010c7eb07022fd200ac0150042032c65a40218196008400a915b191e023a010c08f015e047c00a80cb009a1dc42e98021084e000401d8381112e0744059403b8196109c000808f015e047c190833f002a01343b885d30ad604bc1eb810d146a03042cf880f002a032c047804d015e174c2b587eb02e246fc252803b06760bea026c0af023e1fac40180ef0099023e04780cb160600543a18b04811f073c08f83af088646b4095808f0002032c00a80bb16362bdc56a81850cfe08ba05dc1cf023e032c18181cf023e0ebc22191ad011e00042af80151dfa02cc05d8321177a24bc33f89e11a0a2bca05dc1cf023e0ebc22191ad02562b4405d8aca8197037c065818704ee033443e41878196063c0e78186831f037c00a8260830f081c08f40cb831e037c0478001002a061c0668c27023e073c5079177159a2bbc55182dd06420f5c5178b01021e) (ReplayFast.packedGroup 6 0xd5226ec0ef0bde208c08c87cb0b9202cc3b68771025e04343ba877309b90b5616a85888b7f1dc408c85c9016604342f485f50b7d107624d841c8beb06a410c80ef0b9204342f781190f9a02cc3b68363047602e408e88232146169431380c1041e162c5ba8bb88bdf06a408c831f0b9202cc3b6811d0642203c06f85ef04761dc4086826d21460fc402e85a5239a430c9ac92d300d64a322f7c5c90642037c08e880f023206a418f80b3031e176413683f106af0d641ab85eda6b20b222f4c11d04da16fa0d4c1a901de04642e4832f8166047419080df04da17620d4c31f0b9202cc3b6857d065e047419080df035217622f2c6ff1b8d124681b85bd092228f2197c5c90166208c3b6877502321f2c3b8812f021a1dcc197811100ba16fa0f8c6fd0fe2291426281f08bc304bc41745dd888a055226ec05d065e04421aac10d0f9a1db41918325064e0444405882302be04bc0da8def1062278c4f090e712ca24a4246925b0b160d542c441a9900e1fbc04790a3066a06a407180d909ea148c14c41a987e2185c2d287e502aa1c6413580b882af1dd43b981e28233047426e831f0b9202cc3b6832101be40e41f28375110a477408c80690bb2202c1c088350352055c16444dd8b9202cc19080df09ba17742a785d88bbb047419080df0eda177226ec32101be04743b684dd0bbb428c2ecc771021913762e480b3023a0c8406f83e509ba176430b903703364b4a26ec80b09ba10da2ecc5c90166047419080df197a061418f81550bab1d2c05c45d389c6132a24cc16909321bfc3f245c98e1214ba2dfc32101bd107e33d8faa883b123403642c99dca41920d4c0871d32013a0abc16d0919008e20f841d12c6008c33f86830592055a011c0cf03b2107c20e896319e606a4341896900460f5445845b182be19fc272426982be02f47d580f504d1114e2448453002516be1e581e28b5318fc6fe432f8b5e04cc19180df0f9a057c0ac85a9195a20bc313848d0cfe0cbc60d45af82661f340af8159033a11045b98629065d16a609987cd02b220c441b819d0882189c5b9832f865e27820e0c11d1b3105be0e0816e8b33132c8fb80008b2b31845a7923b096d0a1e247844308820004143814521be21022bdc7050e06036a2bccbdb01bd15ce2f58c828adf0e8c1d5875f029e0c5a2b6c92912123fdc0a693cc8aab105429c89e1183514e6191890912520e8c6b2813d052a15942d5432f92520cbc2758608865f24a4497901d065e16aa297c76f016501fe432807e85ab30b46ad40798ada2b4c16a80790a0f2b6418180df011e21d429c8acd1b26275463e8d6b07062a7203fc7ed0a0d01e616a856d15a601e456883030fda201c432807f0a0f1a7442d43c98dfa26b216acd8d01bd01e62838ad3060601e428e86b10fda023c26291750a5e26fc497855d0abe2b3489a87b1232e05041e482d51b3914be06f87f50ea617141a681011565141e047830301be21d456686b11ace18a44e389870ade157c37e852f137e2fb42c485071252151c38480791eb613b42aa860a8adf023c1818875159a18a42af86fd0d6214bc06f851d1ace26fc5f68589092a26f45b180790fda19ec26280730e7a177c1238d9d06da03d444a407981be1ac4047856f00f22b643a78ad3060621d41f68acc8adf15cc2b789be8ae7037c3aa8d6703422acc3558acc8adf2fb40d088070f9a037c18187ed0ade15cc56685c70b12125418f8cc70aeb1bf42628d351a5115ce43a83028adf0c0c047862910ea2b322b6c74f01bd14e656c86270c6601e46918acc8a3b037c29c8ad10a3a0d342e38acd0606158e1c188750259147628e85148aab0294005453f87062b52297cad101be171c0d98acc8a3b26fc61f8539011e1474297453992d60c0a297cad900f2364a28ec1a10a3a219c4038a3f0a5e14c618f8d6f07d6257a297c08f10a62b342af852f137d14764df808f086629c46b7851d10a62b342af852f9dc2005456a451d937e023c8ba892f0abe05c456645158fea037a288c55f20e6118a287c32320a103762e880dc8a1b01ac28640058ed20012263c7af098d007e433801e875f219c1d7450b90161a4a284c5f70ce913fe2fb881289f317dc35744f58bee19c200cc5f7003113c62fb8da682db17dc0b644dd8bee19ba267c5f709f105be2fb816e8003188c00044cb8c36000225bc61f000105a60b48000895b13d400044ab8cae000224dc65f000105860b0800082cf059c00044998c2a0002247c6590001123632e800089131a9400044878d2a0002242c6910001120e347800088ff1954000447b8ca6000223bc651000111ce327800088a71a84000444b949a0002222c5730001110e2b6800088832024000443790220002218c7030fe200742648da886ab00941aa442788561b6a205c4851f1d03760fb80dc880722cc4c5408d811a3d1a1a8c56f06a10fce2f18850873f1fc41cf40058a9e00121f3c55f091d0f8e0358a3684df0094218404f84de013a136c3f104d90f66382909e805300a424c43cf8052126a1e3c06b2115002e014800a804f009c23d4257810e095a0f3c86d03cd0ebe1fd8b68874f0bdc899439990ce28521c7c3730aa90e3638090f484eb203c13a4387885e0f9a1c0c86f1d3d0df68a6810c863b15ac18e428b86f20a2a1bdc7bd02b10ce619c851086ef))))) (q (q (q (ReplayFast.packedGroup 6 0x4344dd87d90072442c0b28a2480730444049852f00061dc408690b91046109401180ef137611042af88730ee61dd408e815901be026448880388133249c6f286f90df61d6c4574039884a1dcc3ba876d19be055c01c83bf106e189c729855f1f2a238c37d875b0eb216ac49640398abe0d1406480991f2a00e447140999256278c04c4093823a044401180ef000605643b68133081e024c06f83c10a5e1dc408687750ee6029441187991bde32244f18ed71f2a337c091c0110c410296384811101be0f0420780ef02b2023c2af83c901721bcc75c8de50a1e349c48880d104a21ae46c44093812614ba04cc3a50746053c0a687570526078c422868705d5024e0888133081e047401180ef00061ac43b68771021a1dd43b990c5104637bc4f189e113d224847ca8909113a024c1b180b90de60a84497844108f6157424188351f6a12da049c1110266103c08e8159030a0c341248ef313a605fc228875f03c6239c1af80f725d900e637d835e804714bc001876d10ea1dc40868ca50fbe00e2001c5c90166026405c8771021a008c001403989660142011cfa101260b62003c15f1ab604ca001c00310461724011808f013202e437987750ee61fbc0af80ef0c52157c3b8810d016605643b682a1135e23b4471899312c2240c4cd80070b8a086401c858f0182029433d86810cfa12440fc812302ae034406f829922320b8a091c55f0f2e1bcc46c82eb0246183c275826f01be0a2c16c41238c0e38f418240a581821fbc04786290abe0564304901d028a02940bb80eb03f240dc24885e5028e4bbc05f833b022100e605c80070abe1bcc4768903135e244431487970166056424a85870246182480e84eb09d212844a4894f12a2016401c814902961cb4175824f0015048e2e2867b09221c0414c87230246037a003c6f30abe238c4cd88ed120626bc4b086290f2e056491f858b047e1a0433e8261000e002427584750c1e1dac396817705b60bfa130c49501660564250894f00b2034413580de847f157c304901d09d612840bb84d2841b18a42af8df08323182462186c082f30d641ae823b031d051e04786290abe19ec3db901d0c123fdc168814f0fa9026600188230ee20434403809901be172405986fd0fda023c0af876d028e0c9c151871f0e3a09fc10d8495180e219c099817902220f0443a80ef023235d42af862917e105e637e871d0962439c15d41478006208c3b8810d100e026406f85c901661bf4047815f0eda21d44b680ef02321c7c24a8c070abe18a410d858910ce25a40998c091b120efc1e0883502f2044204cc5c901661db404c90c9094e25b204cc003104617240598771021a201c694876d0dfa0832001c5c901661db40a386fd0006037c04c8191041b08d438f4099828e000c06f80990e7106462e48147016606c4694411983e20862001c099028e046441c85c901661db400181110ee204340da8191101611140cec15508620cea0c8c33f0dfa05e6405871f0e3a27346038523105a13d40338191047e08341dd4003800602662e480b3028e1bf408c80ef1072057c0ac876d06c6037c3b8810d0eea1dcc38e8099026604bc603880b033a110408886290782155204cc76d0b9204640a38771021a05e46f789e31dae02cc37e871f04361c74151832706c6037c0778023013239b405e837f00921cd204cc7f101de086c6f789e31dae20e405986fd1cda02f44908ba7048e09cc1b880f5094e11840f4809882f302cc15186fd0e3a0c9c0aec40d0dfa129c23083ff084a044419d815c828f046401185c901661db429c814702f2176441c812f09c905e63b685c90166008c08c82dd0a72051c21b80b90de6003422285d907d63a1424d848d00da08e490d83e308a60a3414d8175081a0ec45dc82e113c2138c4d0417582ea1f4c38f4175886e1c7c3f08499076d051e2e480b30046046416e8539001a02e4077811104c217643798b6113c200b448489e311c63e54490842502be056426e87750ee605e472f83a305260a5426b838902ae051c31f81750b7d05e6212876d077e20d424d848d00da08e41f1828d075605e40ab88d909ae0d241288df684c30444379883902be05643b6813304c22d8426e89e313c23e54484802d0b6e0aac1df812f10610aae2128e5f07460a4c15582950ee60e2444181470b7f1a0c2a88cb88b6f1db431385e084c3043431e82608b630b9c017895b26c114e605c85b101dd139621b84d51062123487344dd833a1394220411982321762197c6131c110c9e3808e3a823304642e480b30eda0c9c1f58e8510ea024c16e4327864e17247d080b2864f04442e480b30a9e20e40498b7685471bf476e41198b9202cc0ac81330ee2043408c80bd064e02e468289e1065e1f6c0ce84411016044420a8fd10c4e153c51680df05460f043b98538865f04340598839065e0444097850a86ab15ac7a9432f821a02cc197854f01be024c001432f821a20e43b685e0864f172443a80b2819b0a5406641198ee204342e480b310720c9c08c80de864f17240598771021a04cc0af81d9107204bc2858111082a0f044a181a8823304bc2db40238b9204641978022835321d405c40f3877e0f5c742810c804706a405e81190b7e17bc077821909ba037c5bb882302be04cc079810d02220c9c3e6876d036a1dd43b986270046) (q (ReplayFast.packedGroup 6 0xd7411b8282803b0074825816d010e3b340274147895a051a13ac35d06b208b40c741638cf6170c07cc09d202e2ea2074c163145a100407c8823100e03a43f780dd1a860134057426d9b6e29a46f0404d8ba201345cb41ad82e209d482987b7226a2e3a0b1c0f9104603a4090c56b0fde201c2e88869133e02ba07cc0e901661d440c280f90cc6048445d8e40824302cc3a188bd017103e63cc80e9016604cc20d8def13c226644f4889d13ce261c3a881852776138c001883904f2057c09780f9036220cc313848f145a19fc09080bd01ce265a090c1d9035a381a07cc15f083605641df83f1089e058c08881d701760a1a026ce87009903a60028341104500162a78769100e431400280f904da03a462892c1106a12d409043418ed204cc20d8def13d2227465288390266057c136812f022200c41df8cad1cf60d0405e4355825e20ca1a4c0e7095e221a0e9c1d30b690c1e403873e81ab029c06a42ff8d020c5a17ec417114105f64e4889d10ba05f2176c74f163106663c7819885b71d0c05c42cf815e0af609682bb9bea44d40e0c7b11e7d06660368a2d0b3a066441a4193800605643b184f30ec9048e077855f0006056447088e31b2e24544b784290eca02ec31a813c80d70704088401f803e21cc3338558803f057c00f867f00d5007e0af80b90f32007c077800302b220f44f0892913324ec4146806b0542157c314831f027a182c088814510160fac1dd406b888a1234220806b01be0fec0c9883480d7110424680b90006023c411806b13c226646da84e3000205143cc93b1003e03bc37984fd024604440da81938f0e02ba091c90902b20a4414a8efb09ae16bc72f406b811e208c246844118e219ec22284cb0a3606d47c18110803f19ac0c980b900d6048c33586f3003e0aac4f08573095e17ac18385a301ce037a00fc66b003e14941aa42ab82be39e44114193888615ca091c66b0bce21cc0f781230a42064a151c4a5123909fe220882f10660b3426584b717224c4a13dc6fd072501a637f939f00d2133a139c8230fe21bf4262873d1dc60bdc3ca815f00063a6413d810d0412278c7bc8b61107a20fc11c81110cfe1034107846107d605841d942098fe21bf4262873d0412291405e8ee305ee09ca13dc7f10dfa131439e8209148a02f477182f702be34cc4ea82739dae086c7bc8e6d0476037a137c7f11c0216e2135c6331e41099e9de87b905e60bb2130c7051bcd093e0cd81f884931bcc857863d0d0a1a0c4ea89f31a9215144ca842b12a6321a01fc03f00f508fe23583e903f108f64b288e3261e163a109c383015d07e62ef804915320b3a0c4c4eb00061d944b0855f02b2044414a8291027a01c413786810b1602ec35b83cb031107ce31f863b07c20af449a41938bce3eec62c40b78f4602da0bbc1770d8632e44c189810f461e8461f8bd71996205c760879082ef3b243218d8e829321cc9648837062a28920a1c14900f503c61098a0480f7177c02482cf02ee050c00980f1033201ea0bfc1f308d105de08182ce82df1ec490541658092101a0a5cc5107fe065a01fc04901160e0c26085df017200fc77384df1d3a0bf45b8854d0a6e1f1c17d82a11349052602485570be23b9c74e8e02828f1214265413187fe1182093c627099503c684780f0817f201c43381e9011e012499b8a3f0b6631440368461064e147c27084db07021f4c3ef87e10dfe04c40938cd102de02fa091c873144a1b9a06bc74b0e920612058c47308863c92056cca50fb626ea048c8750d5612cc7ce862703660c7443586ff0ba2426481092170b7a19ec04880b1015a035c81085d1213221ac18e81b30dfe485c2de8dbb098212cc24b85ad1f3a189c35589fd0172037c091882281af1aac0d9831d0ba212cc24b886b21321bfc7ce86272042485c2de867b0162035a091c08f1c62313c3db85091cee0c4c29384030e4a119c190821b077e1aa206bc0ad0e922cbc06b8aab189e1dc425c4091a042174484c886b063a06cc37f92170b7a19ec35584b31f3a189c04880b18f3220f44f08c3f1b2602b2048c6ab10d60c740d986ff242e02c425985ad0fc23e7406089fd0122048c627843f1045048e007808f0a0e1424035827b0e2235bc54880ad89760432048c6ab204221ac18e81b30dfe16b405887e1018212cc7ce876d000602b439286650326086c00785070e2235bc1a38ca11dae26fc4ea809081e7189c84b847a8133007438184c9206e124a01cc47708fe01b2008c16d0161000e0018039013210dc008852f13761762011c3b70fc612da008c14701be0c8404c808f041e04cc4118039004603bc00181590eda0044086847b01e61e646f787750ee632244f18ed71f2a2cdc091401181be0c8409981590ef61de4103818108b61b9476b8f95002203443104147813200e4001876d0bb211ec85140998072008c07780030d6205643b6855f0ee204344058099026614bc67089411046083c6f789e312ca029406f90a306660fc431386d7144a199c365823d236e256406081bf0b1e0a6c24a87230fa61f7c37f92170b7902966f789e9113a157c4f084ed13c6248476b87730eea0c8485a8d15125e3d6c59b826f02ae082c1a3835f11ce009c13380fb01ee233a04cc0390ee2043440580030eda0fac4398830812710ac17540398126000c3b6852f0ee2) (ReplayFast.packedGroup 6 0x4d644da906505e245cc637899d25c6004c14281c30b7613441c6904b0e4909c626286fd0fe2036417a827084ab1d5412a422b98a220a40f5813b0dbe03042a68c2f1e2e1f1a110c55709bd07de00281f70202208c0998111082a09e4059879927761d442718185015e06c40dc81bb0cf604740914217888a2d6a080c1012311084e2629197026e06e2080c5d70e9e2bd458192a515ca375c4f18c7d1ad62aa4057812d098a04020fbc80b03ee02ba100c20f107d07de09680d9898a175c0dc836f0d3604dc2b884c3232e0cec91182f312e20ef2027c20f1bdd00761f883331016289423d818b009e007406c817083a7121c00941cf93320a846da844109c606ea0e6c4410bb906ee241847b03571114265417d815206ac2104023901631444158161004505c69699359209500ee57a8c05165100a63f690530f5e3302002c029000a21d405c809105b100664118e7913d222744f189211dae04cc0ac820f1abe21741908251005603aa002c005005221d44c740058052006443a803b000a01e4048831d018235bc95583c1068a32843a4893d19b9028e20783c10fea028c4df89c70da205f42b385651212261c11582170fd100ee0148875096606ec01d87df00a100ee0dd80290032142c00281cd0cda19ac4168807063a17440b890530076073a0e6c0290966001400c8079100e0c8416f41bb8052142c4148fa0822b12cc2f585168187030c07b811483270c940dd40198326001400c8029001e04bc2858091035b169c3da8b4a832721d4014410582b2000c3cb80ba816b053c2094029805202ba055c4111f3d00a600c80b502be00140558079026604140888029127a0f042078c6b123602f41c18184829b01dc3ce80ba805300140558079016a02cc0828111064604cc1e08ca1068608841138279121200140558079016a04cc08281110782023c191840f0746080400c815f016604440a68151029e26640ac800300e20a4c0c984570f360c5c014820b0c56144a05ac0af0e4e001400c8105015601e4047857d1ade1d3c50d8af516322b948f583c1035a1fd432080a3137e09943e48909042e02d20d6c563066d028e1e087f5137e26f44e386d102fa328448484ed1eb62d8c4c3822b068a345405187e882430e0c55041058ad602ac45590e702e217443f78807011e066426781ad0676129425e828881ab166c33589f0815702ac00c800e815702ac00c80050afa04140af80d5024104160558005003204840e681d315ea2b745798b7719a6278c63e8fd30e8a04120e9c005003202ac09081cd03a615f417681f713c6278476b8c7d12122f1c7e98213064610541e08d071aca0d141d181fd02a2233445f82319eb60d7a109cae5153e1d4c3a28ab507062b9a0fbc019015604840e68cd283a72b4c564889316ee278c63e87f5069a1d1429f41cd8cf619fc10941218ba202ac2478030820b2a841c18af6815715ac00c800f003202ac0af8005026609e4082867f13da278c4f48ed71242227433f800301be04cc0ac820f10ba0c8441290b520c200ac07a8567172e02e4006825101d64ac2082c5d11016001424781d3024102ae40580191156439c0e681f713c631f43fa85cd020a006486c80ab05722aa2055c5d103a60ce40554105811a2e5c6fa87030e0a1f840e292ef013a04120fbc1f71bda07360028019163208c40e689e312421d1458d8b9701ea2d9a0e6c67b039908c600c82139bea2c643a28b1a83ef202c00c8005091e074c2e881219f3a04842ce41d3901615cc8738354839b00640e940d58cfe04cc088841501be0f0466981cd1d1e278c4f089e9104a24842b6889d0146035478782a48117022c27c41d393da2bca0e7cf1d20e227aa0e6c1330af232cc48841bd8b3612942578f1d039903960b08c5080330064403886501b715ac3f785cf0d3209b200cc1cf0cc600142b589b311563e747d080e5094a036c0fb8019042606f200cc1cf0cc626cc7ce84a501b6039406088ab0ad6179c0fb80310032074a0fbc06d10160cec873829b009e0ed4241917309ee132a0e7c5e3000a198c0fb8133041e208c05e80df013e3c747d08f9d094a22ac2b581cd1bde4d240e741f78bc60014331809f01823c740e9c0051f423e7425288ab0ad646240d081cd1ade30f40e78def13c63b5c1a283c1262d073640590e70676066482b883482433c741c04087889a113c0e681d2800b25f4002404d8fe2267a018c44305061672002c031100e001404380e70bd607dc8498121145a164c118859f094a350c0268706824307dc0738349106a14343c74087824200c400288070726021a092c7d701b903a6074808e810f049441a80870b4104963f1827501c1021e25784a5010e1e3a090c031000a04843358593015e201c04787ed1d0e267c9eb8081066603a415141218062001409040e9899e15042a192c6806303a414380e70bd607dc1b88125212600c41a08a2d0b2608c42cf84a525de2e5c86c4341a2860a1e143837100620d041c9ca2d0b2617442cf84a5010f432404343818002318425b43718cc6178c4b388690b3a168c3ed90f1095e34b2143c287006202bc2e8856b098a3a1c1374341850e174443480310f7e02ba143c9670cc622f4057404f90160a6c5ac804f09e100c609780308507110422185990b2a166a0b6cb190ea62af2043c35d0462))) (q (q (ReplayFast.packedGroup 6 0x10482a86dd04da004416682cb0cf210f43d983a914f100ce3fa803302360064047818b0abe033405390c5137e26f44e48b63113a05e42af815715ba017c57b41578abe2fb4619874915ce48e471f81d702ad05e66208b1a8067046c00c87ef011e062c2af80cd014e431440383f106660cd46b480c10b4a0b8c0bc861704760b2405081090fca0d2c0a286e905de1fd44e38987137a2d8c2af8d69004a26fc280892909da182c307892f0cfa13ac01984090622232417e86e31421046e0c580cd014e2ffc04c40e986c61e1c385409981c600643f7808f0abe201c2c4858b092a030412a8d292192026407487870a32046c41a425585c6434c14c418b819a029c00287f5137e26f44e48b63113a062c1854235800a0c2a0c5c0190fde001457790c51602283c403808f0e4e1bf40718adf242a38fc69f81d7048e03d40ab855d073e170c4e587b10f6d055e1948f5b133224a448484ed125e062c1e180f302a2053c2d5839b01d61dcc21040f38c1e1d841d540e38dfa0064403800507e20ccc02e90b301c634a430b882903360a6429190c2819b006405390c5011e00143138153019a157c31486310fea26fc4de89c916c622741ad8019218a285c39380e315c640ac07989f6819b029c00287f5137e26f44e48b63113a0c2c4948909000a006404790c502a62c043158627141e1c9c0718adf242a0ca471f8f5b01e617e430085ff074203341d540f38032023c1948f5b121213b40c583c30ebe16ac47c83ab05260952071c6fd0032201c1f88333214642cc6948c510f0e185c11a8f4101c60dbc0c740a781e6006404780050e9e286c57a8b191606359c2af8629137e26f44e389c91ad22fb44848929133213b45b18987113a16242808819050a47ac57281d71d6a029c1948ee11eb6062c204835f07860c5c0ab80eb0f3a0a4c3b34285811e18a42af8d690182201c1f883330b4a0b240a2860f203a139c275867b0fde3f3c74c8135081a029c00540f38032201c432905500220784183876d011e0a142af874f14362bd48f583290fea1d244df89bd13922fb44848929133213b47ad8b63113a38fc69f818b077e0f141e188330c4e03cc05380eb0c1e0e6c0be418b865202ac63583a502a20cc2008c30710ca201c04783f1066620cc51282c1031604d4832843b09e20042142c00506c9075e0eb83c5089d08265bb8110814b157c5f680a483272c047e68aee82d71f846e3833a825f2f3c0b54127832624ba052c9290b160c1480e404f937a2d8c3fb8f18805b0dec5014019850a013c05c8003014a04cc0078799025e049c104874b030a27844cc8db52762279c4c389e31dae001407787090de6057c0ac802d05560064088811d00d60a5414884d711de08a4158857f04320a2c1a380de856335640f1863b1ff90066052815f00ba07dc00c80de855719fc341868503ee044408e82931f2a16c2104c2ab1bae07dc0884127815e013e02789e9113a27944d480a5001e0a143cc8003000a057c099820f024e08641c18185061a114435e87c6824f0a1410780a502be003c3cc82b1009e278c4f289a913d222744b286fd000600140778133024e06141868f5708a21f1c05e86bb041228ac390855d1bb1049e14280a5001e057c15886fd009e06c43f889e9113a279c4c3800501de3b8c26283832502122c2a181268563029400782850f32000c00280ef02be09e4059804f13c2279c4f48999130e22743b1875109c606140d884c50706122c10c8127826602f40ec820f08a2372c3e2867b0cfe049c363404f850a0294027800e850b0014052828505a626f45eb82b1014a003c3cc812f057237b40fb816a85730294142835a856302bc142c0a5000a0a141588d6b1ace2a9c1c1834a85632c047e98286850b0a14052800f137a2f5c5c542a58e9e0a6e1c18aa8850b0294097880b050a135414d883121ce148c4b6429b814a04bc14284d50c4e003c0028c5109360a6c15285c704320e0c7c342a5801e1fd44de8bd7054a37b457942a58fea2494007429b96022bbc33f8caf050f1d54551838315710a160528005025a00ec1c1821880771fd44de8bd70e9e00ea141c4a309b2496a138c80b07e220c20fbc4d509ca126c62841cf8abe18d4454416782ce121c25b41c389d600ba052c0a51046001410782710172070c06f8321000637bc0e789e08387029413880b9041e208c2eb81f7000a000c6f789e1039e1d2c08e81c3030909c609d81f684572c1456a8fd9155502960528c3d03ee1c2409d827504ca08ac21f8d6f0f3220fc4f189e11dae2424181874915ee2b9c6448d0707820ac2115c1f70276029461e8005051610fc0f2c799107e278c63e87f5061606ee2e58749155504ee2eb8ee3098a1bf43f8873d1fea4a0481b89ef0112300c083878918a228940f5829e814b02941388274814b09c421f8271131e09c43cc828303ee0014185874919c2202c2eb86b1000a287c56a9253064220fc64489e313ca091c76b892118fa26a468a8d6b01ea2aac02481e521ce06ec052855f11c61ba4142822b02761b4c19d84a702c90a1641a87a90e3d04ee670880b18a208ac0f5813702762dc417841bb890606ec7c885ba84e3202c2eb81f700e615c4258833b21ce09c2141c80b0bae07dc1f8833304e2070c13ac7492221070e19983f110160014145823b02f2) (ReplayFast.packedGroup 6 0x1c6051803380660064432880700e1028e014800500be0afc034c0190052001402f87ef0432171400388070dfa131451581f11dc61cf43f18c510f5e27d41fa815a80bf001c00c886519c100ae9998764805300640088079011e001402f80ef0abe0c8409980290c52029c0ac802b02220f04207903b1f260324034891f127a260c78780ab10320c4446580fd1a6d01a61e086290abe2fb44848929016a0e8c1488295052604f433e86c88057017c00c801100f2023c00280ef026600a400383910abe0c8431481590e12028c81d80cf019200ac37986f90df602e42048069123e260c2808819014901a62af8bed194216247978d8880570c842af8629014640ec064800302b2238447187cf00d2245449f89851812140440c8d8900560a9c10f841703861082051c55f064218a4053815907a601a437c86fb0146234448f893d1306140440c80bb00ee3f244b08969120e30241b080cd0aa6139c363860f089202a41b540cd84160aa417e831711ea0da412582288147157c5f689291f92162c1c480eb11ba06ba034c55f064218a4053815911c623b43e78df112de26145fb8e190a0220647e4858b014a236c10584e7035d00a602f81330032057c432800719c2044420788070d3e0efc047801100f20c8400280ef0abe00a405c86f311c2143c0c1891501a20412014c05f003200a40af405f80d2017c4c740778812029202fc011003201e402f808f014601da02fc069131e01a460580770032023c2af8007100e219434f83bf19c200446b780790fea3f644df8bed194224bc0e783450192001c00c880710ca1a7c1df801119c235bc03c87f5137e32841a181ff005a023c0f0840f00bd01de11a8069800a0064047801100f200cc3fa89bf17da01a4619855f138e261c4de8b6300ee2bcc0a9905d1f5e0c8440c84ed1eb6102405280c38d02069436040a591920c5c07e853480ef0064047801100f201a403b80a38a8e03243fa89bf138e261c4de8b63064214043148bed20ba30cc2af8f5b09da10241c488c911ba03f469b902d0206029203bc0330032004403c87f5137a2d8c00386fd0fda0d2c0b787b706de2eec3538247141101a6002803300220064003880700f20c845778b01141e1bf404780a315be01dc2ae813912e6131c26484a700d20a2203bc3210fea26fc7ad8aef141e272444e89bd16c61c9c27680c300ee1064688937506d20c3407d833081871fd44df84ed06423d6c50789c9113a271c4c38c91050e02ee0ec80c326fe0e24204831102061544362405f92120e940a787f51392227422781dd04622392003c00500be02ec00340c787f224f435b8d0a8177086404cc057015d01fe03f80b8800f0264059800705b501fe19082a0800f006402f8099000a004403c80ef00fe23444c1808f02be03bc3148133025a06541c1848b017a09a433d8006814f03441ea903a80ff023c0af86290abe04cc5f681cf1f9216240598ca1011e157c03f9041079d026e7ac845f125d0266057805f0132033402f8005014e086204cc019011e0264008805f00f2157c3fa802d137e0c8449784550fea271c4c389bd16c626fc5f6855f0e9e2c64314854720ba14047ad84ed10323ebc1c48409062223247cb853481330014399407f844e0f4c6c440718fde43ec27d867914f1017e0578033803200a6432880700fe00a48d186991ada13ea008c0330032201c008800500be431410c85c502360a2c16e405f815e004400280ed00af0e0c0964029900e2194014807e802300cc03880b90032023c02f8111023a00140778011218a057c31487090abe04cc00186f3054226bc91f88e11306258448a85010b161e5c0828db50eca015c06384eb052a002a038c0330032004402f811d011e001407790c502be18a42af8133013225844b48bed01362e645b18927120e22744c181850a02044420781d70006056463583c301761bec0798d3f073601c40be40bb82b2298405d409b800a00cc077801900224314099815f011e2fb44c1850112d2227402f8111081e18a40ac836301d2314405e817303b2113c9bf884a80bf00cc00880e3017200cc00186f30f2e0b6400c808f06660fc4002803301de0044862815f0c52157c403823b0846169406093590b1641946ab8960802302bc01982790006006400280ef0022057c059880700be026c09641038cfa0bfa04dc1330222103c08e808f0c52157c0ac8383017a076404d82d503aa356c0c8849d130613a44848929133204f40a6856e81370dbc26287ef011e157c33d86810d4e03d4081809b0e6e2eec3ca824706ce247c5f689990b5202ea081d10110c2465c21e405f898a00643f78807000a0fc4199805f02f2177c08187b708720bc43d88141026a40dc12f911c8207177c19983f1098a1fbc403808f1f9e12442dd8705020644043a0825f1ef241942d2818d09e105e6199818f06ad017e19984c50fde0e0c1b7848b21661c0c02085c303821eda020c09d242e0f1c94640118032201c4329055002213ec02090fb0d321fbc33c8d0f077229e2019c0330b8a0064403800500be431410c811b0066001400c90c504320a2c0ab85c71f0d055e6a58b0482370a2c03984b10e7232b40e3405f8066171402f80af000a00cc10c80a7019b171c17640a787062c0c3a98ab880bf00643f7880710ca0c1c34c90fb09f6)) (q (ReplayFast.packedGroup 6 0x14c2014c6c101860e2c0ed902d11ca231c07e4023800e006c0118005147e42e442985c504320dfc05f824f1dcd008e0028007100e219c3f7801b2172005c51f862710a601e404787f5137e26f44e3802319422d8c4c3909510b637a468e840d14f235bc5e385290052012c3e4852c80972fb44978b4520ba16247e4847901860da4102807680532c6c379852c80470014003880710ce006c85c8a3f0f6e10d429883130cf6005c3138853011e008c2af830a8047271c4c389bf000a008c36081cb08de11b41bf83bf0e9208aa011cee11635006e0578017800e00540024007800e401400b80050046001c8028007087e0e0c003801700c210fa00bd189000f005c003808500090066002837523ba1e1c24681b4800f012c02880191a1a001c0288b77255601440318441005207dc00d841d10521d543a4823302d634a4560401b800e018c00d802880330064028c04b00c6110400b8029000e00140289337083a025c4f18c7d0fea171c1c1830a812f31c433d84450bbe12dc2658b71151203fc2d98164803706d40fb8c711bde19ec206801a80c7012c03180971d76171c72d4097800e0d2c031c04b002e01441c18ded13c60c241854051802e001c1c18c0a8097005c0148875022a12cc2f5849700a10066003834a802f00a40038017009608643fa89bd17ae006404b80630147110400283fb00ba019c199845d076e4d640b0926d18a210740da409f888211143f8804d04f5025e6f6834a8033001c0258219002e1fd44de8bd716ee31c433d809f0052111400c92ab03ee028c313882902ae025c10c87f5137e32845f6828f019e30347364019813e111405384410096005c0038b7704321fd44e38c9100a626f45eb89bf19422fb401481cd063e0674638801923962a7c55a90910d0a32744e883170446087414140a7800e005c1a5409f800e012c10c80171d760d2a025c56b002e012c01480070966174406a40178052001400b802387f601f200dc8290045005e0148007002e006c3cc809f04321fd44de8bd71bda360433d80a50e922d8457340a5888a028c052823908390296222800507d607dc0518829083a0c9c18a921b04c605d422e89aa814700141f58441096e0394742401b802e001c04f82190fea26f45eb8ded013e001c10c87f5137a2f5c3f88029000a073422280a504721074051801907d606d419d8c7118a2006c26481628147001c01482190fea26f45eb80a50436073418f8445088226fc6508343068e0efc060883518a203e405140a5888a110437e871f198e1e2420e8381013a028e7408faa802f001c1ad800715a20c845538029000a1bf404f821916021fd45c389bf137a2fb46508bd7193a005c6388def043619ec206871f198e12542c8858d0c4e157c011898c813f1aac014c74f005204b4084829b1671025e7a58ab2805300a409640718ad63a1c76f402980e2001c0148219012d02562228441000a020c1b78fab0936123404a838e80e3001403883730052019a038c007005208643fa89bf137a271c4cc8bd7192201c46388017003219ec33f8441013e1cca038d15d000e00a410c87f5137e26f45eb89c7000a09dc638867b00e2202c6488999013f02bc2228219098a3eac07a809d05c2138c4e080431a8e3bdc554407b83e61caa038c2190fea26f45eb8ded05d9019e00283fb10160ccc5f085ed1935013e788867b009d00a600380290e9e0cda014c02900ce123c2e8803080d3001445581250f15019e01480070fea26f402fcbd7006731c433f8016805300144058029118a28b404180ae80531fd44de8bd7000a0fac40585d10ad622ac0cc806706a20cec0578b971bea027433d8d61076d005e6f18ae2800f00140038017006626ec7a787db1616172c5588a2b087d005e019800510e63384014805f03de005c09d81ac802f005c002405f805200cc7a7800510e6338409d81e5084a4aaa014c0070b8a00cc7a7800513761f74439802900be07bc1bf80690dce1b8429d807a80d300148bd88270291017e01980051376001c2e28f4f0fb221cc09d8bad03ca1184098840d03da2e8c2368313026d00ce01980ae802f0dd400b4033825a001c01987330b960a92019c0070b8a00762b58e4d0cc600144398d8701e220ba003c01d087e0014003801d0f3221cc6708a27169500a600283fb2175007609d800680331bbc5644007800e4622008ce4d1749001e0038011005a1fd44df89bd17da32845eb874f16062b4c94992a50f1a2d8441f8c71085610b400c8687039e0c5c44c801d0abe3d6c2768408803b0014223881501920d841a282b307c1006600283eb10e611ec6744011800e025c0028873131a19a40028873003a09c2003c005015a198c2b585cf0b36027c0028873015e173c2b5890f03de15ec37384cd04dd001601480070032004403c800500e204cc019805f0222103c1e0808f01de057c31483210abe056403480b900fe1bcc06340698fde08642e286fd023213140398a2b148a3b8c39e871b0fc639a43d783a70aed017e00280190266004403c808f072201a405c832101de157c0ac800300fe1bcc3cb891f135e238401586f11222245459b8db500be0f4c1538d8880bf139c3ea81e3083223fc82683688067017c01940718052001c00c800500e21fbc10c85c5057e1bf42628ee30e7a1ebc4fa83a70a95) (ReplayFast.packedGroup 6 0x1456c4067800a042a031c005155d01760028b0880a30014596404b800a2c7a021c005166900fe0028ac4806f0014575402b8ee230fc4cc87771b26332c3b1863704ba13ac2ff8126805302bc011c0050046023c3a78b2700562c643168d9313aa31f47e980288057008c33b8006804746240038033005641ac5cb85d1011a008c6ca402b800e00cc09685e30ad61fc46fa84c50ae20dbc33d8ff51b7600ac6ca4033800a4592018c43702cd00be20d831a8057189c1c2402385d2189c6674007800e080c00280070046057c07780b3021a1df431e881713aa259406f802b011e417402b80bc805700140038823016604343be802301de057c31e881713b2261c4e78bd713aa3b5c4b280df02b204b41908ec113a2006c1c180bd0432033c7368055044e11c2011c00701de037c0088005016604343be832104f209aa00ec55f0135001e39980070e9e001400e400786ca008c3a78ad3015e04b40038d6b0535001e00389be80470014011808f0e9e2c9c4b592931dfa463c1354023815e00140d0874f164e2ca4949801b004635ac014c29b0259008e0028b27143626fc4de8c3f17ae2d8c665890513a20b5c1059287016e20f43438010803f00141a7401d964e458c1f68b1880370f7c32380d12721001e61f80068033379440f4015890611142de40118906085a003c00515ea493c5934005800e0054002801f002206143a580b9217204ea00ac0150022007c003801c802b001c00a801f003600440c280190e96027c05c4019800e03bc2af815f0c5200640888011030a0564411867f006600ac78489e113d205440a786f90df624a4304813d09d20b940174019800e007c077815f002a01740148823004605140158019014500ae314867f072a4072011c333101600141fd89b5059211745f04017810a086200ac01f002e0054008801d830a1d2c0d44015802e00440c28005003a00542ea401d802e007c00e821901be0c8400881850046111451585d48047208c0af82190b8a061433f874b18e202e44f186fd02321fc40398a2b1dc609ec26289210e361f8c7fd92810e7a49cc7598d7c803b005c011801f000a28fc0088197029628141fe8523003900a600283eb032d008e00b80110412005c00881850baa005c0af80df01de007c384882300461114008880b0339008e19086290abe19fc63889e313c225947ca892909da3f242c483e70015007e008812c803b1c7486887248037001c00283fb032d0046002801b07f601f400d8069015e001c002801b06e609e41fd81970022057c05988230f3203bc01e80670222086405e8159023a3e0c4f189e113ce238c4cc89870abe2e84220809505260a44041867b0c4e37443954011800a006c1fd801113761f7485d4011803602bc00288730021006e0038265000a037c00d8873003e208c00e87091376338422080030f3204441918f4f01de157c01180b90de6238c3e781230056266c60486870d120a541498291020a0c5c478897e8047006c00e8007003e04ea00ec007003602bc01180ef0b9e0072011c0af000e006c00f882304f21e642eb8383098a008c0dc82130986157c33d81370d2e1a6c726809d17520be4715806a80470014439847b0906111413f401f800a21cc06f808f100e005481980db081a085403f8321123e0dac07a8c028037001c06f800502be006c04780150172000c19086f30f2e007c4298a3f01de065c313855f140a0fac47189af09fa25bc4cd81891b69007e002801b002a02ba00dc01b000e208c3cc800301be00141908023005200c41bf801f0bbe4cdc03681e901fe066c01f4031800e02e437980ef06421c24132882302b202f40188111084a3e0c64489e313c2094476b88e31332135c73693b111de3f12018c00702be208c05c86f301de0c8405e820d043205640028447102a0e44052867b08a631c416889e313c2279c76b8999130e39b49bd93b11ba20a9c03d4029800e03bc19088230f32001437e836f1776091c1398c890e421c7c3c4815c8047024400dc007003609e406f80af000e0c8407780b304ca208c0af81590e4e1fc41c1836f098a02f481b80cf041a1104011867b08a612247ef8c7105a2465c17987e10e06278c01480a11dae24847ca81110daa0cc47994029800a10bc6904023843213147d580f5013a0b8427189c11a8e010c4cd88d3022d006e05783830ad6001c05988230f32006c24785d10b3a06f4018401b800e15ac411815f000a19fc63889e113322e8414685d111562e5c26280cb140a023407a809d0fb21a2c1dd8110800f001400d801707f6001c5d89087144a0b1c0f390b9100e1e4c33488670e1e40cc3f7869909f6425453c853d00de1ecc01b85c28037005c0028007210e0ebc047801b09ea066c1fd8bb1100e1fbc062861700521f942f9802280531f8438b91cc8047001400388070fde005c1d7808f0fca432425e84930816150c267401b802e00140038bb1210e28b416582c70b260e641d783fb10ce201c00a87ef003622dc84a826d0b8641ec2cb8ba92351006e3db86ad086a286200bc005000e201c43380790046005c00d8a3f0c4e42e4429808f088e01440d381570a8e171c2af802501a2033c06487f5137e26f44e38b63130e012c33d80288097023c40c87ef10b6103402540298b8e20640144051800a219c4038d6f0866)))) (q (q (ReplayFast.packedGroup 6 0x393407780731fea1cf43ca8633096240dc1ec90eb1d2e1db420689f28057009c00d80211046037c088806b0c26247c37e87f1065e304479940278036008c010882301be0564035812d003a1e6413c802b13c200d441e401d8046004400dc0210172035c0348021005a03bc05c802301be01ac01380bd0ee21bcc067826510461e7c358815900d6111c00e8445090610dc19080c5003601b451a891f132626944f083dd18a620f4282852b0a660c3c2e08c871216191412884d71a9100762af80cf04ca208c3cf86b102b201ac223832100360074343868900da0b0c188831711d2229407881df008e27544e788d30ad203dc089406d84a610ac6444027805a0394011401d80d618cc2af801b10461e7c0ac883d0142032c4f189e107ba1e0476b88e304ba009c1b0801c80d3008441180b90f3e037c035832f022100b601080b901ae0084048820280470084034818502be01ac01680ef0c7a008c055882301be0564190842700361e6405380bd0432033c03683dd0ee234cc6cd89d50d0a1a0c4b280cd1f92087436440a7804201ac4118a2b088a02ec0f8406d819e18f440d939113aa1f344b28c3080d3008c055802110461e6403580df10460cbc08887f10dfa057c77184c506de2eec245825b0ee21ee493989fb01120b147d58619086e488c170402d804621d4055402380420b741328021004603bc03480bd0432008403580df02be18f4067832127220f7400d882301721e7c055870902b200b43c089051b3627cc4ea86850d0610ac4b28995019a0b9c6188fc90392255423e85450e5900b6105825d005a25344f18965047a16442b084a080d30dfc010815f00d6008c077863d104602e43cf806f0156037c99b832f022201a427e878100da27cc0f4840d047d01a6010806b02b2037c411815f0172008c07783210f3e006c084844700d2273c5eb883d005a082c3c1824880d3006c31e879f199603c469981e30f8600b44f1892100d2208465c868305d6094c215836880d31a140d28176805b3b044e887ad062d008e04880aa8043008c01080e28047008c0108d8c804701a4053802d004600843aa88751536034455c4021805a008c01080a98fe206e4262869b1fdd01fe2ed86fd0fe201fa053c02d00461bf43f8802103de176c03fc3a91dc61314515807303e225e4258809700f60a7a034c02d0022008603f808f005a008c0108069009603540548063014e26fc5f680b680ff008401680d5006302a405389bd16c62f5c4df8ca117da018c3f880a500461bf40348321009621d477184c50062017421887951b521cf403f905d19da0cec41f8211086e3a9206ac02d00420e0c07140b7a0ba21d402e4021805a008428e80b70046023c43a82190fea26fc4de8c3f16c6026c05fc6fd0fda3b8c26287b10e7a1edc05f409b9d26026a05fc2470eda27bc3fb907c816f0084016802300cb1fb45228ee3098a177c66a87af0f6e15da010c0651b1a00b401180b700421fd443a8218804326f45eb80b7005a008c37e806516ee1fc403780a510ea3b8c26287950e7a20fc41e82f7081a19ec095827b04be42ac0108b79017e3eac3ed8445077a035205fc1b7020d02de016802300ca029405b87f5069621d451580bf088902de0168023137a2f5c4df8c3f10ea3b8c5158795088a07c441e876d0cfe026e3978b0080cb00b4052802300ca2b441c1834d0fea26fc4de8bed187e2f5c5b1909113a22b447608a9d069a280c43a8031159a1f34195832d1a6616a43c186c880cb00b401180a500ca1fd443a80b680cb00b401189bd17ae2d8c19080318dfa2eec771836f048e1e5481b836d107a03d420f402d80a22d1c3a49111005a00c43a4802901222c1407280d1155500c613a87490642023c5978a1f005200b4358844704ca00c40588aab04562c142e580cf07be35ac4df89bd138e30fc5eb8c9101e2228c473806502f500c604d8029005a0dfc2ed803101c903462af80d081e3332c482864b0415026e13a8029005a35bc3a4809b0122039411540e990da10cc4078eca81cb0dfc0f7814303f100c621b8445090607bc23988df00621b7c26583870a6e004a071c755007d00b613a802d00a1030e0488028805b00b4605808f018609643fa40c38052171c0488b44805b0144181835b014a030c01680290b8e024413b40c3968e030c028c74900a1030e05280c31ed20cbc57140c381c6030c5a540e3814a00a42e3809106a6399419740d5812a2b7c54f855f1ae103463198d70819b3b5c63e83470a29032e122883c818f01445828af7155618cc2e58cfa818b30fc4cc88170ec6189c2e940b5816a1fd492981810dca3b5c2c286cd005d02d60288a1f0169030e3098bfc809f111402740bf911a086477181f10f2a02ee3b689fa805b1fd40168092816f08641b78a44816b31f43fd4093937e26f461f8bd71d92332c80a8092815b02ac16780068127024c0f140ab8052208c059806b000e15ac101812d011a2e5c6fa838306de174438187991c223f9c33d859d0c4e35fa049cec1033e20f441f86830125001600284fe815300141be40a7800a0aba052c0050501028e0028c4681430014126409f800a2f0a04dc0052771025e0029378812b00149104083800a47ca03fc005034501f60028dea80f7001466d4077800a061a037c005023d01ae002810c80d3) (q (ReplayFast.packedGroup 6 0x106c41f801903f500966b385c7004a151a003c041000d034e133800681a305c4003404d809a001a00cc01901a5033e2548006819b0a2c00340c98482001a063cb49000d031654a80068187222400340bf90ae001a040c081000d02ee8648006816f07d400340b581da001a056c363000d02ae1178006814f1e2c00340a5918a001a051cd85000d02869e08006813f39bc0034095a5e2001a049d24d000d02368db800681133cf40034085a046001a041d049000d01f6741800680f332f400340759b46001a038cddb000d01b65f0800680d30d74003406386b2001a030c333000d017e1f2800680b708dc00340558476001a029c22d000d01161b9800680870de4003403d800e00b409f403788363c8a012c9bf004a0ab2019c4830355005e00384c50916174400b808d1d0e3cb43c5402b890a074a013c03d000d005e0928006800b001c00b80270dfa00ac3f6800500ca1314117873d0fea091c4de8b6300fa0fdc0714031800e0aec1c180ec805700140218037002e009c37e808306521fc426288b51dc5009e002803280431db40184005800e005c01080050fda023c43a86fd004e1314032873d045e091c3fa89bf137a30fc5b18d930c66027c71f8ade800b001c00b80210dfa009c3f884c51dc64a0429e80890a921864864802b000a0554694848b1e6a063c2ef8d7d0252137a015c0170042009c37e87f1098a4a0477185490f2a004422280a516f604ba010c017004200ac0968007070603b402a402b80420af400b4021804e008401581011c36029402f89ce805700ac0e840218ee2005c00880a5005600841b283831e3605b2015c0171bea2e5c33d80f518e2278c4908f190901009e0298017004e001c022822f07ee21d437e87ed011e131413d873d07b21db40154053802e009c0298007008a03b40478771005725ac0154055898a023c24587711c9e00aa029c12d004e0aec00b4027800e005c013805501da1fd44df89c7187e3244029805b20322c2c2ad8ade80b701540138021800e005c07680110041015600b805b000a001c43a87f10ba203742b58071199e167c291805480b7005c00388750fe2037400d80558f1604b2027c007089608b4671402b80561fd2010c7f5137e30fc00b8d930ee2028c04a809b009d005e0288017011e00840258b450c66364c4ea8c7d03761fd2025c007015e0a2c13a4021804202ba024c029015d011e00384b301ce17ac7f085a301c222b402d82e28063157c424402f800e0a2c057402d808a001a015c9bf187e026a00bc01700a1008e58285cb1555005e00b874915ce3a8c57b401780a2005c21f401d800e08ec3924017969602bc00b8029061618cc01189bf137a30fc5eb87bb16c1005e5a580af0052005c358801d137a008e3fa87490045005e003830b06b6005c6b3863d137e26f44e382b717da30fc5eb8987189601543464029800e06cc2d6831c804f0214003401d884a0ca45eb8b63003a2992011c007160a172c0428aaa803b40346348d1b0a09006e255902880330cfc003c0230032007407780df00d604cc0138823011e18cc83c80cf017a001c032801a803b0074003c023015a001c01388230cee006a013c8390032008c09980df02b201ac00d87270fe2083c22d8181048e3b5c4908d1501ea009c3849139005e1e5480d402780362e5c00340238046006c00c807922ba21d4566875515662b6c7718383080a1e5454e883f17b235aa011c02700460174014801b0056010c0478755007e0e0c054806300ea012a015c0270052006c41c8755007e0e0c0548030804f00ac0118027003600a437e84c5005a1fd43aa85c504de122c5638ab900ca35ac54d402d80361fc437e84c50e7a26fc4de8c3f16c62d743b689ef145602fc030402b80361fc401380290dfa3b8c26287950e7a091c1908d24804f0064014801b0eaa2adc43a8aef004e034409040278032023c57e8029003621d45778755156e282c1c1801115422bcc0498d6a804700a400ec87500370064011808f0606006c03581590266081c05c8321003a03bc14e86330a22275483c86f50dee248406480cf081223243948369005641f200ec01b0172009c057401b80a2006c00e801900460c0c04783d70e922c140638633064233ec35485110b8a171c10d86e904ea0d6c02487ef0d3212440168ae704ae4bcc00984c1044100b600c802306061d24190801d07ae023c00d8b050c661aa428881ff053a276c44e89d512423b5c0148709247223dc71f402b883203f2011c019004601ac06f81330172208c3cf890c804f024406b4023887e007400d801900a22d1c01487090e92287c05a8b048043024413a401d8032263a00dc0c304e90066010801b0032008c387802b003a03bc06f832100d6203c08883cd0ee2023c319881d13aa3b5c1a280cf004d007600e802b8036008400c8023000e01ac387880f0222037c0598a39030a1c3c3ec8f7c8047006400d808f0042037c035815f015a18b43b88e9313aa259401180ef0abe33cc013c0650179008e056801d90ea006601080b9003602bc00e808f0042037c03580e902221dc41e686f3004603bc2af86330031008e436830101b5007601080b90036023c035815f0c5a00b4077855f01be01ac3b883211dd1006e010802b003a009c00d8023104600d63f886fd00d621d42eb84c51976) (ReplayFast.packedGroup 5 0x27cc4eb840d122a445a00dc001001e001437980ef0c7a34cc4f989d7139e24545eb87650f5a0a541ce846509b2352200cc9e313c218e42ff88e3187e13b4196831901d5003600080051046000c0068dbe801f00040ac400580d60006002800f0002006400f875501561bf401f808300aa01c40148525011a125402e808901821fd404b89bf01a22fb45db843680330004007801b01561bf400c87f5137e2fb461f80230c66008440b4019803a006472d4023803600f4000401d8052006e09680198002003c0028019101e006c02a80ad00e200a42928089011a025c068401b8032023c000800f003602d402083648037006415d800080330064014800500aa000405680710a4a023400780ab0fea26fc61f80890eda025c06884370152026a00cc001001e006405a803b00320d940078001016a001402287f5137e30fc6c986330039006600c801b0002003c00280610ad617443df8b971bea1314137809d038a1f6465480d901150066000800500c2017c05280c3008a02fc053807d0032038405b83f3010201bc25f82a322a213bc13e817e803b10dc002805f001e0184036806326b23c0a00dc01b0003014413a8001011e02bc002806100aa00ac18580230abe18cc6dc89d508c60efc00e402b812202ba00ecfbd00d1000602880490616008c0208049004602bc13a80550616010c0078005086e011c000862708ee11fc044808d01a2030400e87f5092a2fe2000c005086e0154007806100020224046935905e201d4016802b22e61f7c17d8b4f0e41000600284370962031c1c6801d0fbe1bfc0b4851b0001008e3a48022808f02bc13a805500920c2c007800500c20d6c10c863d0fea33e478d89bf077e1db45f6806907de0072021c0af000a01e413a40418c6633d201ec005006f018421b85dc805f018406180a70cc2033a016c43700c20bc401584b68037110c0028437001e1fc40268025172e006c3818089000d008e007802280330294064400f800a0184007801f00961d5401e803e801f003c016800500c2176c04c804b0fe21bf45158ee300e6019472684c5148a01fc2ba8e6924e612c403b928103d601ec52a400f803200dc37e8041005e00b4033800500c2010c0078047013627544e780a118fa2f5c1a58d670325011e00c80370eda07c2021c7f1101e090c1bb90530f621edc42d40418032001403084370bba00da01ec043018900de02b8018805f011c01e812c804b018421b84430fc900660848041005e00640ab802506950066016808f001e00bc020835b006e055c79185c71ace18f44df89bd13920adc5f68bd716c6227463480188083011c05740198212))) (q (q (ReplayFast.packedGroup 4 0x27cc9dd89e313c2140c1d68c3f13320c640878ba1077e0f6c14682a900b206fc480894f05a20a5c00484ed03fa1c542c0849e800f04b40018001001a044402f8823086e1e6413c8007003a057c005804500be10dc0308027009e02fc02d80531e0600e40b493590e06051c25f809501a61cda003c00b00020034088805f0126001a006c005001e000c000800b04f202cc41187991f0610946df89e1072e27cc9dd8133187e2664281810f0f0a2e841e8805903c60a544bb84d70c9203bc35880170259002e0008005001e012407780af0e12005409980b90ee2006c3798185019a02f4006808f0abe18cc1358817065a0cac4ea89d713b6259448a889d0f4e36d427584e70812002c17e858f1c2a1c34043400d800a000405c87970de61dc402480ef002a04cc411820f001a27cc95881110c4e18f431984e302be10dc019401b8002175200ac00101720054057801b011d005600080b90406005400dc6f301ae0004002877100f2024408e801e802b000400d80b9040602c42eb8483013e035c02a80cd008a021405180148037001400080b910461e7c0af85830002057c05c882300920014000879f0ee21bcc00d811100be10dc00e40038002000a003c7f10ad610dc012804d172e1c0c003401f84d603ba00ec001000a0184077863d1a66) (ReplayFast.packedGroup 3 0xe0058001000600144118799000e27ec0af800901de18cc4f98425041e044401a8001000600140078823000e1e6400480ef01961a1c31989f308561a24188872f13ae24540598279067a0ad41354009801621d40008003000a003c00388230f3202cc13c80090266083c10089f300324eea004c001000a000c004811110461e6400389fb02be178c017812c80130004001800504f202cc00388230f323e0c212839713e617fc9dd40078016001c01b80050006000400588230f32044421289f3001203bc31e801102bd00260058875000f0004002800f0006208c3cc80b304f200340888061086e001c099820f0402)) (q (ReplayFast.packedGroup 2 0x360008003000e0024002800b001e02cc26281b1025a122c00682bb06de00c43d787b101de1edc009855f0c66170c6c989911c22275c24a891d122a138c19e400f80021e540d8800d80160024001812d04c20654245822504263cfc2e180bb242e22dc430806708b21174031400980061fb40054007811e) (ReplayFast.packedGroup 1 0x800700060024002800b001a21d407786330abe1bf40328ee3098a02ac3d8873d132212540388f79198d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h52 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3102 u116 116) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2283⟩,⟨⟨(R u71 Z308 71),(R Z3316 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3998,Z998,Z998⟩,Z1661,Z2386⟩,⟨⟨(R u107 Z504 107),Z3524,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u56 Z1167 56),Z4115,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u6 Z1912 6),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z648 6),Z3758,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,Z2122,(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z35,(R (R Z3184 u58 58) u64 64),Z35,Z35⟩,⟨Z854,Z3928,Z854,Z854⟩,(R u27 Z1545 27),Z2326⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨(R (R Z1055 u69 69) u117 117),Z4019,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R Z1716 u36 36),(R u107 Z2419 107)⟩,⟨⟨Z556,Z3575,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4146,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1947 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z686,Z3809,Z686,Z686⟩,Z1449,(R Z2168 u122 122),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3952,Z894,Z894⟩,(R Z1583 u91 91),Z2343⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 (R u100 Z1777 100) 107),(R Z2458 u64 64)⟩,⟨⟨Z578,Z3617,Z578,Z578⟩,Z1275,(R u71 Z1999 71),Z2646⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R u107 Z2221 107),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3263,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3976,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1627,Z2366⟩,⟨⟨Z457,Z3451,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1851 100) u116 116),Z2484⟩,⟨⟨Z616,Z3707,Z616,Z616⟩,(R u27 Z1333 27),(R u57 Z2072 57),(R u53 Z2719 53)⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,Z1505,(R u107 Z2259 107),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3137 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1002 u116 116),Z4002,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1676 65),Z2398⟩,⟨⟨Z527,Z3543,Z527,Z527⟩,⟨Z1174,Z4121,Z1174,Z1174⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,(R Z1423 u91 91),(R Z2138 u58 58),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3198,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3936,Z868,Z868⟩,Z1550,Z2330⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4025,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2424⟩,⟨⟨Z561,Z3591,Z561,Z561⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4152,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1958,(R u52 Z2598 52)⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u107 Z2201 107),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3240,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z900 27),Z3958,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1590,Z2351⟩,⟨⟨Z431,Z3424,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1786 107),Z2462⟩,⟨⟨Z584,Z3632,Z584,Z584⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,Z1486,Z2236,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3296,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u52 Z958 52),Z3980,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1635,Z2371⟩,⟨⟨Z466,Z3472,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1866 53),Z2488⟩,⟨⟨Z625,Z3715,Z625,Z625⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2086 u43 43),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,Z1510,(R u100 Z2263 100),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3150 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u53 Z1013 53),Z4010,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1684 65),Z2410⟩,⟨⟨Z540,Z3563,Z540,Z540⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,(R u6 Z1925 6),Z2551⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R Z2143 u58 58),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3206 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3942,Z876,Z876⟩,Z1563,Z2334⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),Z2435⟩,⟨⟨Z566,Z3598,Z566,Z566⟩,⟨(R u57 Z1235 57),Z4165,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),Z2637⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u107 Z2209 107),Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z913 27),Z3964,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1612 u28 28) u64 64),Z2357⟩,⟨⟨Z440,Z3433,Z440,Z440⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,(R u100 Z1829 100),Z2467⟩,⟨⟨Z599,Z3642,Z599,Z599⟩,Z1307,(R u56 Z2019 56),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,Z1491,(R u107 (R u100 Z2251 100) 107),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3303,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3984,Z979,Z979⟩,Z1639,Z2377⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R u57 Z2497 57)⟩,⟨⟨(R Z631 u69 69),Z3739,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2100 121),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z786,Z3898,Z786,Z786⟩,Z1514,(R u100 Z2267 100),(R u121 (R u107 Z3039 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3924,Z840,Z840⟩,(R u27 Z1540 27),Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,Z1699,(R u107 Z2414 107)⟩,⟨⟨(R Z552 u28 28),Z3569,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨(R Z1213 u120 120),Z4140,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u70 Z1940 70),Z2577⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,Z2161,(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3946,Z884,Z884⟩,Z1575,Z2339⟩,⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z4037,Z1079,Z1079⟩,Z1746,Z2448⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R Z2642 u116 116)⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1478,(R u107 Z2217 107),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3259,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3968,Z928,Z928⟩,Z1617,Z2361⟩,⟨⟨Z450,Z3441,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1847 100),Z2475⟩,⟨⟨Z607,Z3665,Z607,Z607⟩,(R Z1318 u122 122),(R u100 Z2048 100),(R u53 Z2706 53)⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,Z1496,(R u107 Z2255 107),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3312 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3990,Z985,Z985⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨(R u27 Z480 27),Z3500,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z4099,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1902 u69 69) u117 117),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u6 Z641 6),Z3750,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R u121 Z2107 121),(R u53 Z2761 53)⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,Z1519,Z2277,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3103 u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2287⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z999 u116 116),Z3999,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨(R u107 Z507 107),Z3531,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1168,Z4116,Z1168,Z1168⟩,(R u6 Z1914 6),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z650 6),Z3759,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,Z2126,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3186,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3933,Z856,Z856⟩,(R u27 Z1546 27),Z2327⟩,⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,(R u100 Z1720 100),(R u107 Z2420 107)⟩,⟨⟨Z558,Z3578,Z558,Z558⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R u56 Z2815 56)⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨Z896,Z3953,Z896,Z896⟩,(R Z1585 u91 91),Z2345⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),(R Z2459 u64 64)⟩,⟨⟨Z579,Z3619,Z579,Z579⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2000 71),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R u107 Z2222 107),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3291,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z950 u91 91),Z3977,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1628,Z2367⟩,⟨⟨Z459,Z3458,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2485⟩,⟨⟨Z618,Z3708,Z618,Z618⟩,(R u27 Z1334 27),(R u57 Z2074 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z771,Z3883,Z771,Z771⟩,Z1506,(R u100 Z2260 100),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3138 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3913,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1003 u116 116),Z4003,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1679 65),(R Z2404 u43 43)⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,⟨(R u56 Z1178 56),Z4122,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u6 Z1921 6),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1424 u91 91),(R Z2140 u58 58),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3199,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3937,Z872,Z872⟩,(R u27 Z1552 27),Z2331⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4026,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R u107 Z2425 107)⟩,⟨⟨Z562,Z3593,Z562,Z562⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4155,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1967 7),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R u107 Z2204 107),(R u53 Z2821 53)⟩⟩,⟨⟨⟨Z188,Z3242,Z188,Z188⟩,⟨(R u27 Z903 27),Z3961,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1595,Z2353⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4050,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1789 107),Z2464⟩,⟨⟨Z587,Z3633,Z587,Z587⟩,(R (R Z1295 u28 28) u58 58),Z2005,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,Z1487,Z2239,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3297,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u52 Z964 52),Z3981,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1636,Z2372⟩,⟨⟨Z468,Z3473,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1869 53),(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3733,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 (R u107 Z2093 107) 121),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z778,Z3895,Z778,Z778⟩,Z1511,(R u100 Z2264 100),(R u121 (R u107 Z3028 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3155 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3921,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u53 Z1019 53),Z4011,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1687,Z2411⟩,⟨⟨(R Z548 u28 28),Z3564,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1194,Z4137,Z1194,Z1194⟩,Z1926,(R u52 Z2554 52)⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2150,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3207 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3943,Z878,Z878⟩,Z1564,Z2335⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4032,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),Z2436⟩,⟨⟨Z567,Z3599,Z567,Z567⟩,⟨(R u121 Z1249 121),Z4166,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1475,(R u107 Z2211 107),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3251,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z916 27),Z3965,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1613 u28 28) u64 64),Z2358⟩,⟨⟨Z442,Z3434,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1834 100),Z2469⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R u56 Z2025 56),(R u52 Z2662 52)⟩,⟨⟨Z751,Z3875,Z751,Z751⟩,Z1492,(R u107 Z2252 107),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3306,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3987,Z980,Z980⟩,Z1640,Z2378⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z633,Z3742,Z633,Z633⟩,Z1412,(R u121 (R u107 Z2102 107) 121),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z787,Z3899,Z787,Z787⟩,Z1516,Z2268,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3925,Z845,Z845⟩,(R u27 Z1541 27),Z2323⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z4015,Z1035,Z1035⟩,Z1701,(R u107 Z2415 107)⟩,⟨⟨(R Z553 u28 28),Z3570,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨(R Z1214 u120 120),Z4141,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u70 Z677 70),Z3805,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1436,(R Z2164 u122 122),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3947,Z886,Z886⟩,Z1576,Z2340⟩,⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1768 u36 36) u43 43),Z2450⟩,⟨⟨Z575,Z3614,Z575,Z575⟩,(R u121 Z1261 121),(R u71 Z1993 71),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1479,(R u107 Z2218 107),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3260,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3973,Z931,Z931⟩,Z1619,Z2362⟩,⟨⟨Z451,Z3443,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4062,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R u100 Z1848 100) u116 116),Z2480⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,(R Z1319 u122 122),(R Z2061 u120 120),(R u53 Z2707 53)⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,Z1497,(R u107 Z2256 107),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3313,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3993,Z988,Z988⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R u27 Z486 27),Z3505,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1158,Z4100,Z1158,Z1158⟩,(R (R Z1903 u69 69) u117 117),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R u121 Z2109 121),(R u53 Z2762 53)⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,Z2278,(R (R Z3099 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3104 u116 116) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1528,Z2289⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1000 u116 116),Z4000,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨(R u107 Z513 107),Z3534,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u56 Z1170 56),Z4117,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u6 Z1915 6),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z651 6),Z3760,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,Z2130,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3187,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3934,Z860,Z860⟩,(R u27 Z1547 27),Z2328⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1721 100),(R u107 Z2421 107)⟩,⟨⟨Z559,Z3579,Z559,Z559⟩,⟨(R u57 Z1225 57),Z4150,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u107 Z2197 107),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3237 u59 59) u61 61),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z897,Z3954,Z897,Z897⟩,(R Z1586 u91 91),Z2346⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2460 u64 64)⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2002 71),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2223,(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3293,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3978,Z951,Z951⟩,Z1629,Z2368⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨Z1132,Z4083,Z1132,Z1132⟩,Z1853,Z2486⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,(R u27 Z1339 27),(R u57 Z2081 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z772,Z3884,Z772,Z772⟩,Z1508,Z2261,(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3143 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3914,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3323,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,(R u65 Z1681 65),(R Z2407 u43 43)⟩,⟨⟨Z531,Z3546,Z531,Z531⟩,⟨(R u56 Z1181 56),Z4132,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R u6 Z1923 6),Z2547⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1425 u91 91),(R Z2141 u58 58),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3200,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3938,Z873,Z873⟩,(R u27 Z1553 27),Z2332⟩,⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R u107 Z2427 107)⟩,⟨⟨Z563,Z3595,Z563,Z563⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4156,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3832,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,(R u107 Z2206 107),Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z907 27),Z3962,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1609 u28 28) u64 64),Z2354⟩,⟨⟨Z434,Z3427,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),Z2465⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,Z1300,Z2011,(R u52 Z2656 52)⟩,⟨⟨Z745,Z3868,Z745,Z745⟩,Z1488,Z2242,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3300,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z972 u28 28),Z3982,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1637,Z2374⟩,⟨⟨Z469,Z3483,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R Z628 u69 69),Z3735,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2096 121),Z2753⟩,⟨⟨Z781,Z3896,Z781,Z781⟩,Z1512,Z2265,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3922,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1538,Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u53 Z1022 53),Z4012,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1693,Z2412⟩,⟨⟨(R Z550 u28 28),Z3566,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1200,Z4138,Z1200,Z1200⟩,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2154,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3209 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3944,Z880,Z880⟩,Z1569,Z2336⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2439⟩,⟨⟨Z569,Z3602,Z569,Z569⟩,⟨(R u121 Z1251 121),Z4167,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1978 7),Z2640⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1476,(R u107 Z2214 107),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3255,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z921,Z3966,Z921,Z921⟩,Z1614,Z2359⟩,⟨⟨Z443,Z3437,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1838 100),Z2471⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u100 Z2038 100),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z752,Z3876,Z752,Z752⟩,Z1493,(R u107 Z2253 107),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3309,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z3988,Z982,Z982⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1413,(R u121 (R u107 Z2104 107) 121),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z789,Z3900,Z789,Z789⟩,Z1517,(R u100 Z2269 100),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3182 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3926,Z847,Z847⟩,Z1543,Z2324⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,Z1710,Z2416⟩,⟨⟨Z554,Z3572,Z554,Z554⟩,⟨(R Z1215 u120 120),Z4144,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u70 Z1944 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,(R Z2166 u122 122),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3948,Z889,Z889⟩,(R Z1581 u91 91),Z2341⟩,⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 (R u100 Z1774 100) 107),Z2453⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,(R Z1263 u91 91),(R u71 Z1994 71),(R Z2644 u116 116)⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1480,(R u107 Z2219 107),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3261,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3974,Z937,Z937⟩,Z1620,Z2363⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4077,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1849 100) u116 116),Z2482⟩,⟨⟨Z612,Z3672,Z612,Z612⟩,(R Z1320 u122 122),Z2064,(R u53 Z2712 53)⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,Z1499,(R u107 (R u100 Z2257 100) 107),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3314 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z3994,Z989,Z989⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨(R Z496 u43 43),Z3512,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,Z1905,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2117,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2280,(R (R Z3100 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3132 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3911,Z814,Z814⟩,Z1531,Z2291⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1001 u116 116),Z4001,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1675 65),Z2396⟩,⟨⟨(R Z521 u91 91),Z3539,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u56 Z1172 56),Z4120,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R u6 Z1918 6),(R Z2537 u117 117)⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u91 91),Z2132,Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3192,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3935,Z863,Z863⟩,Z1549,Z2329⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4024,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),Z2422⟩,⟨⟨Z560,Z3589,Z560,Z560⟩,⟨(R u57 Z1226 57),Z4151,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R u107 Z2198 107),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3239,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1587,Z2348⟩,⟨⟨Z428,Z3422,Z428,Z428⟩,⟨(R u70 Z1099 70),Z4047,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,(R Z2461 u64 64)⟩,⟨⟨Z583,Z3627,Z583,Z583⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2003 71),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2235,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3294,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3979,Z952,Z952⟩,Z1634,Z2369⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u53 Z1860 53),Z2487⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,(R (R u27 Z1343 27) u28 28),(R u57 Z2083 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z775,Z3885,Z775,Z775⟩,Z1509,Z2262,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3144 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3917,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1535 27),(R Z2301 u61 61)⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨(R u53 Z1008 53),Z4009,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u65 Z1682 65),(R u107 Z2409 107)⟩,⟨⟨Z534,Z3547,Z534,Z534⟩,⟨Z1184,Z4133,Z1184,Z1184⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u91 91),(R Z2142 u58 58),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3205 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3940,Z875,Z875⟩,Z1562,Z2333⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),Z2432⟩,⟨⟨Z564,Z3596,Z564,Z564⟩,⟨(R u57 Z1234 57),Z4157,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2636⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R u107 Z2207 107),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,Z3963,Z911,Z911⟩,(R (R Z1610 u28 28) u64 64),Z2356⟩,⟨⟨Z437,Z3432,Z437,Z437⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,(R u100 Z1827 100),Z2466⟩,⟨⟨Z596,Z3641,Z596,Z596⟩,Z1306,Z2013,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,Z1490,(R u107 Z2250 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3302,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3983,Z978,Z978⟩,Z1638,Z2376⟩,⟨⟨Z471,Z3488,Z471,Z471⟩,⟨(R u71 Z1148 71),Z4091,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,(R u57 Z2496 57)⟩,⟨⟨(R Z630 u69 69),Z3737,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2098 121),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z784,Z3897,Z784,Z784⟩,Z1513,(R u100 Z2266 100),(R u121 (R u107 Z3037 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3923,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1539 27),Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4013,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,(R u107 Z2413 107)⟩,⟨⟨(R Z551 u28 28),Z3568,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨(R Z1212 u120 120),Z4139,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1938 70),Z2574⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,Z2156,(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3945,Z882,Z882⟩,Z1570,Z2337⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2442⟩,⟨⟨Z570,Z3603,Z570,Z570⟩,(R u121 Z1252 121),(R u71 Z1988 71),(R Z2641 u116 116)⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1477,(R u107 Z2216 107),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3258,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1616,Z2360⟩,⟨⟨Z448,Z3439,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 Z1846 100) u116 116),Z2473⟩,⟨⟨(R Z606 u5 5),Z3663,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1317 u122 122),(R u100 Z2042 100),(R u53 Z2704 53)⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,Z1494,(R u107 (R u100 Z2254 100) 107),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3311 u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z3989,Z983,Z983⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨(R u27 Z477 27),Z3498,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R u121 (R u107 Z2106 107) 121),(R u53 Z2758 53)⟩,⟨⟨Z790,Z3901,Z790,Z790⟩,Z1518,Z2276,Z3085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3183 u58 58) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z850,Z3927,Z850,Z850⟩,Z1544,Z2325⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4018,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1715 u36 36),Z2418⟩,⟨⟨Z555,Z3574,Z555,Z555⟩,⟨Z1216,Z4145,Z1216,Z1216⟩,(R u70 Z1946 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z682,Z3808,Z682,Z682⟩,Z1440,(R Z2167 u122 122),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3951,Z892,Z892⟩,(R Z1582 u91 91),Z2342⟩,⟨⟨Z417,Z3412,Z417,Z417⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),(R Z2456 u64 64)⟩,⟨⟨Z577,Z3616,Z577,Z577⟩,Z1269,(R u71 Z1997 71),(R Z2645 u116 116)⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u107 Z2220 107),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3262,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z3975,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1626,Z2365⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1850 100) u116 116),Z2483⟩,⟨⟨Z613,Z3701,Z613,Z613⟩,(R Z1321 u122 122),(R u57 Z2070 57),(R u53 Z2713 53)⟩,⟨⟨Z763,Z3881,Z763,Z763⟩,Z1500,(R u107 (R u100 Z2258 100) 107),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3315 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z3997,Z991,Z991⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨Z1164,Z4114,Z1164,Z1164⟩,(R u6 Z1909 6),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,Z2121,(R u56 Z2765 56)⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,Z2281,(R Z3101 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
